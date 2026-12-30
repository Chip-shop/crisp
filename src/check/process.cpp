#include "process.hpp"

#include <algorithm>
#include <cerrno>
#include <csignal>
#include <limits>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>

#include <fcntl.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif
#ifdef __APPLE__
#include "session_mac.hpp"
#include <sys/socket.h>
#endif

namespace crisp::check {

using Clock = std::chrono::steady_clock;

namespace {

int reap(pid_t pid) {
    int status = 0;
    pid_t waited;
    do { waited = ::waitpid(pid, &status, 0); } while (waited < 0 && errno == EINTR);
    if (waited < 0) throw os_error("wait for a child process");
    return status;
}

// The leader stays unreaped until its group is killed, so its PID is not reused meanwhile.
Wait wait_leader(pid_t pid, Clock::time_point deadline, const Progress& progress, int (*end)(pid_t)) {
    Wait result;
    bool is_ours = true;
    try {
        for (;;) {
            siginfo_t info{};
            if (::waitid(P_PID, pid, &info, WEXITED | WNOHANG | WNOWAIT) < 0) {
                if (errno == EINTR) continue;
                is_ours = errno != ECHILD; // else the PID may belong to another process
                throw os_error("wait for a child process");
            }
            progress();
            if (info.si_pid == pid) break;
            if (Clock::now() >= deadline) {
                result.timed_out = true;
                break;
            }
            std::this_thread::sleep_until(std::min(deadline, Clock::now() + std::chrono::milliseconds(2)));
        }
    } catch (...) {
        if (is_ours) try { end(pid); } catch (const std::exception&) {}
        throw;
    }
    result.status = end(pid);
    return result;
}

} // namespace

std::system_error os_error(const char* operation) {
    return std::system_error(errno, std::generic_category(), operation);
}

void own_children() {
    struct sigaction normal {};
    normal.sa_handler = SIG_DFL;
    sigemptyset(&normal.sa_mask);
    if (::sigaction(SIGCHLD, &normal, nullptr) < 0) throw os_error("reset SIGCHLD");
}

void move_descriptor(int& fd) {
    if (fd > STDERR_FILENO) return;
    const int moved = ::fcntl(fd, F_DUPFD_CLOEXEC, STDERR_FILENO + 1);
    if (moved < 0) throw os_error("move a descriptor");
    ::close(fd);
    fd = moved;
}

void set_memory_limit(std::uint64_t mib) {
    struct rlimit limit;
    if (::getrlimit(RLIMIT_AS, &limit) < 0) throw os_error("read memory limit");
    constexpr rlim_t bytes_per_mib = 1024 * 1024;
    if (mib <= std::numeric_limits<rlim_t>::max() / bytes_per_mib) {
        limit.rlim_cur = std::min(limit.rlim_cur, static_cast<rlim_t>(mib) * bytes_per_mib);
        if (::setrlimit(RLIMIT_AS, &limit) < 0) throw os_error("set memory limit");
    }
}

std::filesystem::path current_executable() {
#ifdef __APPLE__
    char path[PROC_PIDPATHINFO_MAXSIZE]{};
    if (::proc_pidpath(::getpid(), path, sizeof path) <= 0)
        throw std::runtime_error("cannot locate the current executable");
    return std::filesystem::canonical(path);
#else
    return std::filesystem::canonical("/proc/self/exe");
#endif
}

pid_t fork_group() {
#ifdef __linux__
    const auto parent = ::getpid();
#endif
    const auto pid = ::fork();
    if (pid < 0) throw os_error("start a child process");
    if (pid > 0) {
        ::setpgid(pid, pid); // both sides set it: neither has to wait for the other
        return pid;
    }
    if (::setpgid(0, 0) < 0) ::_exit(126);
#ifdef __linux__
    // When the parent dies, end the group with its external solvers. A program
    // that the child executes loses the handler, and ends by the signal alone.
    if (::signal(SIGUSR1, [](int) { ::kill(0, SIGKILL); }) == SIG_ERR ||
        ::prctl(PR_SET_PDEATHSIG, SIGUSR1) < 0 || ::getppid() != parent) ::_exit(126);
#endif
    return 0;
}

int end_group(pid_t pid) {
    if (::kill(-pid, SIGKILL) < 0) ::kill(pid, SIGKILL);
    return reap(pid);
}

bool has_exited(pid_t pid) {
    siginfo_t info{};
    while (::waitid(P_PID, pid, &info, WEXITED | WNOHANG | WNOWAIT) < 0)
        if (errno != EINTR) throw os_error("wait for a child process");
    return info.si_pid == pid;
}

Wait wait_group(pid_t pid, Clock::time_point deadline, const Progress& progress) {
    return wait_leader(pid, deadline, progress, end_group);
}

#ifndef __APPLE__
pid_t fork_session() { return fork_group(); }
int end_session(pid_t pid) { return end_group(pid); }
Wait wait_session(pid_t pid, Clock::time_point deadline, const Progress& progress) {
    return wait_group(pid, deadline, progress);
}
#else
// Hold the child before it can create descendants, until its session can be
// listed and signalled.
pid_t fork_session() {
    int sockets[2];
    if (::socketpair(AF_UNIX, SOCK_STREAM, 0, sockets) != 0) throw os_error("start a child process");
    const auto pid = ::fork();
    if (pid == 0) {
        ::close(sockets[0]);
        if (::setsid() < 0 || ::signal(SIGCONT, SIG_DFL) == SIG_ERR ||
            ::send(sockets[1], "R", 1, MSG_NOSIGNAL) != 1) ::_exit(126);
        char ack = 0;
        ssize_t received;
        do { received = ::read(sockets[1], &ack, 1); } while (received < 0 && errno == EINTR);
        ::close(sockets[1]);
        if (received != 1 || ack != 'G') ::_exit(126);
        return 0;
    }
    const int reason = errno;
    ::close(sockets[1]);
    if (pid < 0) {
        ::close(sockets[0]);
        errno = reason;
        throw os_error("start a child process");
    }
    char ready = 0;
    ssize_t received;
    do { received = ::read(sockets[0], &ready, 1); } while (received < 0 && errno == EINTR);
    std::string error;
    const bool launched = received == 1 && ready == 'R' && probe_session(pid, error) &&
                          ::send(sockets[0], "G", 1, MSG_NOSIGNAL) == 1;
    ::close(sockets[0]);
    if (!launched) {
        reap(pid);
        throw std::runtime_error("start a child process: " + error);
    }
    return pid;
}

int end_session(pid_t pid) {
    const auto limit = Clock::now() + std::chrono::seconds(5);
    do {
        std::size_t active = 0;
        std::string error;
        if (inspect_session(pid, active, error) && active == 0) {
            int status = 0;
            const auto waited = ::waitpid(pid, &status, WNOHANG);
            if (waited == pid) return status;
            if (waited < 0 && errno != EINTR) throw os_error("wait for a child process");
        } else signal_session(pid, SIGKILL, error);
        std::this_thread::sleep_for(std::chrono::milliseconds(20));
    } while (Clock::now() < limit);
    throw std::runtime_error("a child process could not be ended");
}

Wait wait_session(pid_t pid, Clock::time_point deadline, const Progress& progress) {
    return wait_leader(pid, deadline, progress, end_session);
}
#endif

// Run a program within the task's memory limit and deadline; `prepare' sets up
// its process first.
Wait run_tool(const front::Task& task, std::vector<std::string> args, Clock::time_point deadline,
              const std::function<void()>& prepare) {
    std::vector<char*> argv;
    for (auto& arg : args) argv.push_back(arg.data());
    argv.push_back(nullptr);
    std::cout.flush();
    std::cerr.flush();
    const auto pid = fork_session();
    if (pid == 0) {
        try {
            if (task.ram_mib) set_memory_limit(task.ram_mib->value);
            prepare();
            ::execv(argv[0], argv.data());
            throw os_error(argv[0]);
        } catch (const std::exception& e) {
            std::fprintf(stderr, "%s\n", e.what());
        }
        ::_exit(126);
    }
    return wait_session(pid, deadline);
}

} // namespace crisp::check
