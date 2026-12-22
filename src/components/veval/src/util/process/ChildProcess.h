// Small process helpers: owned children, close-on-exec descriptors, own path.
#ifndef VEVAL_UTIL_CHILDPROCESS_H
#define VEVAL_UTIL_CHILDPROCESS_H

#include <cerrno>
#include <csignal>
#include <cstring>
#include <fcntl.h>
#include <filesystem>
#include <stdexcept>
#include <string>
#include <sys/socket.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libproc.h>
#include <sys/proc_info.h>
#endif

namespace veval::util {

// Normalize inherited auto-reaping SIGCHLD dispositions before this program
// starts children. A custom handler is left untouched and rejected because it
// may reap children behind the caller's back.
inline bool ensureWaitableChildren(std::string& error) {
    error.clear();
    struct sigaction current {};
    if (::sigaction(SIGCHLD, nullptr, &current) != 0) {
        error = std::string("sigaction(SIGCHLD) query: ") + std::strerror(errno);
        return false;
    }
    if (current.sa_handler != SIG_DFL && current.sa_handler != SIG_IGN) {
        error = "custom SIGCHLD handler is unsupported for wait-owned children";
        return false;
    }
    if (current.sa_handler == SIG_IGN || (current.sa_flags & SA_NOCLDWAIT)) {
        struct sigaction normal {};
        normal.sa_handler = SIG_DFL;
        sigemptyset(&normal.sa_mask);
        if (::sigaction(SIGCHLD, &normal, nullptr) != 0) {
            error = std::string("sigaction(SIGCHLD, SIG_DFL): ") +
                    std::strerror(errno);
            return false;
        }
    }
    return true;
}

// Keep internal pipe/socket descriptors away from stdin/stdout/stderr. This
// prevents a later dup2(fd, 1) followed by closing another RAII fd numbered 1
// from closing the newly installed stdout stream.
inline bool moveAboveStandardDescriptors(int& fd, std::string& error,
                                        const char* description) {
    if (fd > STDERR_FILENO) return true;
    const int moved = ::fcntl(fd, F_DUPFD_CLOEXEC, STDERR_FILENO + 1);
    if (moved < 0) {
        error = std::string(description) + " F_DUPFD_CLOEXEC: " +
                std::strerror(errno);
        return false;
    }
    if (::close(fd) < 0 && errno != EINTR) {
        const int saved = errno;
        ::close(moved);
        error = std::string(description) + " close: " + std::strerror(saved);
        return false;
    }
    fd = moved;
    return true;
}


// Darwin lacks the atomic CLOEXEC variants. This fallback sets the flag before
// returning; callers must not fork concurrently with descriptor creation.
inline int closeOnExecPair(int fds[2], bool socket) {
#ifdef __APPLE__
    if ((socket ? ::socketpair(AF_UNIX, SOCK_STREAM, 0, fds) : ::pipe(fds)) < 0) return -1;
    for (int i = 0; i < 2; ++i) {
        if (::fcntl(fds[i], F_SETFD, FD_CLOEXEC) < 0) {
            int saved = errno;
            ::close(fds[0]); ::close(fds[1]); errno = saved; return -1;
        }
        if (socket) {
            int enabled = 1;
            if (::setsockopt(fds[i], SOL_SOCKET, SO_NOSIGPIPE, &enabled, sizeof enabled) < 0) {
                int saved = errno;
                ::close(fds[0]); ::close(fds[1]); errno = saved; return -1;
            }
        }
    }
    return 0;
#else
    return socket ? ::socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, fds)
                  : ::pipe2(fds, O_CLOEXEC);
#endif
}

// Locate the running image independent of argv[0] and changes to cwd.
inline std::filesystem::path currentExecutable() {
#ifdef __APPLE__
    char path[PROC_PIDPATHINFO_MAXSIZE]{};
    if (::proc_pidpath(::getpid(), path, sizeof path) <= 0)
        throw std::runtime_error("cannot locate the current executable");
    return std::filesystem::canonical(path);
#else
    return std::filesystem::canonical("/proc/self/exe");
#endif
}
} // namespace veval::util

#endif
