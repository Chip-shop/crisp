#pragma once
// Child processes of a check: each runs in a process group of its own, which is
// killed as a whole at the deadline, and when its parent dies (Linux).

#include "front/front.hpp"

#include <chrono>
#include <cstdint>
#include <filesystem>
#include <functional>
#include <system_error>

#include <sys/types.h>

namespace crisp::check {

std::system_error os_error(const char* operation);

// Crisp waits for its children, also when it inherited SIGCHLD ignored.
void own_children();

// Move a descriptor off 0, 1 and 2, close-on-exec: a child redirects those.
void move_descriptor(int& fd);

void set_memory_limit(std::uint64_t mib);

// The file of the running program.
std::filesystem::path current_executable();

// Fork a child of Crisp itself. On macOS it leads a session, which is found
// and ended as a whole; on Linux this is fork_group.
pid_t fork_session();
// Fork the leader of a new process group.
pid_t fork_group();
// SIGKILL and reap a group, or what fork_session started. Returns the wait status.
int end_group(pid_t pid);
int end_session(pid_t pid);
// Whether the leader has exited. It stays unreaped until its group or session is ended.
bool has_exited(pid_t pid);

struct Wait {
    int status = 0;
    bool timed_out = false;
};

// Wait until the leader exits or the deadline passes, calling `progress' at
// every poll. Then end everything it started.
using Progress = std::function<void()>;
Wait wait_session(pid_t, std::chrono::steady_clock::time_point deadline, const Progress& = [] {});
Wait wait_group(pid_t, std::chrono::steady_clock::time_point deadline, const Progress& = [] {});

Wait run_tool(const front::Task&, std::vector<std::string>, std::chrono::steady_clock::time_point,
              const std::function<void()>& prepare = [] {});

} // namespace crisp::check
