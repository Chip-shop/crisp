#include "run.hpp"
#include "certify.hpp"
#include "engine.hpp"
#include "process.hpp"
#include "simulate.hpp"
#include "sha256.hpp"
#include "witness.hpp"
#include "version.h"

#include <json/json_parser.h>
#include <util/message.h>

#include <algorithm>
#include <charconv>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <list>
#include <map>
#include <memory>
#include <optional>
#include <regex>
#include <set>
#include <sstream>
#include <string_view>
#include <system_error>
#include <thread>
#include <tuple>
#include <utility>

#include <fcntl.h>
#include <poll.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>

namespace crisp::check {
namespace {
namespace fs = std::filesystem;
using Clock = std::chrono::steady_clock;

struct Scratch {
    fs::path path;
    Scratch(const fs::path& directory, const char* name) {
        auto pattern = fs::absolute(directory / name).string();
        if (!::mkdtemp(pattern.data())) throw os_error("create scratch directory");
        path = pattern;
    }
    ~Scratch() {
        std::error_code ignored;
        fs::remove_all(path, ignored);
    }
};

void enter_solver_tmp(const fs::path& directory) {
    fs::current_path(directory);
    if (::setenv("TMPDIR", directory.c_str(), 1) < 0) throw os_error("set TMPDIR for EBMC");
}

struct Pipe {
    int fd[2] = {-1, -1};
    Pipe() {
        if (::pipe(fd) < 0) throw os_error("create result pipe");
        for (int& end : fd) move_descriptor(end);
        if (::fcntl(fd[0], F_SETFL, O_NONBLOCK) < 0) throw os_error("configure result pipe");
    }
    ~Pipe() {
        for (int end : fd) if (end >= 0) ::close(end);
    }
    void close_end(int n) {
        ::close(fd[n]);
        fd[n] = -1;
    }
    void drain(std::string& events) const {
        char block[8192];
        for (;;) {
            const auto count = ::read(fd[0], block, sizeof(block));
            if (count > 0) events.append(block, static_cast<std::size_t>(count));
            else if (count == 0 || errno == EAGAIN || errno == EWOULDBLOCK) return;
            else if (errno != EINTR) throw os_error("read result pipe");
        }
    }
};

void redirect_diagnostics(const fs::path& scratch) {
    if (!std::freopen((scratch / "diagnostics.log").c_str(), "w", stderr) || ::dup2(STDERR_FILENO, STDOUT_FILENO) < 0)
        throw os_error("redirect EBMC diagnostics");
}

// A worker's own solver directory, diagnostics and limits.
void enter_worker(const front::Task& task, const fs::path& scratch, const fs::path& tmp) {
    enter_solver_tmp(tmp);
    redirect_diagnostics(scratch);
    const struct rlimit no_core{0, 0};
    if (::setrlimit(RLIMIT_CORE, &no_core) < 0) throw os_error("disable task core dumps");
    if (task.ram_mib) set_memory_limit(task.ram_mib->value);
}

[[noreturn]] void worker(const front::Task& task, const fs::path& scratch, const fs::path& tmp, Reporter reporter,
                         EngineRun operation, Deadline deadline, const std::set<std::string>& skip,
                         const ObligationInputs& obligation, Resident* resident) {
    int status = 2;
    try {
        enter_worker(task, scratch, tmp);
        if (run_engine(task, scratch, reporter, operation, deadline, skip, obligation, resident)) status = 0;
    } catch (const std::bad_alloc&) {
        std::fputs("EBMC exhausted available memory\n", stderr);
    } catch (const std::exception& error) {
        std::fprintf(stderr, "%s\n", error.what());
    } catch (...) {
        std::fputs("unhandled EBMC error\n", stderr);
    }
    std::cout.flush();
    std::cerr.flush();
    std::fflush(nullptr);
    ::_exit(status);
}

// One engine run in a child process. The supervising process removes TMPDIR and
// any relative solver dumps after reaping the group, even when the worker
// cannot run its destructors.
class Worker {
public:
    Worker(const front::Task& task, const fs::path& scratch, Deadline deadline, EngineRun operation,
           const std::set<std::string>& skip, const ObligationInputs& obligation, Resident* resident = nullptr)
        : tmp_(scratch, "tmp.XXXXXX"), deadline_(deadline), end_(resident ? end_group : end_session) {
        std::cout.flush();
        std::cerr.flush();
        std::fflush(nullptr);
        pid_ = resident ? fork_group() : fork_session();
        if (pid_ == 0) {
            pipe_.close_end(0);
            worker(task, scratch, tmp_.path, {pipe_.fd[1]}, operation, deadline, skip, obligation, resident);
        }
        pipe_.close_end(1);
    }
    Worker(const Worker&) = delete;
    Worker& operator=(const Worker&) = delete;
    ~Worker() {
        if (pid_ > 0) try { end_(pid_); } catch (const std::exception&) {}
    }

    Wait wait(std::string& events) {
        const auto wait_for = end_ == end_group ? wait_group : wait_session;
        const auto wait = wait_for(std::exchange(pid_, -1), deadline_, [&] { pipe_.drain(events); });
        pipe_.drain(events);
        return wait;
    }

    // Collect new events; the result once the run has ended or its deadline has passed.
    std::optional<Wait> poll(std::string& events) {
        const bool exited = has_exited(pid_);
        pipe_.drain(events);
        if (!exited && Clock::now() < deadline_) return std::nullopt;
        Wait wait;
        wait.timed_out = !exited;
        wait.status = end_(std::exchange(pid_, -1));
        pipe_.drain(events);
        return wait;
    }

    // End the run now, as if its deadline had passed.
    Wait stop(std::string& events) {
        deadline_ = Clock::now();
        return *poll(events);
    }

private:
    Scratch tmp_;
    Pipe pipe_;
    Deadline deadline_;
    int (*end_)(pid_t);
    pid_t pid_ = -1;
};

Wait run_worker(const front::Task& task, const fs::path& scratch,
                Clock::time_point deadline, std::string& events, EngineRun operation,
                const std::set<std::string>& skip = {}, const ObligationInputs& obligation = {}) {
    return Worker(task, scratch, deadline, operation, skip, obligation).wait(events);
}

// Spec 52: one resident child for consecutive checks with the same files,
// top and reset. The child answers each
// request on the event pipe and ends the answer with resident-done, or with
// resident-fallback when the session cannot answer it exactly; that check
// then runs on the per-check path, and the next one opens a new session.
// CRISP_RESIDENT=off keeps every check on the per-check path (A/B tests).
bool resident_allowed(const front::Task& local) {
    const char* setting = std::getenv("CRISP_RESIDENT");
    const auto mode = local.mode.value;
    // Resident opens cannot request --clock-aliases.
    if (needs_clock_aliases(local)) return false;
    return !(setting && std::string_view(setting) == "off") && !local.clock_gate_contract &&
           local.multi_clock.value != front::MultiClock::on && !local.four_state.value &&
           (mode == front::Mode::bmc || mode == front::Mode::kind || mode == front::Mode::pdr);
}

// Both the one-shot checker and a warm worker derive the engine options
// from the original task. In particular, pdr must not change a later kind job.
front::Task search_task(const front::Task& task, const std::string& goal, std::uint64_t depth) {
    auto local = task;
    local.veval.value = local.haggis.value = local.smart.value = front::ToolUse::off;
    local.certify.value = false;
    local.properties = {{goal, task.haggis.source}};
    if (depth) {
        local.mode.value = front::Mode::kind;
        if (local.level.value == front::Level::bit) local.level = {front::Level::automatic, {}};
        local.depth = front::Setting<std::uint64_t>{depth, {}};
    } else {
        local.mode.value = front::Mode::pdr;
        if (local.level.value == front::Level::word) local.level = {front::Level::automatic, {}};
        local.depth.reset();
    }
    return local;
}

[[noreturn]] void serve_resident(const front::Task& task, int requests, Reporter reporter, Resident* base) {
    std::shared_ptr<Resident> owned;
    try {
        if (!base) owned = open_resident(task, task.obligations.empty() ? ResidentMode::live : ResidentMode::fork_base);
    } catch (const std::exception& error) {
        std::fprintf(stderr, "resident session: %s\n", error.what());
    } catch (...) {
    }
    FILE* in = ::fdopen(requests, "r");
    char* line = nullptr;
    std::size_t size = 0;
    while (in && ::getline(&line, &size, in) > 0) {
        std::istringstream request(line);
        int operation, mode;
        std::uint64_t depth;
        Clock::duration::rep until;
        std::string dir, property;
        std::size_t count;
        if (!(request >> operation >> mode >> depth >> until >> std::quoted(dir) >> std::quoted(property) >> count))
            break;
        ObligationInputs inputs;
        std::string cut;
        while (inputs.cuts.size() < count && request >> std::quoted(cut)) inputs.cuts.push_back(cut);
        if (inputs.cuts.size() != count || !(request >> std::ws).eof() ||
            (base != nullptr) != (static_cast<EngineRun>(operation) == EngineRun::search) ||
            (count && !base && task.obligations.empty())) break;
        const Deadline deadline{Clock::duration{until}};
        bool answered = false;
        try {
            if (base || owned) {
                // A per-check worker's solver directory. It stays until the task's scratch
                // is removed: a live solver of the session outlives the request.
                auto tmp = fs::absolute(fs::path(dir) / "tmp.XXXXXX").string();
                if (!::mkdtemp(tmp.data())) throw os_error("create solver directory");
                enter_solver_tmp(tmp);
                redirect_diagnostics(dir);
                auto local = base ? search_task(task, property, depth) : task;
                if (!base) {
                    local.mode.value = static_cast<front::Mode>(mode);
                    if (depth) local.depth = front::Setting<std::uint64_t>{depth, {}};
                    else local.depth.reset();
                    local.properties = {{property, task.properties.front().source}};
                }
                answered = run_engine(local, dir, reporter, static_cast<EngineRun>(operation), deadline, {}, inputs,
                                      base ? base : owned.get());
            }
        } catch (const std::exception& error) {
            std::fprintf(stderr, "resident session: %s\n", error.what());
        } catch (...) {
        }
        reporter.send(0, answered ? "resident-done" : "resident-fallback");
        if (!answered) break; // a failed session is not trusted again
    }
    std::fflush(nullptr);
    ::_exit(0);
}

class ResidentChild {
public:
    enum class Outcome { answered, timed_out, fallback };
    explicit ResidentChild(fs::path scratch = {}) : scratch_(std::move(scratch)) {}
    ResidentChild(const ResidentChild&) = delete;
    ResidentChild& operator=(const ResidentChild&) = delete;
    ~ResidentChild() { close(); }

    // Called before accept, so the long-lived child never holds a client socket.
    void prepare_search(const front::Task& task, Resident* base) {
        if (pid_ <= 0) start(task, scratch_, base);
    }

    Outcome run(const front::Task& task, const fs::path& dir, Deadline deadline, std::string& events,
                EngineRun operation, const std::vector<std::string>& cuts = {}, int client = -1, int control = -1) try {
        if (operation == EngineRun::search) {
            if (pid_ <= 0) return Outcome::fallback;
        } else {
            auto key = task.top->value + (task.reset ? " " + task.reset->value.signal +
                                          (task.reset->value.polarity == front::Polarity::low ? " low" : " high") : "");
            for (const auto& file : task.files) key += "\n" + file.value.string();
            if (pid_ > 0 && key != key_) close();
            if (pid_ <= 0) start(task, dir, nullptr);
            key_ = key;
        }
        std::ostringstream line;
        line << static_cast<int>(operation) << ' ' << static_cast<int>(task.mode.value) << ' '
             << (task.depth ? task.depth->value : 0) << ' ' << deadline.time_since_epoch().count() << ' '
             << std::quoted(dir.string()) << ' '
             << std::quoted(task.properties.front().value) << ' ' << cuts.size();
        for (const auto& cut : cuts) line << ' ' << std::quoted(cut);
        if (line.str().find('\n') != std::string::npos) return Outcome::fallback;
        line << '\n';
        const auto text = line.str();
        // The child may still be opening the session. Backpressure must not block the deadline wait.
        if (::send(requests_, text.data(), text.size(), MSG_NOSIGNAL | MSG_DONTWAIT) !=
            static_cast<ssize_t>(text.size())) {
            close();
            return Outcome::fallback;
        }
        for (bool exited = false;;) {
            pipe_->drain(buffer_);
            for (const auto* mark : {"0 resident-done \"\"\n", "0 resident-fallback \"\"\n"}) {
                const auto at = buffer_.rfind(mark, 0) == 0 ? 0 : buffer_.find(std::string("\n") + mark);
                if (at == std::string::npos) continue;
                const auto end = at == 0 ? 0 : at + 1;
                events = buffer_.substr(0, end);
                buffer_.erase(0, end + std::strlen(mark));
                if (std::string_view(mark).find("done") != std::string_view::npos) return Outcome::answered;
                close();
                return Outcome::fallback;
            }
            if (exited) { // the child died without an answer, e.g. out of memory
                close();
                return Outcome::fallback;
            }
            if (Clock::now() >= deadline) {
                events = buffer_;
                close();
                return Outcome::timed_out;
            }
            siginfo_t info{};
            exited = ::waitid(P_PID, pid_, &info, WEXITED | WNOHANG | WNOWAIT) == 0 && info.si_pid == pid_;
            pollfd ready[] = {{pipe_->fd[0], POLLIN, 0}, {client, 0, 0}, {control, POLLIN, 0}};
            const auto left = std::chrono::duration_cast<std::chrono::milliseconds>(deadline - Clock::now()).count();
            const auto timeout = static_cast<int>(std::clamp<long long>(left, 1, 50));
            if (!exited && ::poll(ready, 3, timeout) > 0 && (ready[1].revents || ready[2].revents)) {
                close();
                return Outcome::timed_out;
            }
        }
    } catch (...) {
        // A partial reply must never be consumed by the next request.
        close();
        throw;
    }

    void close() {
        if (pid_ > 0) end_group(pid_);
        pid_ = -1;
        if (requests_ >= 0) ::close(requests_);
        requests_ = -1;
        pipe_.reset();
        tmp_.reset();
        buffer_.clear();
        key_.clear();
    }

private:
    void start(const front::Task& task, const fs::path& dir, Resident* base) {
        tmp_.emplace(scratch_.empty() ? dir : scratch_, "resident.XXXXXX");
        pipe_.emplace();
        int pair[2];
        if (::socketpair(AF_UNIX, SOCK_STREAM, 0, pair) < 0) throw os_error("create resident request socket");
        try {
            for (int* fd : {&pair[0], &pair[1]}) move_descriptor(*fd);
            std::cout.flush();
            std::cerr.flush();
            pid_ = fork_session();
        } catch (...) {
            ::close(pair[0]);
            ::close(pair[1]);
            throw;
        }
        requests_ = pair[0];
        if (pid_ == 0) {
            ::close(pair[0]);
            pipe_->close_end(0);
            try {
                // Search inherits its supervisor's limits and diagnostics.
                if (!base) enter_worker(task, dir, tmp_->path);
            } catch (...) {
                ::_exit(2);
            }
            serve_resident(task, pair[1], {pipe_->fd[1]}, base);
        }
        ::close(pair[1]);
        pipe_->close_end(1);
    }

    fs::path scratch_;
    std::string key_, buffer_;
    pid_t pid_ = -1;
    int requests_ = -1;
    std::optional<Pipe> pipe_;
    std::optional<Scratch> tmp_;
};

// Use the resident session where it can answer exactly, otherwise a fresh worker.
Wait local_check(ResidentChild& resident, const front::Task& local, const fs::path& dir, Deadline deadline,
                 std::string& events, EngineRun operation) {
    if (resident_allowed(local)) {
        const auto outcome = resident.run(local, dir, deadline, events, operation);
        if (outcome != ResidentChild::Outcome::fallback)
            return {0, outcome == ResidentChild::Outcome::timed_out};
        events.clear();
    }
    return run_worker(local, dir, deadline, events, operation);
}

void check_options(const front::Task& task) {
    if (task.mode.value == front::Mode::simulate) return;
    if (!task.params.empty()) {
        const auto& param = task.params.front();
        throw std::runtime_error(param.source->file.string() + ":" + std::to_string(param.source->line) +
                                 ": param " + param.value.name + " is not supported");
    }
    if (task.clock) std::cout << "  clock " << task.clock->value << " is recorded only\n";
    if (task.level.value == front::Level::word && !on_path("yices-smt2")) {
        const auto& level = task.level.source.value();
        throw std::runtime_error(level.file.string() + ":" + std::to_string(level.line) +
                                 ": [options] level word: yices-smt2 not found in PATH; "
                                 "install yices or add its directory to PATH");
    }
    // The kind/PDR Büchi conversion uses Spot. A BTOR2 or AIGER model has no SVA, so
    // Crisp never lowers anything through Spot there (spec 50).
    const auto unbounded = [](front::Mode mode) { return mode == front::Mode::kind || mode == front::Mode::pdr; };
    auto mode = task.mode;
    for (const auto& obligation : task.obligations)
        if (!unbounded(mode.value) && unbounded(obligation.mode->value)) mode = *obligation.mode;
    if (unbounded(mode.value) && !front::model_task(task) && !on_path("ltl2tgba")) {
        const auto& source = mode.source.value();
        throw std::runtime_error(source.file.string() + ":" + std::to_string(source.line) + ": [options] mode " +
                                 std::string(front::spelling(mode.value)) +
                                 ": ltl2tgba not found in PATH; install Spot "
                                 "(https://spot.lre.epita.fr/install.html) or add its bin directory to PATH");
    }
    if (task.smart.value == front::ToolUse::only)
        throw std::runtime_error("smart only is not supported");
    if (task.certify.value) {
        const auto& source = task.certify.source.value();
        try {
            certification_tools();
        } catch (const std::exception& error) {
            throw std::runtime_error(source.file.string() + ":" + std::to_string(source.line) +
                                     ": [options] certify on: " + error.what() + ", or write certify off");
        }
    }
}

struct Property {
    std::string name, status, detail;
    std::string vacuity = "unchecked";
    bool has_antecedent = false;
    std::string_view vacuity_value() const {
        if (status == "refuted" && vacuity != "not applicable") return "triggered";
        return vacuity;
    }
};

using DesignAssumptions = std::vector<std::tuple<std::string, std::string, std::string>>; // name, location, expression hash
using OriginalAssumptions = std::function<const DesignAssumptions&(front::Frontend, Deadline)>;

struct TaskEvents {
    std::vector<Property> properties;
    std::set<std::string> targets;
    std::vector<VevalLanding> landings; // veval: the local checks
    std::vector<std::string> undriven;
    std::map<std::size_t, std::string> witness_unavailable;
    std::map<std::size_t, std::string> hwmcc_unavailable; // spec 56
    std::string configuration; // the engine stopped before any check (missing tool)
    bool announced = false;    // properties lists all of them
    bool primary_complete = false;
    // Composed proofs (spec 47).
    std::string ebmc;                    // "EBMC <version>: <options>"
    std::string unsupported;             // the obligation could not be checked in this build
    std::vector<std::string> instances;  // EngineRun::instances
    std::vector<std::string> cuts;       // EBMC E47 records, "<name>:<width> state|net"
    std::string injection_error;
    std::string cut_error;               // EBMC E47 rejected a cut pattern
    std::map<std::size_t, std::string> locations;
    DesignAssumptions assumptions;
    std::optional<front::Frontend> assumption_frontend;
};

}  // namespace

// Fields in order, each quoted, so that names and paths may hold any text.
std::string encode(const VevalLanding& landing) {
    std::ostringstream out;
    out << std::quoted(landing.property) << std::quoted(landing.instance) << landing.depth << ' ' << landing.product
        << std::quoted(landing.wrapper) << std::quoted(landing.label) << std::quoted(landing.reset ? landing.reset->signal : "")
        << (landing.reset && landing.reset->polarity == front::Polarity::low) << ' ' << std::quoted(landing.unsupported)
        << std::quoted(landing.missing);
    return out.str();
}

VevalLanding decode_landing(const std::string& text) {
    std::istringstream in(text);
    VevalLanding landing;
    std::string reset;
    bool low;
    in >> std::quoted(landing.property) >> std::quoted(landing.instance) >> landing.depth >> landing.product >>
        std::quoted(landing.wrapper) >> std::quoted(landing.label) >> std::quoted(reset) >> low >>
        std::quoted(landing.unsupported) >> std::quoted(landing.missing);
    if (!in) throw std::runtime_error("invalid veval landing record");
    if (!reset.empty()) landing.reset = front::Reset{reset, low ? front::Polarity::low : front::Polarity::high};
    return landing;
}

namespace {

TaskEvents read_events(const std::string& events) {
    TaskEvents result;
    auto& properties = result.properties;
    std::istringstream input(events);
    std::size_t index;
    std::string status, detail;
    // A killed worker may have written only part of its final record.
    while (input >> index >> status >> std::quoted(detail) && input.get() == '\n') {
        if (status == "undriven")
            result.undriven.push_back(detail);
        else if (status == "landing")
            result.landings.push_back(decode_landing(detail));
        else if (status == "witness-unavailable")
            result.witness_unavailable.insert_or_assign(index, detail);
        else if (status == "hwmcc-witness-unavailable")
            result.hwmcc_unavailable.insert_or_assign(index, detail);
        else if (status == "announced") result.announced = true;
        else if (status == "primary-complete")
            result.primary_complete = true;
        else if (status == "configuration")
            result.configuration = detail;
        else if (status == "ebmc")
            result.ebmc = detail;
        else if (status == "injection-error") result.injection_error = detail;
        else if (status == "unsupported")
            result.unsupported = detail;
        else if (status == "instance")
            result.instances.push_back(detail);
        else if (status == "cut")
            result.cuts.push_back(detail);
        else if (status == "cut-error")
            result.cut_error = detail;
        else if (status == "location")
            result.locations.insert_or_assign(index, detail);
        else if (status == "assumption") {
            std::istringstream record(detail);
            auto& [name, location, expression] = result.assumptions.emplace_back();
            if (!(record >> std::quoted(name) >> std::quoted(location) >> std::quoted(expression)))
                throw std::runtime_error("invalid assumption record");
        }
        else if (status == "assumptions-complete")
            result.assumption_frontend = detail == "slang" ? front::Frontend::slang : front::Frontend::native;
        else if (status == "pending" && index == properties.size())
            properties.push_back({detail, status, {}});
        else if (status == "haggis-target")
            result.targets.insert(properties.at(index).name);
        else if (status == "vacuity")
            properties.at(index).vacuity = detail;
        else if (status == "antecedent")
            properties.at(index).has_antecedent = true;
        else {
            auto& property = properties.at(index);
            property.status = status;
            property.detail = detail;
        }
    }
    return result;
}

fs::path task_output_dir(const front::Task& task) {
    auto dir = task.salt_file.stem().string();
    if (task.name) dir += "_" + task.name->value;
    if (dir == "." || dir == "..")
        throw std::runtime_error("cannot use '" + dir + "' as an output directory name");
    return fs::path("crisp-out") / dir;
}

// Only the parent writes this run's file. A flushed, newline-terminated row
// is available to readers even if the next worker and its parent are killed.
class TaskProgress {
    std::string path;
    std::unique_ptr<FILE, decltype(&std::fclose)> stream{nullptr, &std::fclose};

    void append(const std::string& line) {
        if (std::fwrite(line.data(), 1, line.size(), stream.get()) != line.size() || std::fflush(stream.get()) != 0)
            throw std::system_error(errno, std::generic_category(), "write " + path);
    }

public:
    explicit TaskProgress(const fs::path& dir) : path((dir / "progress-XXXXXX.tsv").string()) {
        std::error_code error;
        fs::create_directories(dir, error);
        if (error) throw std::system_error(error, "create " + path);
        const int fd = ::mkstemps(path.data(), 4);
        if (fd < 0) throw std::system_error(errno, std::generic_category(), "create " + path);
        stream.reset(::fdopen(fd, "w"));
        if (!stream) {
            const int reason = errno;
            ::close(fd);
            throw std::system_error(reason, std::generic_category(), "open " + path);
        }
        append("stage\tproperty\tinstance\tstatus\tdetail\tvacuity\n");
        std::cout << "  progress  " << path << std::endl;
    }

    std::string artifact_tag() const { return fs::path(path).stem().string(); }

    void record(std::string_view stage, const Property& p, std::string_view instance = {}) {
        std::string row;
        const std::string_view fields[] = {stage, p.name, instance, p.status, p.detail, p.vacuity_value()};
        for (auto field : fields) {
            for (char c : field) {
                switch (c) {
                case '\\': row += "\\\\"; break;
                case '\t': row += "\\t"; break;
                case '\r': row += "\\r"; break;
                case '\n': row += "\\n"; break;
                default: row += c;
                }
            }
            row += '\t';
        }
        row.back() = '\n';
        append(row);
    }
};

// The file or directory called name, with suffix. A longer one than the 255 bytes a file system accepts keeps its start
// and the hash of the whole name; no short name contains the "%~" between them.
std::string file_name(const std::string& name, const std::string& suffix = {}) {
    std::string file;
    for (char c : name) {
        if (c == '/') file += "%2F";
        else if (c == '%') file += "%25";
        else file += c;
    }
    constexpr std::size_t limit = 255;
    if (file.size() + suffix.size() > limit) {
        const auto tail = "%~" + sha256(name);
        file = file.substr(0, limit - tail.size() - suffix.size()) + tail;
    }
    return file + suffix;
}

fs::path wave_path(const front::Task& task, const std::string& name) {
    return task_output_dir(task) / file_name(name, ".vcd");
}

// Rename publishes a complete trace and replaces an existing file atomically.
// For shared sources and cross-filesystem moves, finish a local copy before the rename.
bool publish_file(const fs::path& from, const fs::path& to, Clock::time_point deadline, bool keep_source = false) {
    fs::create_directories(to.parent_path());
    std::error_code error;
    if (!keep_source) {
        fs::rename(from, to, error);
        if (!error) return true;
        if (error != std::errc::cross_device_link) throw fs::filesystem_error("publish file", from, to, error);
    }
    auto staging = (to.parent_path() / ".crisp-publish.XXXXXX").string();
    const int fd = ::mkstemp(staging.data());
    if (fd < 0) throw os_error("create temporary file");
    ::close(fd);
    try {
        std::ifstream in(from, std::ios::binary);
        in.exceptions(std::ios::badbit);
        if (!in) throw std::runtime_error("could not open " + from.string());
        std::ofstream out(staging, std::ios::binary);
        out.exceptions(std::ios::badbit | std::ios::failbit);
        char block[64 * 1024];
        while (in.read(block, sizeof(block)) || in.gcount()) {
            if (Clock::now() >= deadline) {
                fs::remove(staging);
                return false;
            }
            out.write(block, in.gcount());
        }
        out.close();
        fs::rename(staging, to);
    } catch (...) {
        fs::remove(staging, error);
        throw;
    }
    return true;
}
fs::path component_executable(const char* env, const char* name, const char* source_path) {
    if (const char* path = std::getenv(env))
        return fs::absolute(path);

    const auto bin = current_executable().parent_path();
    const auto sibling = bin / name;
    if (fs::is_regular_file(sibling)) return sibling;
    return bin.parent_path() / source_path;
}

// "<.salt>:<line>:" of the rtl-mode line, or of the task when the key is not written.
std::string rtl_mode_location(const front::Task& task) {
    const auto& source = task.rtl_mode.source ? task.rtl_mode.source : task.name ? task.name->source : std::nullopt;
    if (source) return source->file.string() + ":" + std::to_string(source->line) + ":";
    return task.salt_file.string() + ":";
}

// slang's error diagnostics: each starts with "<file>:<line>:<col>: error: " or
// "error: " and continues with the source excerpt; notes after an error belong to it.
std::string slang_errors(const std::string& log) {
    static const std::regex header(R"(^(?:\S.*:\d+:\d+: )?(error|fatal error|warning|note): .*)");
    std::istringstream lines(log);
    std::string kept, line;
    bool keep = false;
    for (std::smatch match; std::getline(lines, line);) {
        if (std::regex_match(line, match, header)) {
            const auto severity = match[1].str();
            keep = severity == "error" || severity == "fatal error" || (keep && severity == "note");
        }
        if (keep) kept += line + '\n';
    }
    return kept.empty() ? log : kept;
}

// rtl-mode strict (spec 23): slang parses and fully elaborates exactly the input
// that EBMC gets, within the task's timeout and memory limit. Returns false after
// printing slang's errors.
bool check_rtl(const front::Task& task, const fs::path& scratch, Clock::time_point deadline) {
    const auto executable = component_executable("CRISP_SLANG", "slang", "src/components/slang/build/bin/slang");
    if (::access(executable.c_str(), X_OK) != 0 || !fs::is_regular_file(executable))
        throw std::runtime_error(rtl_mode_location(task) + " rtl-mode strict: slang not found at " + executable.string() +
                                 ". Run 'make' (or 'make slang') or set CRISP_SLANG, or write rtl-mode relaxed to skip the check");

    std::vector<std::string> args{executable.string(), "--quiet", "--single-unit"};
    for (const auto& dir : task.includes) args.insert(args.end(), {"-I", dir.value.string()});
    for (const auto& define : task.defines)
        args.insert(args.end(), {"-D", define.value.name + (define.value.value ? "=" + *define.value.value : "")});
    if (task.top) args.insert(args.end(), {"--top", task.top->value});
    for (const auto& file : task.files) args.push_back(fs::absolute(file.value).string());

    const auto log_path = scratch / "slang.log";
    const auto wait = run_tool(task, std::move(args), deadline, [&] {
        if (!std::freopen(log_path.c_str(), "w", stdout) || ::dup2(STDOUT_FILENO, STDERR_FILENO) < 0)
            throw os_error("redirect slang");
        // slang prints source paths relative to its working directory: use the .salt's.
        fs::current_path(task.salt_file.parent_path());
    });
    if (wait.timed_out) throw std::runtime_error("the strict RTL check (slang) exceeded the task timeout");
    if (WIFEXITED(wait.status) && WEXITSTATUS(wait.status) == 0) return true;

    std::ifstream in(log_path);
    std::ostringstream log;
    log << in.rdbuf();
    std::cerr << "crisp: " << rtl_mode_location(task)
              << " strict RTL check failed (slang); write rtl-mode relaxed to skip it\n";
    if (WIFSIGNALED(wait.status)) std::cerr << "crisp: slang terminated by signal " << WTERMSIG(wait.status) << '\n';
    std::cerr << slang_errors(log.str());
    return false;
}

// Spec 23 section 8: under rtl-mode strict, EBMC's native front end rejects a
// compile-time out-of-range read with range-oob before building the model.
// Print Crisp's line, then EBMC's diagnostics. Returns false for any other failure.
bool constant_oob_rejected(const front::Task& task, const fs::path& diagnostics) {
    if (task.frontend.value != front::Frontend::native || task.rtl_mode.value != front::RtlMode::strict) return false;
    std::ifstream in(diagnostics);
    std::ostringstream log;
    log << in.rdbuf();
    if (log.str().find("range-oob") == std::string::npos) return false;
    std::cerr << "crisp: " << rtl_mode_location(task)
              << " constant out-of-range read (EBMC range-oob); write rtl-mode relaxed to read the extra bits as x\n"
              << log.str();
    return true;
}

fs::path malt_executable(const fs::path& bin) {
    if (const char* path = std::getenv("CRISP_MALT")) return fs::absolute(path);
    if (const char* path = std::getenv("CRISP_SMART")) return fs::absolute(path);
    if (fs::is_regular_file(bin / "malt") && ::access((bin / "malt").c_str(), X_OK) == 0) return bin / "malt";
    if (auto path = find_on_path("malt"); !path.empty()) return path;
    return bin.parent_path() / "dist/bin/malt";
}

void mine(const front::Task& task, const fs::path& scratch, Clock::time_point deadline) {
    const auto bin = current_executable().parent_path();
    const auto executable = malt_executable(bin);
    if (::access(executable.c_str(), X_OK) != 0 || !fs::is_regular_file(executable))
        throw std::runtime_error("MALT executable not found at " + executable.string() +
                                 ". Run 'make malt' or set CRISP_MALT");

    const auto ebmc = bin / (fs::is_regular_file(bin / "ebmc-slang") ? "ebmc-slang" : "ebmc");
    std::vector<std::string> args{executable.string(), "mine", "--ebmc", ebmc.string(),
                                  "--workdir", (scratch / "malt").string(),
                                  "--output", (scratch / "smart_assertion.sv").string(),
                                  "--timeout", std::to_string(task.timeout_seconds.value)};
    if (task.top) args.insert(args.end(), {"--top", task.top->value});
    if (task.clock) args.insert(args.end(), {"--clock", task.clock->value});
    if (task.reset) {
        args.insert(args.end(), {"--reset", task.reset->value.signal});
        if (task.reset->value.polarity == front::Polarity::low) args.push_back("--active-low");
    }
    if (task.thread.value) args.insert(args.end(), {"--jobs", std::to_string(task.thread.value)});
    for (const auto& dir : task.includes) args.insert(args.end(), {"-I", fs::absolute(dir.value).string()});
    for (const auto& define : task.defines)
        args.insert(args.end(), {"-D", define.value.name + (define.value.value ? "=" + *define.value.value : "")});
    for (const auto& file : task.files) args.push_back(fs::absolute(file.value).string());

    const auto wait = run_tool(task, std::move(args), deadline);
    if (wait.timed_out) throw std::runtime_error("SMART exceeded the task timeout");
    if (!WIFEXITED(wait.status) || WEXITSTATUS(wait.status) != 0)
        throw std::runtime_error("SMART mining failed");
}

// ---- veval (spec 25) ----

// A per-run EBMC failure: the whole log goes to stderr, and the detail is its last error line (slang ends a diagnostic
// with source and caret lines), else its last line.
std::string ebmc_failed(const fs::path& file, const std::string& run) {
    std::ifstream in(file);
    std::string log, latest, error;
    for (std::string line; std::getline(in, line);) {
        log += line + '\n';
        if (line.empty()) continue;
        if (line.find("error") != std::string::npos) error = line;
        latest = std::move(line);
    }
    static std::set<std::string> relayed; // one landing fails once per property; print each log once
    if (!log.empty() && relayed.insert(run + '\n' + log).second)
        std::cerr << "crisp: EBMC failed for " + run + ":\n" + log;
    return "EBMC failed: " + (error.empty() ? latest : error);
}

using LocalVacuity = std::function<void(Property&, Deadline)>;

struct HaggisHint {
    VevalLanding landing;
    fs::path local_cex_vcd;
};

// A task replays plans over one set of unchanged source files. All its
// reports, including the updates after controls, identify that same input.
class InputDigests {
    using Stamp = std::tuple<dev_t, ino_t, off_t, time_t, long>;
    std::map<fs::path, std::pair<Stamp, std::string>> inputs;

    static Stamp stamp(const fs::path& path) {
        struct stat info{};
        if (::stat(path.c_str(), &info) != 0) throw os_error("stat composition input");
#ifdef __APPLE__
        const auto changed = info.st_ctimespec;
#else
        const auto changed = info.st_ctim;
#endif
        return {info.st_dev, info.st_ino, info.st_size, changed.tv_sec, changed.tv_nsec};
    }

public:
    void check(const front::Task& task) {
        for (const auto& file : task.files) {
            const auto& path = file.value;
            const auto current = stamp(path);
            const auto found = inputs.find(path);
            if (found == inputs.end()) {
                std::ifstream in(path, std::ios::binary);
                std::ostringstream text;
                text << in.rdbuf();
                const auto contents = text.str();
                if (!in || contents.size() != static_cast<std::size_t>(std::get<2>(current)))
                    throw std::runtime_error("cannot read composition input: " + path.string());
                if (current == stamp(path)) {
                    inputs.emplace(path, std::make_pair(current, sha256(contents)));
                    continue;
                }
            } else if (current == found->second.first) continue;
            throw std::runtime_error("input changed during composition: " + path.string());
        }
    }

    const std::string& get(const fs::path& path) const { return inputs.at(path).second; }
};

struct LocalResult {
    InputDigests inputs;
    std::vector<Property> lines;   // one per selected assertion, in source order
    std::set<std::string> decided; // conclusive local verdicts
    std::map<std::string, LocalVacuity> vacuity;
    std::set<std::string> targets;
    std::map<std::string, HaggisHint> hints;
    std::map<front::Frontend, DesignAssumptions> assumptions;
    bool failed = false, timed_out = false;
    std::shared_ptr<ResidentChild> resident = std::make_shared<ResidentChild>();
};

// Lower in one worker; then check each landing in its own worker, deepest
// first, moving up one level after a local counterexample (algorithm 1).
void run_veval(const front::Task& task, const fs::path& scratch, Deadline deadline,
               const std::string& timeout, TaskProgress& progress, LocalResult& result) {
    std::string events;
    const bool haggis = task.haggis.value != front::ToolUse::off && task.veval.value != front::ToolUse::only;
    if (haggis && Clock::now() >= deadline) return;
    const auto lowered = run_worker(task, scratch, deadline, events, EngineRun::lower);
    auto lowering = read_events(events);
    if (result.lines.empty()) result.lines = std::move(lowering.properties);
    if (lowered.timed_out) {
        result.timed_out = !haggis;
        for (auto& p : result.lines) p = {p.name, "unknown", timeout + " (veval)"};
        return;
    }
    if (lowered.status != 0) {
        // With veval off, lowering supplies optional hints only.
        result.failed = task.veval.value != front::ToolUse::off;
        return;
    }
    const auto& jobs = lowering.landings;
    if (haggis)
        for (const auto& job : jobs) {
            auto& hint = result.hints[job.property];
            if (job.depth >= hint.landing.depth) hint.landing = job;
        }
    if (task.veval.value == front::ToolUse::off) return;
    // The landings of a property are nested: an instance comes before the ones below it.
    std::map<std::string, std::vector<std::size_t>> chains;
    for (std::size_t i = 0; i < jobs.size(); ++i)
        if (!haggis || result.targets.count(jobs[i].property)) chains[jobs[i].property].push_back(i);
    std::map<std::size_t, std::deque<std::size_t>, std::greater<>> work; // by depth
    const auto enqueue_deepest = [&](std::vector<std::size_t>& chain) {
        if (chain.empty()) return;
        work[jobs[chain.back()].depth].push_back(chain.back());
        chain.pop_back();
    };
    for (auto& [property, chain] : chains) enqueue_deepest(chain);

    std::map<std::string, Property> decided;
    std::map<std::string, std::vector<std::string>> notes;
    std::size_t checks = 0;
    bool expired = false;
    while (!work.empty()) {
        const auto next = work.begin();
        const auto& job = jobs[next->second.front()];
        next->second.pop_front();
        if (next->second.empty()) work.erase(next);
        if (Clock::now() >= deadline) {
            expired = true;
            break;
        }
        if (!job.unsupported.empty()) {
            notes[job.property].push_back(job.instance + ": no local conclusion, Crisp cannot state its " + job.unsupported);
            continue;
        }
        const auto dir = scratch / "veval" / ("check" + std::to_string(checks++));
        fs::create_directories(dir);
        auto local = task;
        local.files.push_back({job.product, task.veval.source});
        local.top = front::Setting<std::string>{job.wrapper, task.veval.source};
        local.reset.reset();
        if (job.reset) local.reset = front::Setting<front::Reset>{*job.reset, task.veval.source};
        local.clock.reset();
        // The product is stated in cycles, and so is its depth: never in event slots (engine.cpp, clock_mode).
        if (local.depth) local.depth->source.reset();
        local.properties = {{job.wrapper + "." + job.label, task.veval.source}};
        local.smart = {front::ToolUse::off, {}};
        local.veval = {front::ToolUse::off, {}};
        local.haggis = {front::ToolUse::off, {}};
        std::string local_events;
        const auto wait = local_check(*result.resident, local, dir, deadline, local_events, EngineRun::solve_primary);
        const auto checked = read_events(local_events);
        std::string status = "error", detail = "EBMC returned no result";
        if (checked.properties.size() == 1 && checked.properties.front().status != "pending") {
            status = checked.properties.front().status;
            detail = checked.properties.front().detail;
        }
        const auto& context = job.missing;
        const bool has_result = status == "proved" || status == "passed" || status == "refuted";
        if (wait.timed_out && !has_result) {
            expired = true;
            progress.record("local", {job.property, "unknown", timeout + context}, job.instance);
            break;
        }
        if (!has_result && (!WIFEXITED(wait.status) || WEXITSTATUS(wait.status) != 0)) {
            status = "error";
            detail = ebmc_failed(dir / "diagnostics.log", job.instance);
        }
        if (status == "proved") {
            decided[job.property] = {job.property, "proved", "proved in " + job.instance + " (veval)" + context};
        } else if (status == "passed") {
            decided[job.property] = {job.property, "passed",
                                     "passed in " + job.instance + " (veval), " + detail + context};
        } else if (status == "refuted") {
            auto trace = dir / "0.vcd";
            // publish_file moves its source. Keep the deepest trace beside its product until synthesis ends.
            const auto hint = result.hints.find(job.property);
            if (detail.empty() && hint != result.hints.end() && hint->second.landing.depth == job.depth) {
                hint->second.local_cex_vcd = trace;
                trace = dir / "publish.vcd";
                fs::create_hard_link(hint->second.local_cex_vcd, trace);
            }
            const auto wave = task_output_dir(task) / "veval" / file_name(job.property) / file_name(job.instance, ".vcd");
            if (!detail.empty()) {
                detail = "local counterexample in " + job.instance + " (" + detail + ")" + context;
                notes[job.property].push_back(detail);
            } else if (publish_file(trace, wave, deadline)) {
                detail = "local counterexample in " + job.instance + " " + wave.string() + context;
                notes[job.property].push_back(detail);
            } else {
                detail = timeout + " publishing local VCD" + context;
            }
            enqueue_deepest(chains.at(job.property));
        } else {
            notes[job.property].push_back(job.instance + ": no local conclusion (" + detail + ")" + context);
            detail += context;
        }
        if (const auto found = decided.find(job.property); found != decided.end()) {
            progress.record("local", found->second, job.instance);
            if (checked.properties.front().has_antecedent) {
                const auto directory = dir / "vacuity";
                result.vacuity[job.property] = [resident = result.resident, task = std::move(local), directory](
                                                  Property& line, Deadline end) {
                    std::string events;
                    fs::create_directories(directory);
                    local_check(*resident, task, directory, end, events, EngineRun::vacuity);
                    const auto checked = read_events(events);
                    if (checked.properties.size() == 1) line.vacuity = checked.properties.front().vacuity;
                };
            } else progress.record("final", found->second);
        } else {
            progress.record("local", {job.property, status, detail}, job.instance);
        }
    }

    result.timed_out = expired && !haggis;
    for (auto& p : result.lines) {
        if (const auto found = decided.find(p.name); found != decided.end()) {
            p = found->second;
            result.decided.insert(p.name);
            continue;
        }
        const bool unlowered = p.status == "unlowered";
        std::string detail = unlowered ? p.detail : "";
        for (const auto& note : notes[p.name]) detail += (detail.empty() ? "" : "; ") + note;
        if (expired) detail = timeout + (detail.empty() ? "" : "; " + detail);
        else if (detail.empty()) detail = "no landing";
        p.status = "unknown";
        p.detail = "veval: " + detail;
        // In only mode this is the CLI's final decision. A deadline alone
        // supplies no evidence for landings that never returned a result.
        if (task.veval.value == front::ToolUse::only &&
            (!expired || unlowered || !notes[p.name].empty()))
            progress.record("final", p);
    }
}

// ---- Haggis v3 ----
// Both processes share the working directory. Shorten only the socket address
// so scratch and output stay on the same filesystem for atomic publication.
fs::path checker_socket(const fs::path& scratch) {
    const auto path = scratch / "haggis-checker.sock";
    return path.native().size() < sizeof(sockaddr_un::sun_path) ? path : path.lexically_relative(fs::current_path());
}

std::uint64_t checker_jobs(const front::Task& task) {
    return task.thread.value ? std::min<std::uint64_t>(task.thread.value, 4) : 2;
}

// One query per connection. Each supervisor keeps an untouched copy of
// the opened design from which it can replace a killed or failed worker.
class CheckerServer {
    const front::Task& task;
    const fs::path scratch, path;
    Deadline limit;
    int listener = -1;
    Pipe control;
    Pipe opened;
    pid_t pid = -1;
    unsigned query = 0;

    static std::string reply(const std::string& status, const std::string& detail, const jsont& vcd = {}) {
        std::ostringstream out;
        out << R"({"status":)" << json_stringt{status} << R"(,"detail":)" << json_stringt{detail}
            << R"(,"vcd":)" << vcd << "}\n";
        return out.str();
    }

    std::string check(const std::string& line, Resident* base, int client, ResidentChild* warm) {
        jsont q;
        null_message_handlert messages;
        std::istringstream input(line);
        if (parse_json(input, "checker", messages, q) || !q.is_object())
            return reply("unsupported", "invalid checker request");
        const auto& fields = to_json_object(q);
        for (const auto* key : {"depth", "assumes_sv", "vcd_out"})
            if (fields.find(key) == fields.end()) return reply("unsupported", std::string("missing ") + key);
        const auto positive = [](const jsont& field) {
            unsigned n = 0;
            const auto end = field.value.data() + field.value.size();
            const auto parsed = std::from_chars(field.value.data(), end, n);
            if (!field.is_number() || parsed.ec != std::errc{} || parsed.ptr != end || !n)
                throw std::invalid_argument("expected a positive integer");
            return n;
        };
        const auto text = [](const jsont& field) {
            if (!field.is_string() || field.value.empty() || field.value.find_first_of("\r\n\0", 0, 3) != std::string::npos)
                throw std::invalid_argument("expected a nonempty string");
            return field.value;
        };
        const auto deadline = std::min(limit, Clock::now() + std::chrono::seconds(positive(q["timeout_seconds"])));
        const auto goal = text(q["goal"]);
        if (goal.find_first_of("*?") != std::string::npos) return reply("unsupported", "expected an exact goal");
        const auto mode = text(q["mode"]);
        if (mode != "kind" && !(mode == "pdr" && q["depth"].is_null()))
            return reply("unsupported", "invalid mode or depth");
        auto local = search_task(task, goal, mode == "kind" ? positive(q["depth"]) : 0);
        ObligationInputs inputs;
        if (!q["cuts"].is_array()) return reply("unsupported", "expected cuts array");
        for (const auto& cut : to_json_array(q["cuts"])) inputs.cuts.push_back(text(cut));
        if (!q["inject"].is_null()) {
            if (!q["inject"].is_array()) return reply("unsupported", "expected inject array");
            for (const auto& entry : to_json_array(q["inject"])) {
                if (!entry.is_object()) return reply("unsupported", "expected injection object");
                if (!entry["item"].is_string()) return reply("unsupported", "expected injection item");
                auto item = entry["item"].value;
                const auto start = item.find_first_not_of(" \t\r\n");
                if (start == std::string::npos || item.find('\0') != std::string::npos)
                    return reply("unsupported", "invalid injection item");
                // Both frontends require a unique label for an appended property.
                if (item.compare(start, 6, "assume") == 0 && item.find_first_of(" \t\r\n", start) == start + 6)
                    item = "__crisp_assume_" + std::to_string(inputs.inject.size()) + ": " + item;
                inputs.inject.emplace_back(text(entry["module"]), item);
            }
        }
        const auto& vcd = q["vcd_out"];
        if (!vcd.is_null()) text(vcd);
        Scratch work(scratch, "query.XXXXXX");
        const auto& dir = work.path;
        Wait wait;
        TaskEvents result;
        const bool monitor = !q["assumes_sv"].is_null();
        if (monitor) text(q["assumes_sv"]);
        auto* session = monitor && inputs.inject.empty() ? nullptr : base;
        for (;;) {
            if (Clock::now() >= deadline) return reply("unknown", "checker timeout");
            if (session) inputs.query = query++;
            else if (monitor) {
                const auto file = fs::absolute(q["assumes_sv"].value);
                if (!fs::is_regular_file(file)) return reply("unsupported", "missing " + file.string());
                if (!std::ifstream(file)) return reply("unsupported", "cannot read " + file.string());
                local.files.push_back({file, task.haggis.source});
                inputs.inject.clear();
            }
            std::string events;
            // Monitors and injections keep their private worker. On failure
            // retry the original request once, within the same deadline.
            if (warm && session && !monitor && inputs.inject.empty()) {
                const auto status = warm->run(local, dir, deadline, events, EngineRun::search,
                                              inputs.cuts, client, control.fd[0]);
                if (status == ResidentChild::Outcome::answered) {
                    result = read_events(events);
                    break;
                }
                if (status == ResidentChild::Outcome::timed_out || Clock::now() >= deadline)
                    return reply("unknown", "checker timeout");
                events.clear();
            }
            Worker worker(local, dir, deadline, EngineRun::search, {}, inputs, session);
            pollfd cancel[] = {{control.fd[0], POLLIN, 0}, {client, 0, 0}};
            for (;;) {
                if (auto done = worker.poll(events)) {
                    wait = *done;
                    break;
                }
                if (::poll(cancel, 2, 2) > 0) return reply("unknown", "checker timeout");
            }
            if (wait.timed_out) return reply("unknown", "checker timeout");
            result = read_events(events);
            if (!session || !monitor || result.injection_error.empty()) break;
            session = nullptr; // retry with the monitor within the original deadline
            inputs.query.reset();
        }
        if (!result.injection_error.empty()) return reply("unsupported", result.injection_error);
        for (const auto& reason : {result.cut_error, result.configuration, result.unsupported})
            if (!reason.empty()) return reply("unsupported", reason);
        if (wait.status != 0) {
            const auto reason = ebmc_failed(dir / "diagnostics.log", goal);
            const bool resource = WIFSIGNALED(wait.status) || reason.find("out of memory") != std::string::npos ||
                                  reason.find("exhausted available memory") != std::string::npos;
            return reply(resource ? "unknown" : "unsupported", reason);
        }
        if (result.properties.size() != 1 || result.properties.front().name != goal)
            return reply("unsupported", "unknown property " + goal);
        const auto& p = result.properties.front();
        if (p.status == "refuted" && !vcd.is_null() && fs::is_regular_file(dir / "0.vcd") &&
            publish_file(dir / "0.vcd", fs::absolute(vcd.value), deadline))
            return reply(p.status, p.detail, vcd);
        if (p.status == "proved" || p.status == "refuted") return reply(p.status, p.detail);
        return reply(p.status == "error" ? "unsupported" : "unknown", p.detail);
    }

    bool ready(int fd, short events) const {
        pollfd p[] = {{fd, events, 0}, {control.fd[0], POLLIN, 0}};
        while (Clock::now() < limit) {
            const int n = ::poll(p, 2, 20);
            if (n > 0) return !p[1].revents && (p[0].revents & events);
            if (n < 0 && errno != EINTR) break;
        }
        return false;
    }

    void serve() {
        std::shared_ptr<Resident> base;
        auto local = task;
        local.mode.value = front::Mode::pdr; // opening is independent of the outer task's mode
        local.depth.reset();
        if (resident_allowed(local)) {
            try {
                base = open_resident(local, ResidentMode::fork_base);
            } catch (...) {
                // The standalone worker will report any elaboration failure.
            }
        }
        const bool reuse = base && lazy_elaboration(local) && !std::getenv("CRISP_DUMP_DIR");
        std::vector<pid_t> peers;
        // Multiple processes can observe the same readiness notification.
        // A lost accept race must return to poll to keep shutdown interruptible.
        if (reuse && ::fcntl(listener, F_SETFL, O_NONBLOCK) == 0) {
            for (std::uint64_t i = 1; i < checker_jobs(task); ++i) {
                pid_t peer;
                try {
                    peer = fork_group();
                } catch (const std::system_error&) {
                    break; // serve with the workers already available
                }
                if (peer == 0) {
                    opened.close_end(1);
                    try {
                        dispatch(base.get(), true);
                    } catch (...) {
                        ::_exit(2);
                    }
                    ::_exit(0);
                }
                peers.push_back(peer);
            }
        }
        dispatch(base.get(), reuse);
        const auto until = Clock::now() + std::chrono::milliseconds(50);
        for (const auto peer : peers) wait_group(peer, until);
    }

    void dispatch(Resident* base, bool reuse) {
        ResidentChild worker(scratch);
        for (;;) {
            if (reuse) {
                try {
                    worker.prepare_search(task, base);
                } catch (const std::system_error&) {
                    reuse = false; // the original per-check path is still available
                }
            }
            if (opened.fd[1] >= 0) {
                const char mark = '1';
                const auto ignored = ::write(opened.fd[1], &mark, 1);
                (void)ignored;
                opened.close_end(1);
            }
            if (!ready(listener, POLLIN)) return;
            const int fd = ::accept(listener, nullptr, nullptr);
            if (fd < 0) continue;
            if (::fcntl(fd, F_SETFD, FD_CLOEXEC) < 0) {
                ::close(fd);
                continue;
            }
            std::string line, response;
            char block[8192];
            while (ready(fd, POLLIN)) {
                const auto n = ::recv(fd, block, sizeof(block), 0);
                if (n < 0) {
                    if (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK) continue;
                    break;
                }
                if (n == 0) break;
                line.append(block, n);
                const auto end = line.find('\n');
                if (end == std::string::npos) continue;
                try {
                    response = check(line.substr(0, end), base, fd, reuse ? &worker : nullptr);
                } catch (const std::invalid_argument& e) {
                    response = reply("unsupported", e.what());
                } catch (const std::exception& e) {
                    response = reply("unknown", e.what());
                }
                break;
            }
            for (std::size_t sent = 0; sent < response.size() && ready(fd, POLLOUT);) {
                const auto n = ::send(fd, response.data() + sent, response.size() - sent, MSG_NOSIGNAL | MSG_DONTWAIT);
                if (n < 0) {
                    if (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK) continue;
                    break;
                }
                if (n == 0) break;
                sent += n;
            }
            ::shutdown(fd, SHUT_RDWR);
            ::close(fd);
        }
    }

public:
    CheckerServer(const front::Task& task, const fs::path& scratch, Deadline limit)
        : task(task), scratch(scratch), path(checker_socket(scratch)), limit(limit) {
        sockaddr_un addr{};
        addr.sun_family = AF_UNIX;
        if (path.native().size() >= sizeof(addr.sun_path)) throw std::runtime_error("checker socket path too long");
        std::strcpy(addr.sun_path, path.c_str());
        listener = ::socket(AF_UNIX, SOCK_STREAM, 0);
        if (listener < 0) throw os_error("create checker socket");
        try {
            for (int fd : control.fd)
                if (::fcntl(fd, F_SETFD, FD_CLOEXEC) < 0) throw os_error("configure checker control");
            for (int fd : opened.fd)
                if (::fcntl(fd, F_SETFD, FD_CLOEXEC) < 0) throw os_error("configure checker ready pipe");
            if (::fcntl(listener, F_SETFD, FD_CLOEXEC) < 0 ||
                ::bind(listener, reinterpret_cast<sockaddr*>(&addr), sizeof(addr)) < 0 || ::listen(listener, 16) < 0)
                throw os_error("listen on checker socket");
            std::cout.flush();
            std::cerr.flush();
            std::fflush(nullptr);
            pid = fork_group();
            if (pid == 0) {
                control.close_end(1);
                opened.close_end(0);
                try {
                    Scratch tmp(scratch, "resident.XXXXXX");
                    const auto cwd = fs::current_path();
                    enter_worker(task, tmp.path, tmp.path);
                    fs::current_path(cwd);
                    serve();
                } catch (...) {
                    ::_exit(2);
                }
                ::_exit(0);
            }
            control.close_end(0);
            opened.close_end(1);
            ::close(listener);
            listener = -1;
        } catch (...) {
            ::close(listener);
            ::unlink(path.c_str());
            throw;
        }
    }

    CheckerServer(const CheckerServer&) = delete;
    CheckerServer& operator=(const CheckerServer&) = delete;

    // Wait until the resident elaboration finishes and the accept loop is live.
    bool wait_ready(Deadline until) {
        if (opened.fd[0] < 0) return true;
        pollfd p[] = {{opened.fd[0], POLLIN, 0}};
        while (Clock::now() < until) {
            const auto rem = std::chrono::duration_cast<std::chrono::milliseconds>(until - Clock::now()).count();
            const int timeout = static_cast<int>(std::clamp<long long>(rem, 1, 20));
            const int n = ::poll(p, 1, timeout);
            if (n > 0) {
                opened.close_end(0);
                return true;
            }
            if (n < 0 && errno != EINTR) break;
        }
        return false;
    }

    ~CheckerServer() {
        // EOF cancels an active worker. Bound shutdown even during elaboration.
        control.close_end(1);
        wait_group(pid, Clock::now() + std::chrono::milliseconds(250));
        ::unlink(path.c_str());
    }
};

fs::path haggis_executable(const fs::path& bin) {
    if (const char* path = std::getenv("CRISP_HAGGIS"); path && *path) return fs::absolute(path);
    const auto sibling = bin / "haggis";
    if (fs::is_regular_file(sibling) && ::access(sibling.c_str(), X_OK) == 0) return sibling;
    if (auto path = find_on_path("haggis"); !path.empty()) return path;
    return bin.parent_path() / "dist/bin/haggis";
}

// Only EBMC's selection determines the inventory. Lowering supplies optional hints.
void discover_haggis(front::Task& task, const fs::path& scratch, Deadline deadline, LocalResult& local) {
    fs::remove_all(task_output_dir(task) / "haggis");
    std::string events;
    const auto wait = run_worker(task, scratch, deadline, events, EngineRun::discover);
    auto report = read_events(events);
    if (!report.configuration.empty()) throw std::runtime_error(report.configuration);
    if (!wait.timed_out && (wait.status != 0 || !report.announced)) {
        for (const auto& error : report.undriven) std::cerr << "crisp: " << error << '\n';
        throw std::runtime_error(ebmc_failed(scratch / "diagnostics.log", "Haggis assertion discovery"));
    }
    local.timed_out = wait.timed_out;
    local.targets = std::move(report.targets);
    if (report.assumption_frontend) local.assumptions.emplace(*report.assumption_frontend, std::move(report.assumptions));
    local.lines = std::move(report.properties);
    if (wait.timed_out) {
        for (auto& p : local.lines) p = {p.name, "unknown", "timeout during assertion discovery"};
    } else if (!task.top && !local.lines.empty()) {
        const auto& name = local.lines.front().name;
        const auto top = name.substr(0, name.find('.'));
        for (const auto& p : local.lines)
            if (p.name.rfind(top + ".", 0) != 0) throw std::runtime_error("specify a single [design] top for Haggis");
        task.top = front::Setting<std::string>{top, task.haggis.source};
    }
}

json_objectt haggis_request(const front::Task& task, const fs::path& scratch, std::int64_t budget,
                     const fs::path& crisp, json_arrayt properties) {
    const auto bin = crisp.parent_path();
    auto ebmc = bin / "ebmc-slang";
    if (!fs::is_regular_file(ebmc)) ebmc = bin / "ebmc";
    if (!fs::is_regular_file(ebmc)) ebmc = find_on_path("ebmc-slang");
    if (ebmc.empty()) ebmc = find_on_path("ebmc");
    if (ebmc.empty()) throw std::runtime_error("Haggis requires ebmc-slang or ebmc");
    const auto verilator = find_on_path("verilator");
    json_objectt tools{{"crisp", json_stringt{crisp.string()}}, {"ebmc", json_stringt{ebmc.string()}},
                       {"verilator", verilator.empty() ? jsont{} : json_stringt{verilator}}};

    json_arrayt files, includes, defines;
    for (const auto& file : task.files) files.push_back(json_stringt{fs::absolute(file.value).string()});
    for (const auto& dir : task.includes) includes.push_back(json_stringt{fs::absolute(dir.value).string()});
    for (const auto& d : task.defines)
        defines.push_back(json_stringt{d.value.name + (d.value.value ? "=" + *d.value.value : "")});
    jsont reset;
    if (task.reset)
        reset = json_objectt{{"signal", json_stringt{task.reset->value.signal}},
                             {"active_low", jsont::json_boolean(task.reset->value.polarity == front::Polarity::low)}};
    json_objectt design{{"top", json_stringt{task.top->value}}, {"files", files}, {"includes", includes},
                        {"defines", defines},
                        {"clock", task.clock && !task.clock->value.empty() ? json_stringt{task.clock->value} : jsont{}},
                        {"reset", reset}, {"relaxed", jsont::json_boolean(task.rtl_mode.value == front::RtlMode::relaxed)}};
    const auto jobs = checker_jobs(task);
    json_objectt problem{{"design", design}, {"properties", std::move(properties)}};
    json_objectt search{{"timeout_seconds", json_numbert{std::to_string(budget)}},
                        {"jobs", json_numbert{std::to_string(jobs)}}, {"max_depth", json_numbert{"4"}},
                        {"max_rounds", json_numbert{"16"}}, {"tools", tools},
                        {"checker_socket", json_stringt{checker_socket(scratch).string()}},
                        {"workdir", json_stringt{(scratch / "haggis-work").string()}}};
    return json_objectt{{"version", json_numbert{"3"}}, {"problem", problem}, {"search", search}};
}

// Replay files must survive moving the output directory. Reject symlinks at every level.
bool replay_file(const fs::path& out, const fs::path& path) {
    if (path.is_absolute() || path.string().find('\0') != std::string::npos) return false;
    // Only Crisp may write replays and composition outputs.
    if (path.extension() == ".salt" || path.lexically_normal().string().rfind("compose-", 0) == 0) return false;
    auto file = out;
    for (const auto& part : path) {
        file /= part;
        if (part == ".." || fs::is_symlink(file)) return false;
    }
    return fs::is_regular_file(file);
}

// Emit one SALT token per protocol value. The normal frontend checks exact
// properties, names, use order, protected cuts and depth, just as on replay.
front::Task plan_task(const front::Task& task, const jsont& entry,
                      const fs::path& dest, const fs::path& salt) {
    const auto& plan = entry["outcome"];
    if (!plan["goal"].is_string() || plan["goal"].value != entry["property"].value)
        throw std::runtime_error("plan.goal does not match property");
    if (!plan["obligations"].is_array() || to_json_array(plan["obligations"]).empty())
        throw std::runtime_error("expected nonempty obligations");
    const auto token = [](const jsont& field) -> const std::string& {
        if (!field.is_string() || field.value.empty() ||
            field.value.find_first_of(" \t\r\n\f\v") != std::string::npos || field.value.find('\0') != std::string::npos)
            throw std::runtime_error("expected a single nonempty SALT token");
        return field.value;
    };
    const auto path_token = [](const jsont& field) -> const std::string& {
        if (!field.is_string() || !front::single_token(field.value))
            throw std::runtime_error("expected a single nonempty SALT token");
        return field.value;
    };
    const auto& contract = plan["contract_sv"];
    if (!contract.is_null() && (!contract.is_string() || contract.value.empty() ||
        !replay_file(dest, contract.value)))
        throw std::runtime_error("invalid Haggis contract_sv");

    std::ostringstream proof;
    proof << "[files]\n";
    for (const auto& file : task.files) proof << file.value.string() << '\n';
    if (!contract.is_null()) {
        const auto file = dest / token(contract);
        proof << "./" << file.lexically_relative(salt.parent_path()).string() << '\n';
    }
    proof << "\n[design]\ntop " << task.top->value << '\n';
    if (task.clock) proof << "clock " << task.clock->value << '\n';
    if (task.reset)
        proof << "reset " << task.reset->value.signal
              << (task.reset->value.polarity == front::Polarity::low ? " low\n" : " high\n");
    for (const auto& dir : task.includes) proof << "include " << dir.value.string() << '\n';
    for (const auto& d : task.defines)
        proof << "define " << d.value.name << (d.value.value ? " " + *d.value.value : "") << '\n';
    proof << "\n[resource]\nthread " << task.thread.value << "\ntimeout " << task.timeout_seconds.value << '\n';
    if (task.ram_mib) proof << "ram " << task.ram_mib->value << "M\n";
    proof << "\n[options]\nmode compose\ngoal " << path_token(plan["goal"])
          << "\nfrontend " << front::spelling(task.frontend.value) << "\nrtl-mode " << front::spelling(task.rtl_mode.value)
          << "\nundriven " << front::spelling(task.undriven.value) << "\nmulti-clock " << front::spelling(task.multi_clock.value)
          << "\ncertify " << (task.certify.value ? "on" : "off") << '\n';
    for (const auto& step : to_json_array(plan["obligations"])) {
        const auto& mode = token(step["mode"]);
        if ((mode != "kind" && mode != "pdr") || !step["cuts"].is_array() || !step["uses"].is_array())
            throw std::runtime_error("invalid obligation mode, cuts or uses");
        proof << "\n[obligation " << token(step["name"]) << "]\nmode " << mode << '\n';
        const auto& depth = step["depth"];
        if (mode == "kind") {
            if (!depth.is_number()) throw std::runtime_error("expected integer obligation depth");
            proof << "depth " << depth.value << '\n';
        } else if (!depth.is_null()) {
            throw std::runtime_error("unexpected pdr depth");
        }
        proof << "property " << path_token(step["goal"]) << '\n';
        for (const auto& cut : to_json_array(step["cuts"])) proof << "cut " << path_token(cut) << '\n';
        for (const auto& use : to_json_array(step["uses"])) proof << "use " << token(use) << '\n';
    }
    fs::create_directories(salt.parent_path());
    std::ofstream file(salt);
    file.exceptions(std::ios::badbit | std::ios::failbit);
    file << proof.str();
    file.close();
    auto parsed = front::prepare_tasks(salt);
    if (auto* error = std::get_if<front::FrontError>(&parsed)) throw std::runtime_error(error->message);
    return std::move(std::get<std::vector<front::Task>>(parsed).front());
}

Property compose_plan(front::Task task, const fs::path& scratch, Deadline deadline, TaskProgress& progress,
                      const fs::path& output, LocalResult& local, const OriginalAssumptions& original,
                      ResidentChild* resident);

void run_haggis(const front::Task& task, const fs::path& scratch, Deadline deadline,
                LocalResult& local, TaskProgress& progress) {
    if (local.timed_out || local.lines.size() == local.decided.size()) return;
    const auto request = scratch / "haggis-request.json";
    const auto out = scratch / "haggis-out";
    const auto dest = task_output_dir(task) / "haggis";
    std::map<std::string, Property*> pending;
    json_arrayt properties;
    for (auto& p : local.lines) {
        if (local.decided.count(p.name)) continue;
        if (!local.targets.count(p.name)) {
            p = {p.name, "unknown", "Haggis requires a labeled concurrent assertion"};
            if (task.haggis.value == front::ToolUse::only) progress.record("final", p);
            continue;
        }
        pending.emplace(p.name, &p);
        p.status = "unknown";
        const auto& hint = local.hints[p.name];
        const auto& job = hint.landing;
        jsont location;
        if (!job.instance.empty()) {
            jsont cex;
            if (!job.wrapper.empty() && fs::is_regular_file(hint.local_cex_vcd))
                cex = json_objectt{{"vcd", json_stringt{fs::absolute(hint.local_cex_vcd).string()}},
                                   {"scope", json_stringt{job.wrapper}}};
            // A top-level wrapper names its landing relative to the design top.
            auto instance = job.instance;
            // The whitespace terminating an escaped identifier is not part of the protocol name.
            instance.erase(instance.find_last_not_of(" \t\r\n") + 1);
            const auto prefix = task.top->value + ".";
            if (p.name.find('.', prefix.size()) == std::string::npos && instance.rfind(prefix, 0) == 0)
                instance.erase(0, prefix.size());
            location = json_objectt{{"instance", json_stringt{instance}}, {"cex", cex}};
        }
        properties.push_back(json_objectt{{"name", json_stringt{p.name}}, {"hint", location}});
    }
    if (pending.empty()) return;
    const auto crisp = current_executable();
    const auto executable = haggis_executable(crisp.parent_path());
    if (!fs::is_regular_file(executable) || ::access(executable.c_str(), X_OK) != 0)
        throw std::runtime_error("Haggis executable not found at " + executable.string() + ". Set CRISP_HAGGIS");
    using namespace std::chrono;
    Simulation sim;
    if (!front::model_task(task) && on_path("verilator")) {
        const auto start = Clock::now();
        const auto until = std::min(start + seconds(45), start + (deadline - start) / 100 * 35);
        try {
            if (start < until) sim = run_sva_simulation(task, scratch / "sim", until, false);
        } catch (const std::exception& e) {
            std::cerr << "crisp: optional simulation failed: " << e.what() << '\n';
        }
    }
    Wait wait;
    {
        CheckerServer server(task, scratch, deadline);
        if (!server.wait_ready(deadline) || Clock::now() >= deadline) {
            local.timed_out = Clock::now() >= deadline;
            for (auto& item : pending) {
                item.second->detail = "haggis: search timeout";
                progress.record("haggis", *item.second);
                if (task.haggis.value == front::ToolUse::only) progress.record("final", *item.second);
            }
            return;
        }
        const auto now = Clock::now();
        const auto left = duration<double>(deadline - now).count();
        const auto reserve = left > 12 ? std::clamp(left * 0.3, 6., 45.) : 3.;
        const auto budget = std::max<std::int64_t>(1, static_cast<std::int64_t>(left - reserve));
        // Haggis starts its budget after exec and writes completed answers at expiry.
        // Allow it to publish them before the watchdog kills the process group.
        const auto until = std::min(deadline, now + seconds(budget) + milliseconds(500));
        const auto base = haggis_request(task, scratch, budget, crisp, std::move(properties));
        auto payload = base;
        const bool extended = sim.complete && !sim.traces.empty();
        if (extended) {
            json_arrayt paths;
            for (const auto& wave : sim.traces) paths.push_back(json_stringt{wave.string()});
            json_objectt traces{{"vcds", std::move(paths)}, {"prefix", json_stringt{"crisp_sim_tb.dut."}}};
            if (sim.inferred_reset)
                traces["reset"] = json_objectt{
                    {"signal", json_stringt{sim.inferred_reset->signal}},
                    {"active_low", jsont::json_boolean(sim.inferred_reset->polarity == front::Polarity::low)}};
            to_json_object(payload["search"])["positive_traces"] = std::move(traces);
        }
        const auto log = scratch / "haggis-stderr";
        auto launch = [&](const json_objectt& body, bool capture) {
            std::ofstream file(request);
            file.exceptions(std::ios::badbit | std::ios::failbit);
            file << body << '\n';
            file.close();
            return run_tool(task, {executable.string(), "synthesize", "--request", request.string(),
                                   "--out", out.string()}, until, [&] {
                // Only publish validated verdicts. The plugin also prints its scratch paths.
                if (!std::freopen("/dev/null", "w", stdout)) throw os_error("redirect Haggis output");
                if (capture && !std::freopen(log.c_str(), "w", stderr)) throw os_error("capture Haggis diagnostics");
            });
        };
        wait = launch(payload, extended);
        if (extended && fs::is_regular_file(log)) {
            std::ifstream errors(log);
            std::string first;
            std::getline(errors, first);
            // Haggis 0.2.0 denies unknown fields before starting the search.
            if (WIFEXITED(wait.status) && WEXITSTATUS(wait.status) == 1 &&
                first.rfind("haggis: request: unknown field `positive_traces`", 0) == 0 && Clock::now() < until) {
                std::cerr << "crisp: Haggis rejected positive_traces, retrying the original v3 request\n";
                wait = launch(base, false);
            } else if (fs::file_size(log)) std::cerr << std::ifstream(log).rdbuf();
        }
    }
    if (wait.timed_out) {
        local.timed_out = Clock::now() >= deadline;
        for (auto& item : pending) {
            item.second->detail = "haggis: search timeout";
            progress.record("haggis", *item.second);
            if (task.haggis.value == front::ToolUse::only) progress.record("final", *item.second);
        }
        return;
    }
    const int code = WIFEXITED(wait.status) ? WEXITSTATUS(wait.status) : -1;
    if (code != 0 && code != 2)
        throw std::runtime_error("Haggis failed (exit " + std::to_string(code) + ")");
    jsont result;
    null_message_handlert messages;
    if (fs::is_symlink(out) || !replay_file(out, "result.json") ||
        parse_json((out / "result.json").string(), messages, result) ||
        !result["version"].is_number() || result["version"].value != "3" ||
        !result["outcomes"].is_array() || to_json_array(result["outcomes"]).empty())
        throw std::runtime_error("missing or invalid Haggis v3 result.json");

    bool unknown = false;
    std::vector<std::pair<Property*, const jsont*>> returned;
    for (const auto& entry : to_json_array(result["outcomes"])) {
        const auto& name = entry["property"];
        const auto found = pending.find(name.value);
        if (!name.is_string() || found == pending.end())
            throw std::runtime_error("invalid or unexpected Haggis property: " + name.value);
        const auto& outcome = entry["outcome"];
        const auto& kind = outcome["kind"];
        if (!kind.is_string() || (kind.value != "plan" && kind.value != "unknown"))
            throw std::runtime_error("invalid Haggis outcome for " + name.value);
        if (kind.value == "unknown") {
            unknown = true;
            if (!outcome["reason"].is_string() || outcome["reason"].value.empty())
                throw std::runtime_error("missing Haggis reason for " + name.value);
        }
        returned.emplace_back(found->second, &entry);
        pending.erase(found);
    }
    if (!pending.empty()) throw std::runtime_error("missing Haggis outcome for " + pending.begin()->first);
    if (unknown != (code == 2)) throw std::runtime_error("Haggis exit code disagrees with outcomes");

    // Preserve plugin artifacts without following links or importing replays and certificates.
    for (const auto& file : fs::recursive_directory_iterator(out)) {
        const auto path = file.path().lexically_relative(out);
        if (!replay_file(out, path)) continue;
        fs::create_directories((dest / path).parent_path());
        fs::copy_file(file, dest / path);
    }
    // A checked property can send the whole design to native EBMC even
    // though discovery listed it with Slang. Compare locations and expressions
    // from the same frontend, always using the original files without a contract.
    const OriginalAssumptions original = [&](front::Frontend frontend, Deadline until) -> const DesignAssumptions& {
        if (auto it = local.assumptions.find(frontend); it != local.assumptions.end()) return it->second;
        auto design = task;
        design.frontend.value = frontend;
        design.properties.clear();
        Scratch baseline(scratch, "assumptions.XXXXXX");
        std::string events;
        const auto wait = run_worker(design, baseline.path, until, events, EngineRun::discover);
        auto report = read_events(events);
        if (wait.timed_out) throw std::runtime_error("task timeout");
        if (wait.status != 0 || !report.announced || report.assumption_frontend != frontend)
            throw std::runtime_error("could not verify the original design assumptions");
        return local.assumptions.emplace(frontend, std::move(report.assumptions)).first->second;
    };
    ResidentChild resident(scratch);
    const auto batch = std::max<std::uint64_t>(2, checker_jobs(task));
    auto plans = std::count_if(returned.begin(), returned.end(), [](const auto& item) {
        return (*item.second)["outcome"]["kind"].value == "plan";
    });
    for (std::size_t i = 0; i < returned.size(); ++i) {
        auto& p = *returned[i].first;
        const auto& entry = *returned[i].second;
        const auto& outcome = entry["outcome"];
        if (outcome["kind"].value == "unknown") {
            p.detail = "haggis: " + outcome["reason"].value;
        } else {
            const auto index = std::to_string(i);
            const auto salt = dest / "plans" / index / "proof.salt";
            auto candidate = plan_task(task, entry, dest, salt);
            try {
                // A slow replay must leave time for later plans. Share the
                // remaining budget across up to one batch of search jobs.
                const auto now = Clock::now();
                const auto share = std::min<std::uint64_t>(plans--, batch);
                const auto end = now + (deadline - now) / static_cast<Clock::rep>(share);
                p = compose_plan(std::move(candidate), scratch, end, progress, dest / ("compose-" + index),
                                 local, original, outcome["contract_sv"].is_null() ? &resident : nullptr);
            } catch (const std::exception& error) {
                p.detail = error.what();
            }
            p.detail = p.status == "unknown" ? "haggis: plan did not compose (" + p.detail + ")" : "haggis: " + p.detail;
        }
    }
    for (const auto& p : local.lines) {
        if (local.decided.count(p.name) || !local.targets.count(p.name)) continue;
        progress.record("haggis", p);
        if (p.status != "unknown") local.decided.insert(p.name);
        if (!local.vacuity.count(p.name) && (p.status != "unknown" || task.haggis.value == front::ToolUse::only))
            progress.record("final", p);
    }
}

void finish_local_vacuity(LocalResult& result, Deadline deadline, TaskProgress& progress) {
    for (auto& line : result.lines) {
        const auto found = result.vacuity.find(line.name);
        if (found == result.vacuity.end()) continue;
        // Share the remaining time across both veval queries and composed plans.
        const auto now = Clock::now();
        if (now < deadline) {
            try {
                found->second(line, now + (deadline - now) / result.vacuity.size());
            } catch (const std::exception& error) {
                std::cerr << "crisp: warning: vacuity query failed for " << line.name << ": " << error.what() << '\n';
            }
        }
        result.vacuity.erase(found);
        progress.record("final", line);
    }
}

void print_line(const Property& p, Summary& summary, Clock::time_point start, std::string_view shown = {}) {
    if (p.status == "proved") ++summary.proved;
    else if (p.status == "passed") ++summary.passed;
    else if (p.status == "refuted") ++summary.refuted;
    else ++summary.unknown;
    const auto vacuity = p.vacuity_value();
    if (vacuity == "triggered") ++summary.triggered;
    else if (vacuity == "never triggered") ++summary.never_triggered;
    else if (vacuity.rfind("not triggered within ", 0) == 0) ++summary.not_triggered;
    else if (vacuity != "not applicable") ++summary.unchecked;
    const std::chrono::duration<double> elapsed = Clock::now() - start;
    std::cout << "  " << p.name << "  " << (shown.empty() ? std::string_view(p.status) : shown) << "  " << std::fixed
              << std::setprecision(3) << elapsed.count()
              << " s";
    if (!p.detail.empty()) std::cout << "  " << p.detail;
    std::cout << "  " << vacuity << '\n';
}

void run_simulate(const front::Task& task, const fs::path& scratch, Deadline deadline,
                  TaskProgress& progress, Summary& summary, Clock::time_point start) {
    auto sim = run_sva_simulation(task, scratch, deadline, true);
    const bool full_depth = sim.cycles == 8 * task.depth->value;
    auto cycles = (full_depth ? "8x" + std::to_string(task.depth->value) : std::to_string(sim.cycles)) + " legal cycles";
    if (sim.properties.empty()) {
        summary.incomplete = true;
        std::cout << "  no assertions checked, " << cycles << '\n';
    }
    // Assertions first failing in the same run share its VCD until the last publication.
    std::map<fs::path, std::size_t> remaining;
    for (const auto& result : sim.properties)
        if (!result.cover && !result.witness.empty()) ++remaining[result.witness];
    for (const auto& result : sim.properties) {
        if (!result.skipped.empty()) {
            std::cerr << "crisp: skipped " << (result.cover ? "cover " : "assert ")
                      << result.name << ": " << result.skipped << '\n';
            if (result.cover) continue;
        }
        if (result.cover) {
            std::cout << "  " << result.name << (result.triggered ? "  covered" : "  not covered") << '\n';
            continue;
        }
        Property line{result.name, "unknown", result.skipped};
        if (!result.witness.empty()) {
            const auto wave = wave_path(task, line.name);
            const bool shared = --remaining.at(result.witness) != 0;
            line.detail = publish_file(result.witness, wave, deadline, shared) ? wave.string() : "witness unavailable";
            if (sim.skipped_assumes.empty()) line.status = "refuted";
            else line.detail += " (unconfirmed witness because assumptions were skipped)";
        } else if (result.skipped.empty()) {
            line.detail = sim.exhausted ? "exhausted assumptions after " + cycles : cycles;
            if (full_depth) {
                line.status = "passed";
                line.vacuity = result.triggered ? "triggered" : "not triggered within " + cycles;
            }
        }
        progress.record("final", line);
        print_line(line, summary, start);
    }
}

// ---- composed proofs (spec 47) ----

// Engine runs in parallel, at most `limit' at a time, started in the order they were added. One thread starts them
// all: Linux ends a worker when the thread that forked it ends.
class WorkerPool {
public:
    struct Job {
        front::Task task;
        fs::path directory;
        Deadline deadline;
        EngineRun operation;
        ObligationInputs inputs;
        std::function<void(const Wait&, const TaskEvents&, double seconds)> done; // may add jobs
    };

    explicit WorkerPool(std::uint64_t limit) : limit_(std::max<std::uint64_t>(1, limit)) {}

    void add(Job job) { waiting_.push_back(std::move(job)); }

    // A single independent plan can reuse the source design across goals.
    // On fallback leave the entire job queued for the usual isolated worker.
    void try_resident(ResidentChild& resident) {
        if (waiting_.size() != 1 || !running_.empty()) return;
        auto& job = waiting_.front();
        if (job.operation != EngineRun::solve_primary || !job.inputs.assume.empty() || job.inputs.past ||
            !job.inputs.inject.empty() || !resident_allowed(job.task) || !lazy_elaboration(job.task) ||
            std::getenv("CRISP_DUMP_DIR")) return;
        const auto began = Clock::now();
        if (began >= job.deadline) return;
        fs::create_directories(job.directory);
        std::string events;
        const auto result = resident.run(job.task, job.directory, job.deadline, events, job.operation, job.inputs.cuts);
        if (result == ResidentChild::Outcome::fallback) return;
        const bool expired = result == ResidentChild::Outcome::timed_out;
        auto done = std::move(job.done);
        waiting_.pop_front();
        const std::chrono::duration<double> elapsed = Clock::now() - began;
        done({0, expired}, expired ? TaskEvents{} : read_events(events), elapsed.count());
    }

    // `poll' is called again and again; false ends all runs.
    void run(const std::function<bool()>& poll = [] { return true; }) {
        while (busy()) {
            if (!poll()) return stop();
            if (!step()) std::this_thread::sleep_for(std::chrono::milliseconds(2));
        }
    }

    bool busy() const { return !waiting_.empty() || !running_.empty(); }
    void stop() {
        waiting_.clear();
        running_.clear();
    }

    // Start the runs that have room and finish those that ended. False if none did.
    bool step() {
        while (!waiting_.empty() && running_.size() < limit_) start();
        bool ended_any = false;
        for (auto next = running_.begin(); next != running_.end();) {
            const auto current = next++;
            const auto wait = current->worker ? current->worker->poll(current->events)
                                              : std::optional<Wait>{Wait{0, true}};
            if (!wait) continue;
            ended_any = true;
            std::list<Running> ended;
            ended.splice(ended.begin(), running_, current);
            const std::chrono::duration<double> elapsed = Clock::now() - current->began;
            current->worker.reset();
            current->job.done(*wait, read_events(current->events), elapsed.count());
        }
        return ended_any;
    }

private:
    struct Running {
        Job job;
        Clock::time_point began;
        std::string events;
        std::unique_ptr<Worker> worker; // null: the deadline had passed before the start
    };

    void start() {
        auto& next = running_.emplace_back(Running{std::move(waiting_.front()), Clock::now(), {}, nullptr});
        waiting_.pop_front();
        if (next.began >= next.job.deadline) return;
        fs::create_directories(next.job.directory);
        next.worker = std::make_unique<Worker>(next.job.task, next.job.directory, next.job.deadline,
                                               next.job.operation, std::set<std::string>{}, next.job.inputs);
    }

    std::size_t limit_;
    std::deque<Job> waiting_;
    std::list<Running> running_;
};

// certify on: a property that needs a certificate.
struct Claim {
    // proved, refuted, or unknown: search for either. blame: say why the composed proof fails.
    std::string property, status;
    std::vector<ProofStep> steps;  // of a proof
    std::size_t goal = 0;          // the step that proves the property
    std::string witness{};         // of a counterexample: EBMC's trace or AIGER witness, if any
};

// The certificate that EBMC wrote for a proof with new IC3, see solve() in engine.cpp; empty if there is none.
std::string invariant_in(const fs::path& dir) {
    std::error_code none;
    for (const auto& entry : fs::directory_iterator(dir, none))
        if (fs::exists(entry.path() / "manifest.json")) return fs::absolute(entry.path()).string();
    return {};
}

// Writes certificates to crisp-out/<task>/cert/<property> and runs vmc-check on them there. Only its answer counts:
// it decides a property that is unknown, a rejected certificate is an error, and a proved or refuted property without
// a certificate leaves the task incomplete.
class Certifier {
public:
    Certifier(const front::Task& task, const fs::path& scratch, std::string timeout, fs::path output)
        : task_(task), scratch_(scratch), output_(std::move(output)), timeout_(std::move(timeout)),
          threads_(task.thread.value), pool_(threads_) {}

    // Search for one certificate of each claim. The ones that have to wait for others share the time that is left.
    void run(const std::vector<Claim>& claims, Deadline deadline, const std::function<bool()>& poll = [] { return true; }) {
        if (claims.empty()) return;
        auto local = task_;
        local.thread.value = std::max<std::uint64_t>(1, threads_ / claims.size());
        // ram limits the address space, and Lean's runtime reserves about 4 GiB of it for vmc-check without using it.
        if (local.ram_mib) local.ram_mib->value += 8 * 1024;
        // The engine that found the verdict does not matter here.
        if (task_.mode.value == front::Mode::compose) local.mode.value = front::Mode::pdr;
        const auto now = Clock::now();
        const auto rounds = (claims.size() + threads_ - 1) / threads_;
        for (std::size_t i = 0; i < claims.size(); ++i) {
            const auto& claim = claims[i];
            auto& lines = lines_[claim.property];
            lines = {{claim.property, "none", {}, "not applicable"}};
            local.properties = {{claim.property, task_.certify.source}};
            const auto until = now + (deadline - now) / rounds * (i / threads_ + 1);
            ObligationInputs inputs;
            auto& plan = inputs.certification = certification_tools();
            plan.steps = claim.steps;
            plan.goal = claim.goal;
            plan.deadline = until;
            plan.witness = claim.witness;
            plan.blame = claim.status == "blame";
            const auto dir = scratch_ / ("certify" + std::to_string(runs_++));
            pool_.add({local, dir, until, EngineRun::certify, inputs,
                       [this, local, dir, until, claim, &lines](const Wait& wait, const TaskEvents&, double) {
                check(local, dir, until, claim, wait, lines);
            }});
        }
        pool_.run(poll);
    }

    // The verdict on PROPERTY that vmc-check verified, or empty.
    std::string verdict(const std::string& property) const {
        const auto found = lines_.find(property);
        if (found == lines_.end() || found->second.empty()) return {}; // no blame
        const auto& status = found->second.front().status;
        return status == "VERIFIED SAFE" ? "proved" : status == "VERIFIED UNSAFE" || status == "VERIFIED CEX" ? "refuted" : "";
    }

    // The engine's STATUS is not what the certificate shows, so one of the two is wrong.
    void contradict(const std::string& property, const std::string& status) {
        contradict(lines_.at(property).front(), status);
    }

    void report(const std::string& property, TaskProgress& progress, Summary& summary) const {
        for (const auto& line : lines_.at(property)) {
            std::cout << "  certificate  " << line.name << "  " << line.status << "  " << line.detail << '\n';
            progress.record("certificate", line);
            if (line.status == "none") summary.incomplete = true;
            if (line.status == "REJECTED") summary.error = true;
        }
    }

private:
    const front::Task& task_;
    fs::path scratch_, output_;
    std::string timeout_;
    std::uint64_t threads_;
    WorkerPool pool_;
    std::map<std::string, std::vector<Property>> lines_; // by property
    std::size_t runs_ = 0;

    static void contradict(Property& line, const std::string& status) {
        line.detail += ": " + line.status + " contradicts the verdict " + status;
        line.status = "REJECTED";
    }

    void check(const front::Task& local, const fs::path& dir, Deadline deadline, const Claim& claim, const Wait& wait,
               std::vector<Property>& lines) const {
        auto& line = lines.front();
        const auto lines_of = [](const fs::path& file) {
            std::ifstream in(file);
            std::vector<std::string> found;
            for (std::string next; std::getline(in, next);) if (!next.empty()) found.push_back(next);
            if (found.empty()) found.emplace_back();
            return found;
        };
        const auto failed = [](const Wait& wait) { return !WIFEXITED(wait.status) || WEXITSTATUS(wait.status) != 0; };
        if (wait.timed_out || failed(wait)) {
            line.detail = wait.timed_out ? timeout_ : lines_of(dir / "diagnostics.log").back();
            return;
        }
        const auto cert = output_ / "cert" / file_name(claim.property);
        fs::create_directories(cert.parent_path());
        fs::remove_all(cert);
        fs::rename(dir / "cert", cert);
        // Run vmc-check and return its answer, or an empty one if it did not end well.
        const auto log = fs::absolute(cert / "vmc-check.log");
        const auto ask = [&](std::vector<std::string> args) {
            args.insert(args.begin(), certification_tools().vmc_check);
            const auto checked = run_tool(local, args, deadline, [&] {
                // One obligation per thread, each with formulas about the whole circuit.
                ::setenv("LEAN_NUM_THREADS", std::to_string(local.thread.value).c_str(), 0);
                if (!std::freopen(log.c_str(), "w", stdout) || ::dup2(STDOUT_FILENO, STDERR_FILENO) < 0)
                    throw os_error("redirect vmc-check");
            });
            return std::pair{checked, lines_of(log)};
        };
        const auto manifest = (cert / "manifest.json").string();
        if (claim.status == "blame") {
            lines.clear();
            const auto blame = [&](const std::string& id, const fs::path& witness) {
                std::vector<std::string> args{"compose-cex", manifest, witness.string()};
                if (!id.empty()) args.insert(args.begin() + 2, id);
                const auto [checked, answers] = ask(args);
                const auto detail = id.empty() ? cert.string() : witness.string();
                for (const auto& answer : answers) {
                    const bool expected = id.empty() ? answer == "VERIFIED CEX" || answer.rfind("VERIFIED BLAME ", 0) == 0
                                                     : answer == "VERIFIED BLAME " + id;
                    if (!failed(checked) && expected) lines.push_back({claim.property, answer, detail, "not applicable"});
                    // The run of the design may show no single culprit.
                    else if (!failed(checked) && answer.rfind("no blame", 0) == 0) continue;
                    else if (answer.rfind("REJECTED", 0) == 0)
                        lines.push_back({claim.property, "REJECTED", detail + answer.substr(8), "not applicable"});
                    else lines.push_back({claim.property, "none", checked.timed_out ? timeout_ : "vmc-check failed: " + answer,
                                          "not applicable"});
                }
            };
            if (fs::exists(cert / "witness")) blame({}, cert / "witness");
            for (const auto& step : claim.steps)
                if (const auto witness = cert / step.id / "witness"; fs::exists(witness)) blame(step.id, witness);
                else if (!step.violation.empty())
                    lines.push_back({claim.property, "none", "obligation " + step.id + " is refuted, but no run of the design was "
                                     "found that shows it: its cut nets may take values that the design does not allow", "not applicable"});
            if (lines.empty()) fs::remove_all(cert); // the search found no run of the design
            return;
        }
        const bool proof = fs::exists(manifest);
        const auto [checked, answers] = proof ? ask({"compose", manifest})
                                              : ask({"cex", (cert / "top.aag").string(), (cert / "witness").string()});
        const auto& answer = answers.back();
        line.detail = cert.string();
        if (!failed(checked) && answer == (proof ? "VERIFIED SAFE" : "VERIFIED UNSAFE")) {
            line.status = answer;
            if (claim.status == (proof ? "refuted" : "proved")) contradict(line, claim.status);
        } else if (answer.rfind("REJECTED", 0) == 0) {
            line.status = "REJECTED";
            line.detail += answer.substr(8);
        } else line.detail = checked.timed_out ? timeout_ : "vmc-check failed: " + answer;
    }
};

// One engine run of an obligation: the obligation itself, one of its for
// instances, or a control.
struct ObligationRun {
    std::string instance, property, status = "unknown", detail, ebmc, location;
    std::vector<std::string> cuts;       // the patterns passed to EBMC
    std::vector<std::string> resolved;   // EBMC E47 records, in its order
    DesignAssumptions assumptions;
    std::optional<front::Frontend> assumption_frontend;
    std::string invariant, violation;    // certify on: see ProofStep
    double seconds = 0;
};

struct ObligationOutcome {
    const front::Obligation* obligation = nullptr;
    std::vector<ObligationRun> runs;
    std::vector<std::string> instances;  // of its for PATTERN, or one empty name
    std::vector<std::string> properties; // the properties it proves, assumed wherever it is used
    std::vector<std::string> lemmas;     // the properties it assumed
    std::vector<std::string> past;       // the properties it assumed in earlier cycles only
    std::string status = "unknown", detail;
    bool error = false;
    bool listed = false, begun = false, done = false; // listed: its instances are known
    bool proved() const { return status == "proved"; }
};

std::string mode_text(const front::Obligation& o) {
    std::string text(front::spelling(o.mode->value));
    if (o.depth) text += " depth " + std::to_string(o.depth->value);
    return text;
}

front::Task obligation_task(const front::Task& task, const front::Obligation& o, const std::string& property) {
    auto local = task;
    local.mode = *o.mode;
    local.depth = o.depth;
    local.properties = {{property, o.property->source}};
    return local;
}

std::string seconds_text(double seconds) {
    std::ostringstream text;
    text << std::fixed << std::setprecision(3) << seconds;
    return text.str();
}

class Composer {
public:
    Composer(const front::Task& task, const fs::path& scratch, Clock::time_point deadline, std::string timeout,
             TaskProgress& progress, fs::path output, InputDigests& inputs)
        : task_(task), inputs_(inputs), scratch_(scratch), output_(std::move(output)), deadline_(deadline),
          timeout_(std::move(timeout)), progress_(progress), pool_(task.thread.value) {}

    void run(Summary& summary, Clock::time_point start) {
        const auto [goal, proof] = compose();
        for (const auto& outcome : outcomes_) summary.error |= outcome.error;
        progress_.record("final", goal);
        print_line(goal, summary, start, proof ? "proved (composed)" : "");
        if (const auto names = proof ? assumption_names(*proof) : std::set<std::string>{}; !names.empty()) {
            std::cout << "  NOTE: relies on " << names.size() << " design-internal assumption(s): ";
            for (auto name = names.begin(); name != names.end(); ++name)
                std::cout << (name == names.begin() ? "" : ", ") << *name;
            std::cout << '\n';
        }
        if (certifier_) certifier_->report(goal.name, progress_, summary);
    }

    // The caller owns the final row and counts the goal once, after any fallback.
    std::pair<Property, std::optional<std::size_t>> run_embedded(const OriginalAssumptions& original,
                                                                ResidentChild* resident) {
        auto result = compose(original, resident);
        if (certifier_) {
            Summary candidate;
            certifier_->report(result.first.name, progress_, candidate);
            certifier_.reset();
        }
        return result;
    }

    void finish_embedded(Property& goal, std::size_t proof, Deadline deadline) {
        deadline_ = deadline; // Also bounds the uncut vacuity retry and control artifacts.
        controls(proof, goal, nullptr);
        write_report(output_ / "compose-report.md", goal, proof);
    }

private:
    std::pair<Property, std::optional<std::size_t>> compose(const OriginalAssumptions& original = {},
                                                           ResidentChild* resident = nullptr) {
        inputs_.check(task_);
        for (const auto& o : task_.obligations) {
            outcomes_.emplace_back();
            outcomes_.back().obligation = &o;
            circular_ |= !o.past.empty();
            if (!o.for_each) set_instances(outcomes_.back(), {std::string()});
        }
        if (circular_) // past can refer to an obligation that waits for this one
            for (auto& outcome : outcomes_)
                if (!outcome.listed) list_instances(outcome, [this] { begin_ready(); });
        begin_ready();
        if (resident && task_.obligations.size() == 1 && !task_.obligations.front().for_each)
            pool_.try_resident(*resident);
        pool_.run();
        if (original) {
            for (const auto& outcome : outcomes_) {
                if (outcome.error)
                    throw std::runtime_error("error in obligation " + outcome.obligation->name.value + ": " + outcome.detail);
                for (const auto& run : outcome.runs) {
                    if (!run.assumption_frontend) throw std::runtime_error(run.detail);
                    if (run.assumptions != original(*run.assumption_frontend, deadline_))
                        throw std::runtime_error("contract changed the design assumptions");
                }
            }
        }
        Property goal{task_.goal->value, "unknown", {}};
        const auto proof = verdict(goal.detail);
        const auto failure = !proof && task_.certify.value ? blame() : std::nullopt;
        if (task_.certify.value && (proof || failure))
            certifier_.emplace(task_, scratch_, timeout_, output_);
        if (proof) {
            goal.status = "proved";
            if (certifier_ && (original || task_.thread.value == 1)) certifier_->run({claim(*proof)}, deadline_);
            if (!original) controls(*proof, goal, task_.thread.value > 1 && certifier_ ? &*certifier_ : nullptr);
        } else if (failure) {
            certifier_->run({*failure}, deadline_);
            // A counterexample of the design is one of the goal. A refuted obligation says nothing about the goal.
            if (certifier_->verdict(goal.name) == "refuted") {
                goal.status = "refuted";
                goal.detail = "decided by its certificate; " + goal.detail;
            }
        }
        if (original && proof && certifier_ && certifier_->verdict(goal.name) != "proved") {
            goal.status = "unknown";
            goal.detail = "certificate did not verify";
        }
        const auto report = output_ / "compose-report.md";
        write_report(report, goal, proof);
        if (goal.status == "proved") goal.detail = "composed from obligation " + outcomes_[*proof].obligation->name.value;
        goal.detail += "; report " + report.string();
        return {goal, proof};
    }

    const front::Task& task_;
    InputDigests& inputs_;
    fs::path scratch_, output_;
    std::optional<Certifier> certifier_;
    Clock::time_point deadline_;
    std::string timeout_;
    TaskProgress& progress_;
    WorkerPool pool_;
    std::vector<ObligationOutcome> outcomes_; // one per obligation, in file order
    bool circular_ = false;                   // an obligation has past
    std::size_t printed_ = 0;                 // the outcomes already printed
    std::vector<std::pair<std::string, ObligationRun>> controls_; // (dropped lemma, rerun)
    std::string vacuity_ = "unchecked";
    std::size_t runs_ = 0;

    const ObligationOutcome& outcome_of(const std::string& name) const {
        return *std::find_if(outcomes_.begin(), outcomes_.end(),
                             [&](const ObligationOutcome& o) { return o.obligation->name.value == name; });
    }

    fs::path new_directory() { return scratch_ / ("obligation" + std::to_string(runs_++)); }

    // Start every obligation whose uses are all decided. Independent ones run in parallel (rule 4 assumes only
    // proved lemmas, so an obligation waits for the ones it uses). A past use needs only the names of the properties:
    // it holds once all obligations of the circle are proved.
    void begin_ready() {
        for (auto& outcome : outcomes_) {
            const auto& [uses, past] = std::tie(outcome.obligation->uses, outcome.obligation->past);
            if (outcome.begun || outcome.done || (circular_ && !outcome.listed) ||
                !std::all_of(uses.begin(), uses.end(), [&](const auto& use) { return outcome_of(use.value).done; }) ||
                !std::all_of(past.begin(), past.end(), [&](const auto& use) {
                    return outcome_of(use.value).listed || outcome_of(use.value).done;
                })) continue;
            outcome.begun = true;
            begin(outcome);
        }
    }

    // Print the decided obligations in file order, then start the ones that waited for this one.
    void finish(ObligationOutcome& outcome) {
        outcome.done = true;
        for (; printed_ < outcomes_.size() && outcomes_[printed_].done; ++printed_) {
            const auto& next = outcomes_[printed_];
            std::cout << "  obligation " << next.obligation->name.value << "  " << next.status << "  "
                      << mode_text(*next.obligation);
            if (!next.detail.empty()) std::cout << "  " << next.detail;
            std::cout << '\n';
            for (const auto& run : next.runs)
                for (const auto& cut : run.resolved) std::cout << "    cut  " << cut << '\n';
        }
        begin_ready();
    }

    // An obligation that ends without a run of its property.
    void stop(ObligationOutcome& outcome, std::string detail, bool error = false) {
        const auto& o = *outcome.obligation;
        outcome.error = error;
        outcome.status = error ? "error" : "unknown";
        outcome.detail = std::move(detail);
        progress_.record("obligation", {o.property->value, outcome.status, outcome.detail}, o.name.value);
        finish(outcome);
    }

    void begin(ObligationOutcome& outcome) {
        const auto& o = *outcome.obligation;
        for (const auto& use : o.uses) {
            const auto& used = outcome_of(use.value);
            if (!used.proved()) return stop(outcome, "skipped: uses " + use.value + ", which is not proved");
            // Two used obligations may prove the same property; it is assumed once.
            for (const auto& lemma : used.properties)
                if (std::find(outcome.lemmas.begin(), outcome.lemmas.end(), lemma) == outcome.lemmas.end())
                    outcome.lemmas.push_back(lemma);
        }
        for (const auto& use : o.past) {
            const auto& used = outcome_of(use.value);
            if (!used.listed) return stop(outcome, "skipped: past " + use.value + ", which matches no instance");
            outcome.past.insert(outcome.past.end(), used.properties.begin(), used.properties.end());
        }
        if (outcome.listed) run_instances(outcome);
        else list_instances(outcome, [this, &outcome] { run_instances(outcome); });
    }

    static void set_instances(ObligationOutcome& outcome, std::vector<std::string> instances) {
        for (const auto& instance : instances) outcome.properties.push_back(property_of(*outcome.obligation, instance));
        outcome.instances = std::move(instances);
        outcome.listed = true;
    }

    // Find the elaborated instances under the top that the for PATTERN selects.
    void list_instances(ObligationOutcome& outcome, std::function<void()> next) {
        const auto& o = *outcome.obligation;
        ObligationInputs inputs;
        inputs.for_each = o.for_each->value;
        const auto dir = new_directory();
        pool_.add({obligation_task(task_, o, o.property->value), dir, deadline_, EngineRun::instances, inputs,
                   [this, &outcome, &o, dir, next = std::move(next)](const Wait& wait, const TaskEvents& listed, double) {
            // A pattern that selects nothing, or an engine failure, is an error; a timeout is unknown.
            if (wait.timed_out) stop(outcome, timeout_ + " listing instances");
            else if (!WIFEXITED(wait.status) || WEXITSTATUS(wait.status) != 0)
                stop(outcome, ebmc_failed(dir / "diagnostics.log", o.property->value), true);
            else if (listed.instances.empty())
                stop(outcome, "for " + o.for_each->value + " matches no instance", true);
            else {
                set_instances(outcome, listed.instances);
                next();
            }
        }});
    }

    void run_instances(ObligationOutcome& outcome) {
        const auto& o = *outcome.obligation;
        const auto& instances = outcome.instances;
        outcome.runs.resize(instances.size());
        const auto left = std::make_shared<std::size_t>(instances.size());
        for (std::size_t i = 0; i < instances.size(); ++i)
            run_one(outcome, instances[i], outcome.lemmas, o.name.value, deadline_, [this, &outcome, i, left](ObligationRun run) {
                const auto& name = outcome.obligation->name.value;
                progress_.record("obligation", {run.property, run.status, run.detail},
                                 run.instance.empty() ? name : name + "/" + run.instance);
                outcome.runs[i] = std::move(run);
                if (--*left == 0) conclude(outcome);
            });
    }

    void conclude(ObligationOutcome& outcome) {
        for (const auto& run : outcome.runs) outcome.error |= run.status == "error";
        const auto& failed = first_failed(outcome.runs);
        outcome.status = failed.status;
        if (failed.status != "proved")
            outcome.detail = (failed.instance.empty() ? "" : failed.instance + ": ") + failed.detail;
        else if (outcome.obligation->for_each) outcome.detail = std::to_string(outcome.runs.size()) + " instances";
        finish(outcome);
    }

    // The first run without a proof, or the last one.
    static const ObligationRun& first_failed(const std::vector<ObligationRun>& runs) {
        const auto failed = std::find_if(runs.begin(), runs.end(),
                                         [](const ObligationRun& r) { return r.status != "proved"; });
        return failed == runs.end() ? runs.back() : *failed;
    }

    // Under for, property and cut names are relative to each instance (spec 47 rule 7).
    static std::string property_of(const front::Obligation& o, const std::string& instance) {
        return instance.empty() ? o.property->value : instance + "." + o.property->value;
    }

    static std::vector<std::string> cuts_of(const front::Obligation& o, const std::string& instance) {
        std::vector<std::string> cuts;
        const auto relative = instance.empty() ? std::string() : instance.substr(instance.find('.') + 1) + ".";
        for (const auto& cut : o.cuts) cuts.push_back(relative + cut.value);
        return cuts;
    }

    void run_one(const ObligationOutcome& outcome, const std::string& instance, const std::vector<std::string>& lemmas,
                 const std::string& label, Deadline deadline, std::function<void(ObligationRun)> done,
                 EngineRun operation = EngineRun::solve_primary) {
        const auto& o = *outcome.obligation;
        ObligationRun result;
        result.instance = instance;
        result.property = property_of(o, instance);
        result.cuts = cuts_of(o, instance);
        ObligationInputs inputs{lemmas, result.cuts};
        if (circular_) inputs.past = outcome.past;
        const auto dir = new_directory();
        pool_.add({obligation_task(task_, o, result.property), dir, deadline, operation, inputs,
                   [this, result, label, dir, done = std::move(done)](const Wait& wait, const TaskEvents& checked,
                                                                    double seconds) mutable {
            result.seconds = seconds;
            read_result(result, wait, checked, label, dir);
            done(std::move(result));
        }});
    }

    void read_result(ObligationRun& result, const Wait& wait, const TaskEvents& checked, const std::string& label,
                     const fs::path& dir) {
        result.ebmc = checked.ebmc;
        result.resolved = checked.cuts;
        result.assumptions = checked.assumptions;
        result.assumption_frontend = checked.assumption_frontend;
        if (const auto found = checked.locations.find(0); found != checked.locations.end()) result.location = found->second;
        const bool done = checked.properties.size() == 1 && checked.properties.front().status != "pending";
        if (!checked.cut_error.empty()) {
            // A pattern EBMC cannot apply is an input error (exit 2), with EBMC's message.
            result.status = "error";
            result.detail = "cut: " + checked.cut_error;
        } else if (!checked.unsupported.empty()) {
            result.detail = checked.unsupported;
        } else if (done && checked.properties.front().name != result.property) {
            // Rule 5: a verdict counts only for the exact property the obligation names.
            result.status = "error";
            result.detail = "EBMC checked " + checked.properties.front().name + ", not the exact property " +
                            result.property;
        } else if (done) {
            result.status = checked.properties.front().status;
            result.detail = checked.properties.front().detail;
            // A sliced check can return an unsupported property directly.
            // Relay the frontend diagnostic just as for a failed worker.
            if (result.status == "error") ebmc_failed(dir / "diagnostics.log", label);
        } else if (wait.timed_out) {
            result.detail = timeout_;
        } else {
            result.status = "error";
            result.detail = ebmc_failed(dir / "diagnostics.log", label);
        }
        if (result.status == "proved") result.invariant = invariant_in(dir / "0.ic3");
        if (result.status == "refuted") {
            if (const auto violation = dir / "0.violation"; fs::exists(violation))
                result.violation = fs::absolute(violation).string();
            // An obligation's counterexample is its own evidence; it never refutes the goal (rule 5).
            const auto name = result.instance.empty() ? label : label + "." + result.instance;
            const auto wave = output_ / "obligations" / file_name(name, ".vcd");
            if (result.detail.empty() && publish_file(dir / "0.vcd", wave, deadline_)) result.detail = wave.string();
        }
    }

    // The obligation and everything it uses, transitively, in file order.
    std::vector<std::size_t> ancestry(std::size_t index) const {
        std::set<std::size_t> found;
        for (std::vector<std::size_t> open{index}; !open.empty();) {
            const auto next = open.back();
            open.pop_back();
            if (!found.insert(next).second) continue;
            for (const auto* uses : {&outcomes_[next].obligation->uses, &outcomes_[next].obligation->past})
                for (const auto& use : *uses) open.push_back(&outcome_of(use.value) - outcomes_.data());
        }
        return {found.begin(), found.end()};
    }

    // The assumptions in the design that the proof relies on. Crisp does not prove them, unlike the used lemmas.
    std::set<std::string> assumption_names(std::size_t proof) const {
        std::set<std::string> names;
        for (const auto i : ancestry(proof))
            for (const auto& run : outcomes_[i].runs)
                for (const auto& assumption : run.assumptions) names.insert(std::get<0>(assumption));
        return names;
    }

    // certify on: the runs behind the verdict, in file order.
    Claim claim(std::size_t proof) const {
        const auto chain = ancestry(proof);
        const bool alone = std::none_of(chain.begin(), chain.end(), [&](std::size_t i) { // no step uses the goal's obligation
            const auto& o = *outcomes_[i].obligation;
            const auto names_proof = [&](const auto& use) { return &outcome_of(use.value) == &outcomes_[proof]; };
            return std::any_of(o.uses.begin(), o.uses.end(), names_proof) ||
                   std::any_of(o.past.begin(), o.past.end(), names_proof);
        });
        return claim("proved", chain, proof, alone);
    }

    // certify on: the obligations behind a proof that fails, if there is a trace against one of them, or one is open
    // and the IC3 backend can search for a run of the design that violates the goal. One whose
    // assumptions are not known, because EBMC did not list the instances of an obligation that it uses, is left out.
    std::optional<Claim> blame() const {
        std::vector<std::size_t> chain;
        bool failed = false;
        for (std::size_t i = 0; i < outcomes_.size(); ++i) {
            if (outcomes_[i].listed) chain.push_back(i);
            for (const auto& run : outcomes_[i].runs) failed |= !run.violation.empty() || run.status == "unknown";
        }
        if (!failed) return std::nullopt;
        for (std::size_t before = 0; before != chain.size();) {
            before = chain.size();
            const auto missing = [&](const auto& use) {
                return std::find(chain.begin(), chain.end(), &outcome_of(use.value) - outcomes_.data()) == chain.end();
            };
            chain.erase(std::remove_if(chain.begin(), chain.end(), [&](std::size_t i) {
                const auto& o = *outcomes_[i].obligation;
                return std::any_of(o.uses.begin(), o.uses.end(), missing) || std::any_of(o.past.begin(), o.past.end(), missing);
            }), chain.end());
        }
        return claim("blame", chain, std::nullopt, false);
    }

    // The obligations in `chain' as steps; of the one that proves the goal, only the goal if it is `alone'.
    Claim claim(const std::string& status, const std::vector<std::size_t>& chain, std::optional<std::size_t> proof,
                bool alone) const {
        Claim result{task_.goal->value, status, {}};
        auto& steps = result.steps;
        std::map<std::string, std::vector<std::size_t>> steps_of; // by obligation
        for (const auto i : chain) {
            const auto& [o, runs] = std::tie(*outcomes_[i].obligation, outcomes_[i].runs);
            for (std::size_t k = 0; k < outcomes_[i].instances.size(); ++k) {
                const auto& property = outcomes_[i].properties[k];
                const bool goal = i == proof && property == task_.goal->value;
                if (i == proof && alone && !goal) continue;
                if (goal) result.goal = steps.size();
                auto& own = steps_of[o.name.value];
                own.push_back(steps.size());
                steps.push_back({o.name.value + (o.for_each ? "." + std::to_string(own.size() - 1) : ""), property,
                                 cuts_of(o, outcomes_[i].instances[k]), {}, {}, o.depth ? o.depth->value : 1,
                                 runs.empty() ? "" : runs[k].invariant, runs.empty() ? "" : runs[k].violation});
            }
        }
        for (const auto i : chain) {
            const auto& o = *outcomes_[i].obligation;
            for (const auto step : steps_of[o.name.value]) {
                for (const auto& use : o.uses)
                    for (const auto used : steps_of[use.value]) steps[step].uses.push_back(used);
                for (const auto& use : o.past)
                    for (const auto used : steps_of[use.value]) steps[step].past.push_back(used);
            }
        }
        return result;
    }

    // Rules 2 and 5: proved only from a kind or pdr proof of exactly the goal
    // and of all its use ancestors. Never refuted.
    std::optional<std::size_t> verdict(std::string& why) const {
        const auto& goal = task_.goal->value;
        std::optional<std::size_t> first;
        for (std::size_t i = 0; i < outcomes_.size(); ++i) {
            const auto& o = *outcomes_[i].obligation;
            const auto& props = outcomes_[i].properties;
            const bool proves_goal = o.for_each ? std::find(props.begin(), props.end(), goal) != props.end()
                                                : o.property->value == goal;
            if (!proves_goal) continue;
            if (!first) first = i;
            const auto chain = ancestry(i);
            if (std::all_of(chain.begin(), chain.end(), [&](std::size_t j) {
                    const auto mode = outcomes_[j].obligation->mode->value;
                    return outcomes_[j].proved() && (mode == front::Mode::kind || mode == front::Mode::pdr);
                }))
                return i;
        }
        if (!first) {
            why = "no obligation proves the goal " + goal;
            return std::nullopt;
        }
        for (const auto j : ancestry(*first)) {
            const auto& failing = outcomes_[j];
            if (failing.proved()) continue;
            why = "obligation " + failing.obligation->name.value + " is " + failing.status;
            if (failing.status == "passed")
                why += " (mode bmc does not count; spec 47 rule 2)";
            if (!failing.detail.empty()) why += ": " + failing.detail;
            return std::nullopt;
        }
        return std::nullopt;
    }

    // Spec 47 section 4, item 9: reported, never gating. A certificate decides, so it does not wait for them: they run
    // beside its search, and end with it but have at least 2 s.
    void controls(std::size_t proof, Property& goal, Certifier* certifier) {
        const auto& outcome = outcomes_[proof];
        const auto& o = *outcome.obligation;
        const auto now = Clock::now();
        // (b) Spec 21 vacuity of the goal on the uncut chip. The lemmas are proved, so every run of the chip satisfies
        // them. Look for the trigger without them first, on the small cone of the goal alone. If that decides
        // nothing, search with them in the time left: they can also prove that there is no trigger.
        find_trigger(outcome, goal.name, EngineRun::trigger,
                     std::min(now + std::chrono::seconds(30), now + (deadline_ - now) / 4), {});
        // (a) Rerun the goal obligation once without each obligation it uses directly. A finished proof does not
        // wait long for this diagnostic.
        double slowest = 0;
        for (const auto& run : outcome.runs) slowest = std::max(slowest, run.seconds);
        const auto limit = 10 + static_cast<int>(4 * slowest);
        const auto deadline = std::min(deadline_, now + std::chrono::seconds(limit));
        std::vector<std::vector<ObligationRun>> reruns(o.uses.size());
        for (std::size_t i = 0; i < o.uses.size(); ++i) {
            std::vector<std::string> kept;
            for (const auto& other : o.uses) {
                if (other.value == o.uses[i].value) continue;
                for (const auto& lemma : outcome_of(other.value).properties)
                    if (std::find(kept.begin(), kept.end(), lemma) == kept.end()) kept.push_back(lemma);
            }
            reruns[i] = outcome.runs;
            // The other used obligations prove the same lemmas: this is the proof above, already done.
            if (kept.size() == outcome.lemmas.size()) continue;
            for (auto& rerun : reruns[i]) {
                rerun.status = "unknown";
                rerun.detail = timeout_;
                run_one(outcome, rerun.instance, kept, o.name.value + ".without-" + o.uses[i].value, deadline,
                        [&rerun](ObligationRun run) { rerun = std::move(run); }, EngineRun::control);
            }
        }
        const auto guarded = [&](const auto& work) {
            try {
                work();
            } catch (const std::exception& error) {
                std::cerr << "crisp: warning: controls failed for " << goal.name << ": " << error.what() << '\n';
                pool_.stop();
            }
        };
        std::optional<Deadline> end;
        if (certifier) {
            end = Clock::now() + std::chrono::seconds(2);
            certifier->run({claim(proof)}, deadline_, [&] {
                guarded([&] { pool_.step(); });
                return true;
            });
        }
        guarded([&] { pool_.run([&] { return !end || Clock::now() < *end; }); });
        for (std::size_t i = 0; i < o.uses.size(); ++i) {
            auto rerun = first_failed(reruns[i]);
            const bool undecided = rerun.detail == timeout_;
            const auto summary = rerun.status == "proved" ? std::string("lemma not needed")
                                 : undecided ? "undecided, stopped after " + seconds_text(rerun.seconds) + " s"
                                             : "lemma needed (" + rerun.status + ")";
            progress_.record("control", {goal.name, rerun.status, "without " + o.uses[i].value + ": " + summary},
                             o.name.value);
            rerun.detail = summary + (rerun.detail.empty() || undecided ? "" : "; " + rerun.detail);
            controls_.emplace_back(o.uses[i].value, std::move(rerun));
        }
        goal.vacuity = vacuity_;
        progress_.record("control", {goal.name, goal.status, "goal vacuity on the uncut chip", vacuity_}, o.name.value);
    }

    void find_trigger(const ObligationOutcome& outcome, const std::string& goal, EngineRun operation, Deadline deadline,
                      const std::vector<std::string>& lemmas) {
        const auto dir = new_directory();
        pool_.add({obligation_task(task_, *outcome.obligation, goal), dir, deadline, operation, {lemmas, {}, {}},
                   [this, &outcome, goal, operation](const Wait&, const TaskEvents& checked, double) {
            if (checked.properties.size() == 1) vacuity_ = checked.properties.front().vacuity;
            if (vacuity_ == "unchecked" && operation == EngineRun::trigger)
                find_trigger(outcome, goal, EngineRun::vacuity, deadline_, outcome.lemmas);
        }});
    }

    // `a`, `b`, or `none' for an empty list.
    template <typename List>
    static std::string code_list(const List& items, std::string none = {}) {
        std::string text;
        for (const auto& item : items) text += (text.empty() ? "`" : ", `") + item + "`";
        return text.empty() ? none : text;
    }

    static std::string cell(std::string text) {
        for (auto& c : text) if (c == '|' || c == '\n') c = c == '|' ? '/' : ' ';
        return text;
    }

    void write_report(const fs::path& path, const Property& goal, std::optional<std::size_t> proof) const {
        inputs_.check(task_);
        fs::create_directories(path.parent_path());
        std::ofstream out(path);
        out.exceptions(std::ios::badbit | std::ios::failbit);
        const auto task_name = task_.name ? task_.name->value : std::string("(default task)");
        std::string ebmc;
        for (const auto& outcome : outcomes_)
            for (const auto& run : outcome.runs)
                if (ebmc.empty() && !run.ebmc.empty()) ebmc = run.ebmc.substr(0, run.ebmc.find(':'));
        out << "# Composed proof: " << task_.salt_file.filename().string() << ", task " << task_name << "\n\n";
        out << "- Goal: `" << goal.name << "`\n";
        out << "- Verdict: **" << (goal.status == "proved" ? "proved (composed)" : goal.status) << "**";
        if (goal.status != "proved") out << ": " << goal.detail;
        else if (const auto names = assumption_names(*proof); !names.empty())
            out << "\n- **Relies on " << names.size() << " design-internal assumption(s)**, which are not proved: "
                << code_list(names);
        out << "\n- Crisp " << CRISP_VERSION << ", " << (ebmc.empty() ? "EBMC (no obligation ran)" : ebmc)
            << "; each obligation worker elaborates the same unchanged inputs\n";
        out << "- Task file: `" << task_.salt_file.string() << "`\n";
        out << "- Top `" << (task_.top ? task_.top->value : "(EBMC default)") << "`, clock `"
            << (task_.clock ? task_.clock->value : "(none)") << "`, reset `";
        if (task_.reset)
            out << task_.reset->value.signal << (task_.reset->value.polarity == front::Polarity::low ? " low" : " high");
        else out << "(none)";
        out << "`, level " << front::spelling(task_.level.value) << ", timeout " << task_.timeout_seconds.value
            << " s for the whole composition, ram "
            << (task_.ram_mib ? std::to_string(task_.ram_mib->value) + " MiB per obligation" : "unlimited") << "\n\n";

        out << "## Obligations\n\n";
        out << "| Obligation | Instance | Property | Mode | Verdict | Time (s) | Uses | Cuts |\n";
        out << "|---|---|---|---|---|---:|---|---|\n";
        for (const auto& outcome : outcomes_) {
            const auto& o = *outcome.obligation;
            std::string uses;
            for (const auto& use : o.uses) uses += (uses.empty() ? "" : ", ") + use.value;
            for (const auto& use : o.past) uses += (uses.empty() ? "" : ", ") + use.value + " (past)";
            std::vector<std::string> patterns;
            for (const auto& cut : o.cuts) patterns.push_back(cut.value);
            const auto cuts = code_list(patterns);
            if (outcome.runs.empty()) {
                out << "| " << o.name.value << " | | `" << cell(o.property->value) << "` | " << mode_text(o) << " | "
                    << outcome.status << ": " << cell(outcome.detail) << " | | " << cell(uses) << " | " << cell(cuts)
                    << " |\n";
            }
            for (const auto& run : outcome.runs)
                out << "| " << o.name.value << " | " << cell(run.instance) << " | `" << cell(run.property) << "` | "
                    << mode_text(o) << " | " << run.status << (run.detail.empty() ? "" : ": " + cell(run.detail))
                    << " | " << seconds_text(run.seconds) << " | " << cell(uses) << " | " << cell(cuts) << " |\n";
        }
        out << "\nPer run:\n\n";
        for (const auto& outcome : outcomes_)
            for (const auto& run : outcome.runs) {
                out << "- `" << outcome.obligation->name.value << (run.instance.empty() ? "" : "/" + run.instance)
                    << "`\n";
                if (!run.location.empty()) out << "  - property source: " << run.location << '\n';
                out << "  - used lemmas: " << code_list(outcome.lemmas, "(none)") << '\n';
                for (const auto& [name, location, expression] : run.assumptions)
                    out << "  - design-internal assumption: `" << name << "`, " << location << '\n';
                if (circular_) out << "  - used in earlier cycles: " << code_list(outcome.past, "(none)") << '\n';
                if (!run.cuts.empty())
                    out << "  - cut patterns: " << code_list(run.cuts) << "\n  - resolved cuts (canonical:width kind): "
                        << code_list(run.resolved, "(none; EBMC stopped before cutting)") << '\n';
                out << "  - EBMC options: `" << (run.ebmc.empty() ? "(not run)" : run.ebmc.substr(run.ebmc.find(':') + 2))
                    << "`\n";
            }

        out << "\n## Use graph\n\n";
        bool edges = false;
        for (const auto& outcome : outcomes_) {
            const auto& o = *outcome.obligation;
            for (const auto& use : o.uses) out << "- " << o.name.value << " uses " << use.value << '\n';
            for (const auto& use : o.past) out << "- " << o.name.value << " uses " << use.value << " in earlier cycles\n";
            edges |= !o.uses.empty() || !o.past.empty();
        }
        if (!edges) out << "- (no use edges)\n";
        out << "\nThe graph " << (circular_ ? "of the uses in the same cycle " : "")
            << "is acyclic and every " << (circular_ ? "such " : "")
            << "use names an earlier obligation (checked when the task was read).\n";

        out << "\n## Controls (reported, not gating)\n\n";
        if (!proof) {
            out << "Not run: the goal is not proved.\n";
        } else {
            if (outcomes_[*proof].obligation->uses.empty()) out << "- (a) drop-lemma: the goal obligation uses no lemma\n";
            else if (controls_.empty()) out << "- (a) drop-lemma: unchecked\n";
            for (const auto& [lemma, run] : controls_)
                out << "- (a) without `" << lemma << "`: " << run.status << " — " << run.detail << '\n';
            out << "- (b) goal vacuity on the uncut chip (Spec 21): " << vacuity_ << '\n';
        }

        out << "\n## Review sheet (Spec 47 section 4)\n\n| Item | In this run |\n|---|---|\n";
        std::set<std::string> all_cuts, all_resolved;
        for (const auto& outcome : outcomes_)
            for (const auto& run : outcome.runs) {
                all_cuts.insert(run.cuts.begin(), run.cuts.end());
                all_resolved.insert(run.resolved.begin(), run.resolved.end());
            }
        const auto cut_list = code_list(all_cuts), resolved_list = code_list(all_resolved);
        out << "| ① same-version rerun | Mechanical: one Crisp build ran every obligation with "
            << (ebmc.empty() ? "EBMC" : ebmc) << "; input hashes below. |\n";
        out << "| ② projection, ③ wiring, ⑦ rebinding/width, ⑧ parameters | By construction: each worker elaborates top `"
            << (task_.top ? task_.top->value : "(default)") << "` from the same unchanged files, includes and defines (hashes below). "
            << (all_cuts.empty() ? std::string("No obligation cuts a net.")
                : resolved_list.empty() ? "Cut patterns " + cut_list + " were not applied (see Obligations)."
                : "Only these cut nets differ (EBMC E47, canonical:width kind): " + resolved_list +
                      "; patterns " + cut_list + ".")
            << " |\n";
        out << "| ④ sampling, ⑥ reset | Mechanical: every property is read unchanged from the `[files]` sources below; "
               "the `.salt` reset applies to every obligation (rule 6). |\n";
        out << "| ⑤ lifting | ";
        if (proof) {
            const auto& o = *outcomes_[*proof].obligation;
            out << "Mechanical: obligation `" << o.name.value << "` proves exactly the goal `" << goal.name
                << "`; it and every obligation it uses, transitively, are proved by kind or pdr (rules 2, 3, 5). "
                   "**Reviewer:** confirm that this property is the intended goal. |\n";
        } else {
            out << "Not proved: " << cell(goal.detail) << " |\n";
        }
        out << "| ⑨ controls | Reported, not gating: see Controls. |\n";
        out << "\n### Inputs\n\n| File | SHA-256 |\n|---|---|\n";
        for (const auto& file : task_.files) {
            out << "| `" << file.value.string() << "` | " << inputs_.get(file.value) << " |\n";
        }
    }
};

Property compose_plan(front::Task task, const fs::path& scratch, Deadline deadline, TaskProgress& progress,
                      const fs::path& output, LocalResult& local, const OriginalAssumptions& original,
                      ResidentChild* resident) {
    if (Clock::now() >= deadline) throw std::runtime_error("task timeout");
    // Composer and its outcomes borrow the parsed task and its obligations.
    struct Plan {
        front::Task task;
        Scratch work;
        Composer composer;

        Plan(front::Task candidate, const fs::path& scratch, Deadline end, TaskProgress& progress, const fs::path& output,
             InputDigests& inputs)
            : task(std::move(candidate)), work(scratch, "compose.XXXXXX"),
              composer(task, work.path, end, "task timeout", progress, output, inputs) {}
    };
    auto plan = std::make_shared<Plan>(std::move(task), scratch, deadline, progress, output, local.inputs);
    if (!fs::create_directory(output)) throw std::runtime_error("compose output already exists");
    if (plan->task.frontend.value == front::Frontend::native && plan->task.rtl_mode.value == front::RtlMode::strict &&
        !check_rtl(plan->task, plan->work.path, deadline)) throw std::runtime_error("strict RTL check failed");
    auto [goal, proof] = plan->composer.run_embedded(original, resident);
    if (goal.status == "proved")
        local.vacuity[goal.name] = [plan, index = *proof](Property& line, Deadline end) {
            plan->composer.finish_embedded(line, index, end);
        };
    return goal;
}

fs::path ic3_directory(const fs::path& scratch, std::size_t property) {
    return scratch / (std::to_string(property) + ".ic3");
}

// certify on: what the certificate of an engine's result needs.
// `ic3' is the directory in which EBMC writes the invariant of this property.
Claim claim_of(const front::Task& task, const Property& p, const fs::path& witness, const fs::path& ic3) {
    Claim claim{p.name, p.status == "proved" || p.status == "refuted" ? p.status : "unknown", {}};
    if (p.status == "refuted") {
        if (fs::exists(witness)) claim.witness = fs::absolute(witness).string(); // the worker has its own directory
    } else claim.steps = {{"proof", p.name, {}, {}, {}, p.status != "unknown" && task.depth ? task.depth->value : 1,
                              invariant_in(ic3), {}}};
    return claim;
}

// certify on, unbounded modes: run the engine, and after a tenth of the time also search for certificates of the
// properties that are still open. With thread 1, the search takes the place of the engine. Returns the engine's end.
Wait search_certificates(const front::Task& task, const fs::path& scratch, Clock::time_point start, Deadline deadline,
                         EngineRun operation, Certifier& certifier, std::string& events,
                         const std::set<std::string>& skip) {
    Worker engine(task, scratch, deadline, operation, skip, {});
    std::optional<Wait> wait;
    const auto ends = [&] { return wait || (wait = engine.poll(events)); };
    const auto pause = [] { std::this_thread::sleep_for(std::chrono::milliseconds(2)); };
    const auto later = start + (deadline - start) / 10;
    while (!ends() && (Clock::now() < later || !read_events(events).announced)) pause();
    if (wait && (wait->timed_out || !WIFEXITED(wait->status) || WEXITSTATUS(wait->status) != 0)) return *wait;
    std::vector<Claim> claims;
    for (const auto& p : read_events(events).properties)
        if (p.status == "pending" || p.status == "unknown") claims.push_back(claim_of(task, p, {}, {}));
    if (!wait && task.thread.value == 1) wait = engine.stop(events);
    certifier.run(claims, deadline, [&] {
        if (!ends()) return true;
        // A search goes on after the engine unless EBMC's trace or invariant is the evidence.
        const auto properties = read_events(events).properties;
        for (std::size_t i = 0; i < properties.size(); ++i) {
            const auto& p = properties[i];
            if (p.status != "refuted" && certifier.verdict(p.name).empty() && invariant_in(ic3_directory(scratch, i)).empty())
                return true;
        }
        return wait->timed_out;
    });
    const auto open = [&](const Claim& claim) { return certifier.verdict(claim.property).empty(); };
    while (std::any_of(claims.begin(), claims.end(), open) && !ends()) pause();
    return wait ? *wait : engine.stop(events);
}
} // namespace

void run_shallow_bmc(Deadline deadline,
                        const std::function<void(const Witness&)>& search, const Witness& observed) {
    if (Clock::now() >= deadline) return;
    Scratch tmp(fs::current_path(), "tmp.XXXXXX");
    Pipe pipe;
    const auto pid = fork_group(); // nested: it ends when this worker dies
    if (pid == 0) {
        pipe.close_end(0);
        try {
            enter_solver_tmp(tmp.path);
            search([&](std::size_t index) {
                if (Clock::now() >= deadline) ::_exit(0);
                ssize_t count;
                do { count = ::write(pipe.fd[1], &index, sizeof(index)); } while (count < 0 && errno == EINTR);
                if (count != sizeof(index)) ::_exit(2);
            });
            ::_exit(0);
        } catch (const std::exception& e) {
            std::fprintf(stderr, "shallow BMC: %s\n", e.what());
        } catch (...) {
            std::fprintf(stderr, "shallow BMC: engine failure\n");
        }
        std::fflush(stderr);
        ::_exit(1);
    }
    pipe.close_end(1);
    // Each index is one atomic write, smaller than PIPE_BUF. Drain at every
    // poll and once after reaping to retain hits that preceded cancellation.
    auto drain = [&] {
        std::size_t index;
        for (;;) {
            const auto count = ::read(pipe.fd[0], &index, sizeof(index));
            if (count == sizeof(index)) observed(index);
            else if (count == 0 || (count < 0 && (errno == EAGAIN || errno == EWOULDBLOCK))) return;
            else if (count >= 0 || errno != EINTR) throw std::runtime_error("invalid witness result");
        }
    };
    const auto wait = wait_group(pid, deadline, drain);
    drain();
    if (wait.timed_out) {
        std::fprintf(stderr, "shallow BMC: timed out\n");
        std::fflush(stderr);
    } else if (WIFSIGNALED(wait.status)) {
        std::fprintf(stderr, "shallow BMC: terminated by signal %d\n", WTERMSIG(wait.status));
        std::fflush(stderr);
    }
}

void Reporter::send(std::size_t index, const char* status, const std::string& detail) const {
    std::ostringstream record;
    record << index << ' ' << status << ' ' << std::quoted(detail) << '\n';
    write_events(record.str());
}

void Reporter::write_events(const std::string& text) const {
    if (pending) {
        pending->append(text);
        return;
    }
    std::size_t offset = 0;
    while (offset < text.size()) {
        const auto count = ::write(fd, text.data() + offset, text.size() - offset);
        if (count > 0) offset += static_cast<std::size_t>(count);
        else if (count < 0 && errno != EINTR) throw os_error("send EBMC result");
    }
}

void export_hints(front::Task task, const fs::path& path, bool routes, std::size_t rounds) {
    ObligationInputs inputs;
    auto& plan = inputs.certification;
    plan.export_only = true;
    plan.rounds = rounds;
    for (const auto& obligation : task.obligations) {
        if (obligation.for_each) throw std::runtime_error("export requires explicit cut paths");
        auto& step = plan.steps.emplace_back();
        step.property = task.goal->value;
        for (const auto& cut : obligation.cuts)
            (obligation.name.value == "open" ? inputs.cuts : step.cuts).push_back(cut.value);
    }
    task.mode.value = front::Mode::pdr;
    task.properties = {*task.goal};
    Scratch scratch(fs::temp_directory_path(), "crisp-export.XXXXXX");
    own_children();
    std::string events;
    const auto start = Clock::now();
    const auto limit = std::chrono::duration_cast<std::chrono::seconds>(Deadline::max() - start);
    const auto deadline = start + std::chrono::seconds(std::min<std::uint64_t>(task.timeout_seconds.value, limit.count()));
    const auto wait = run_worker(task, scratch.path, deadline, events, routes ? EngineRun::routes : EngineRun::certify, {}, inputs);
    if (wait.timed_out) throw std::runtime_error("hint export timed out");
    if (wait.status) {
        std::ifstream log(scratch.path / "diagnostics.log");
        if (log.peek() != EOF) std::cerr << log.rdbuf();
        throw std::runtime_error("hint export failed");
    }
    if (!publish_file(scratch.path / (routes ? "routes.tsv" : "cone.aig"), fs::absolute(path), deadline))
        throw std::runtime_error("hint export timed out");
}

void run(front::Task task, Summary& summary, bool multiple_tasks) {
    const auto start = Clock::now();
    const auto max_seconds = std::chrono::duration_cast<std::chrono::seconds>(Clock::time_point::max() - start);
    const auto seconds = std::min<std::uint64_t>(task.timeout_seconds.value, max_seconds.count());
    const auto deadline = start + std::chrono::seconds(seconds);
    const auto output = task_output_dir(task);
    TaskProgress progress(output);
    const auto assertions = output / "smart_assertion.sv";
    if (task.smart.value == front::ToolUse::on) fs::remove(assertions);
    check_options(task);
    // Generated Verilog refers to files in scratch. Keep the SALT stem out
    // of those paths, since it may contain characters such as a newline.
    Scratch scratch(output.parent_path(), ".crisp-ebmc.XXXXXX");
    std::string events;
    own_children();
    if (task.mode.value == front::Mode::simulate)
        return run_simulate(task, scratch.path, deadline, progress, summary, start);
    if (task.certify.value) fs::remove_all(output / "cert"); // certificates of an earlier run
    if (task.frontend.value == front::Frontend::native && task.rtl_mode.value == front::RtlMode::strict &&
        !front::model_task(task) && !check_rtl(task, scratch.path, deadline)) {
        summary.error = true;
        return;
    }
    const auto timeout = "timeout after " + std::to_string(seconds) + " s";
    // mode compose (spec 47): the obligations, up to thread engine runs at a time, then the composed verdict.
    if (task.mode.value == front::Mode::compose) {
        InputDigests inputs;
        Composer(task, scratch.path, deadline, timeout, progress, output, inputs).run(summary, start);
        return;
    }
    const auto none_checked = [&](bool timed_out) {
        summary.incomplete = true;
        std::cout << (timed_out ? "  unknown  " + timeout + " before assertion discovery\n" : "  no assertions\n");
    };
    LocalResult local;
    const bool veval_only = task.veval.value == front::ToolUse::only;
    const bool haggis = !veval_only && task.haggis.value != front::ToolUse::off;
    if (haggis) discover_haggis(task, scratch.path, deadline, local);
    if (!local.timed_out && (haggis ? !local.targets.empty() : task.veval.value != front::ToolUse::off)) {
        auto until = deadline;
        if (haggis && task.veval.value == front::ToolUse::on) {
            until = start + (deadline - start) / 5 * 2;
            if (seconds >= 10) until = std::max(until, start + std::chrono::seconds(5));
        }
        run_veval(task, scratch.path, until, until < deadline ? "veval phase timeout" : timeout, progress, local);
        if (haggis && Clock::now() >= deadline) local.timed_out = true;
        if (local.failed) {
            summary.error = true;
            if (constant_oob_rejected(task, scratch.path / "diagnostics.log")) return;
            std::cerr << "crisp: veval could not lower the design\n";
            std::ifstream log(scratch.path / "diagnostics.log");
            if (log.peek() != std::ifstream::traits_type::eof()) std::cerr << log.rdbuf();
            return;
        }
    }
    if (!veval_only) local.resident->close(); // release memory before the next tool
    if (haggis) run_haggis(task, scratch.path, deadline, local, progress);
    const auto finish_local = [&](bool all) {
        finish_local_vacuity(local, deadline, progress);
        for (const auto& line : local.lines) {
            if (!all && !local.decided.count(line.name)) continue;
            print_line(line, summary, start);
        }
    };
    if (veval_only || task.haggis.value == front::ToolUse::only ||
        (haggis && (local.timed_out || local.lines.size() == local.decided.size()))) {
        finish_local(true);
        if (local.lines.empty()) none_checked(local.timed_out);
        return;
    }
    std::optional<Certifier> certifier;
    if (task.certify.value) certifier.emplace(task, scratch.path, timeout, output);
    const bool search = task.certify.value && task.mode.value != front::Mode::bmc;
    const auto wait = [&] {
        if (task.smart.value == front::ToolUse::on) {
            // SMART also consumes reset and runs checks. Validate before starting it.
            if (task.reset) {
                const auto validated = run_worker(task, scratch.path, deadline, events, EngineRun::validate_reset);
                if (validated.timed_out || !WIFEXITED(validated.status) || WEXITSTATUS(validated.status) != 0)
                    return validated;
                events.clear();
            }
            mine(task, scratch.path, deadline);
        }
        const auto operation = lasso_json_enabled() ? EngineRun::solve_with_lasso : EngineRun::solve;
        if (!search) return run_worker(task, scratch.path, deadline, events, operation, local.decided);
        return search_certificates(task, scratch.path, start, deadline, operation, *certifier, events, local.decided);
    }();
    auto reports = read_events(events);
    // Like check_options, but known only once the design is elaborated.
    if (!reports.configuration.empty()) throw std::runtime_error(reports.configuration);
    const bool reject_undriven = task.undriven.value == front::Undriven::error;
    const bool rejected = reject_undriven && !reports.undriven.empty();
    const bool failed = rejected || (!wait.timed_out && (!WIFEXITED(wait.status) || WEXITSTATUS(wait.status) != 0));
    if (failed && reports.properties.empty() && constant_oob_rejected(task, scratch.path / "diagnostics.log")) {
        summary.error = true;
        return;
    }
    for (const auto& detail : reports.undriven) {
        std::cerr << (reject_undriven ? "crisp: error: " : "crisp: warning: ");
        if (multiple_tasks && task.name) std::cerr << '[' << task.name->value << "] ";
        std::cerr << detail << '\n';
    }
    auto& properties = reports.properties;
    // Spec 50: a BTOR2 or AIGER property has no SVA antecedent.
    if (front::model_task(task))
        for (auto& p : properties) p.vacuity = "not applicable";
    bool diagnostics = failed;
    if (failed) {
        if (!reports.primary_complete) summary.error = true;
        if (WIFSIGNALED(wait.status))
            std::cerr << "crisp: EBMC terminated by signal " << WTERMSIG(wait.status) << '\n';
    }
    if (wait.timed_out) {
        // The whole-design run may stop before it announces the remaining assertions.
        std::set<std::string> announced = local.decided;
        for (const auto& p : properties) announced.insert(p.name);
        for (const auto& line : local.lines)
            if (!announced.count(line.name)) properties.push_back({line.name, "pending", {}});
    }
    if (properties.empty() && !failed && local.decided.empty()) none_checked(wait.timed_out);
    std::vector<Claim> claims;
    std::vector<std::string> certified;
    for (std::size_t i = 0; i < properties.size(); ++i) {
        auto& p = properties[i];
        const auto verdict = certifier ? certifier->verdict(p.name) : "";
        if (!verdict.empty() && (p.status == "pending" || p.status == "unknown")) {
            p.status = verdict;
            p.detail = "decided by its certificate";
        }
        // Discovery alone carries no assertion result.
        const bool reported = p.status != "pending";
        if (p.status == "refuted" && p.detail.empty()) {
            auto dest = wave_path(task, p.name);
            if (publish_file(scratch.path / (std::to_string(i) + ".vcd"), dest, deadline)) {
                p.detail = dest.string();
                // Spec 56: <property>.cex next to the VCD, or the reason there is none.
                if (front::model_task(task)) {
                    const auto cex = scratch.path / (std::to_string(i) + ".cex");
                    const auto published = fs::path(dest).replace_extension(".cex");
                    const auto reason = reports.hwmcc_unavailable.find(i);
                    std::string why = reason != reports.hwmcc_unavailable.end() ? reason->second : "";
                    if (why.empty()) {
                        try {
                            if (!fs::is_regular_file(cex) || !publish_file(cex, published, deadline))
                                why = "write-failed";
                        } catch (const std::exception&) {
                            why = "write-failed";
                        }
                    }
                    if (!why.empty()) {
                        std::error_code ignored;
                        if (!fs::is_directory(fs::symlink_status(published, ignored)))
                            fs::remove(published, ignored);
                        p.detail += "; no HWMCC witness: " + why;
                    }
                }
                if (lasso_json_enabled()) {
                    const auto from = scratch.path / (std::to_string(i) + ".witness.json");
                    const auto name = file_name(p.name, "." + progress.artifact_tag() + ".witness.json");
                    const auto certificate = dest.parent_path() / name;
                    try {
                        if (fs::is_regular_file(from)) {
                            if (publish_file(from, certificate, deadline))
                                std::cout << "  witness  " << certificate.string() << '\n';
                            else
                                std::cerr << "crisp: warning: witness export timed out for " << p.name << '\n';
                        } else if (auto why = reports.witness_unavailable.find(i);
                                   why != reports.witness_unavailable.end()) {
                            std::cerr << "crisp: warning: no witness export for " << p.name << ": "
                                      << why->second << '\n';
                        }
                    } catch (const std::exception& error) {
                        std::cerr << "crisp: warning: witness export failed for " << p.name << ": "
                                  << error.what() << '\n';
                    }
                }
            } else { p.status = "unknown"; p.detail = timeout; }
        }
        if (!verdict.empty() && p.status != verdict && (p.status == "proved" || p.status == "refuted")) {
            certifier->contradict(p.name, p.status);
            certified.push_back(p.name);
            p.detail = "EBMC " + p.status + " it" + (p.detail.empty() ? "" : " (" + p.detail + ")") +
                       ", but its certificate shows the opposite";
            p.status = "error";
        }
        if (p.status == "pending") {
            p.status = wait.timed_out || failed ? "unknown" : "error";
            p.detail = wait.timed_out ? timeout : "EBMC returned no result";
        }
        if (p.status == "error") {
            summary.error = diagnostics = true;
            std::cerr << "crisp: " << p.name << ": " << p.detail << '\n';
            p.status = "unknown";
        }
        if (reported) progress.record("final", p);
        print_line(p, summary, start);
        if (task.certify.value && p.status == "passed") {
            summary.incomplete = true;
            std::cout << "  certificate  " << p.name << "  none  a bounded result has no certificate\n";
        }
        if (task.certify.value && (p.status == "proved" || p.status == "refuted")) {
            certified.push_back(p.name);
            const auto witness = front::model_task(task) ? wave_path(task, p.name).replace_extension(".cex")
                                                         : scratch.path / (std::to_string(i) + ".violation");
            if (verdict.empty()) claims.push_back(claim_of(task, p, witness, ic3_directory(scratch.path, i)));
        }
    }
    if (task.smart.value == front::ToolUse::on && !diagnostics && !wait.timed_out) {
        if (Clock::now() >= deadline || !publish_file(scratch.path / "smart_assertion.sv", assertions, deadline))
            throw std::runtime_error("SMART output exceeded the task timeout");
        std::cout << "  SMART assertions  " << assertions.string() << '\n';
    }
    if (diagnostics) {
        std::ifstream log(scratch.path / "diagnostics.log");
        if (log.peek() != std::ifstream::traits_type::eof()) std::cerr << log.rdbuf();
        else if (failed && !rejected) std::cerr << "crisp: EBMC failed during verification\n";
    }
    if (certifier) certifier->run(claims, deadline);
    for (const auto& name : certified) certifier->report(name, progress, summary);
    finish_local(false);
}
} // namespace crisp::check
