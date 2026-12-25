#include "backend.hpp"

#include "check/process.hpp"
#include "circuit.hpp"
#include "ic3.hpp"

#include <cerrno>
#include <chrono>
#include <fstream>
#include <new>
#include <sstream>
#include <stdexcept>
#include <string_view>
#include <thread>
#include <utility>

#include <fcntl.h>
#include <sys/wait.h>
#include <unistd.h>

namespace crisp::ic3 {
namespace {
namespace fs = std::filesystem;

std::string read_file(const fs::path& path) {
    std::ifstream in(path, std::ios::binary);
    std::ostringstream text;
    text << in.rdbuf();
    return text.str();
}

// Run a program with its output in `log'. Returns its exit status, 128 plus the number of the signal that ended it, or -1
// if it was stopped. It has a process group of its own, which ends as a whole: with the program, when it is stopped, and
// when this process dies.
int run(std::vector<std::string> args, const fs::path& log, const Stop& stop) {
    std::vector<char*> argv;
    for (auto& arg : args) argv.push_back(arg.data());
    argv.push_back(nullptr);
    const int out = ::open(log.c_str(), O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0666);
    if (out < 0) throw check::os_error("write the log of an IC3 backend");
    pid_t leader;
    try {
        leader = check::fork_group();
    } catch (...) {
        ::close(out);
        throw;
    }
    if (leader == 0) {
        // The leader stays: it can end the group when Crisp dies, and the program cannot.
        const auto program = ::fork();
        if (program < 0) ::_exit(126);
        if (program == 0) {
            const int in = ::open("/dev/null", O_RDONLY);
            if (in < 0 || ::dup2(in, 0) < 0 || ::dup2(out, 1) < 0 || ::dup2(out, 2) < 0) ::_exit(126);
            ::execvp(argv[0], argv.data());
            ::_exit(127);
        }
        int status;
        while (::waitpid(program, &status, 0) < 0) if (errno != EINTR) ::_exit(126);
        ::_exit(WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status));
    }
    ::close(out);
    bool stopped = false;
    try {
        while (!check::has_exited(leader) && !(stopped = stop && stop())) std::this_thread::sleep_for(std::chrono::milliseconds(2));
    } catch (...) {
        check::end_group(leader);
        throw;
    }
    const int status = check::end_group(leader);
    if (stopped) return -1;
    const int code = WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);
    if (code == 127) throw std::runtime_error("cannot run " + args[0]);
    return code;
}

class Builtin : public Backend {
    Answer search(const aiger& model, const fs::path&, const Stop& stop) const override {
        using Clock = std::chrono::steady_clock;
        const auto begin = Clock::now();
        const auto stopped = [&] { return stop && stop(); };
        // Now and then, the main search lets a thorough one have a turn of a quarter of the time so far.
        Clock::duration turn = std::chrono::seconds(4);
        Answer thorough;
        const auto pause = [&] {
            if (stopped()) return true;
            if (Clock::now() - begin < turn) return false;
            const auto limit = Clock::now() + turn / 4;
            thorough = check(model, [&] { return stopped() || Clock::now() >= limit; }, true);
            turn = 2 * (Clock::now() - begin);
            return !std::holds_alternative<Unknown>(thorough);
        };
        try {
            auto answer = check(model, pause);
            return std::holds_alternative<Unknown>(answer) ? thorough : answer;
        } catch (const std::bad_alloc&) {
            return Unknown{"out of memory"};
        }
    }
};

class External : public Backend {
public:
    explicit External(std::vector<std::string> command) : command_(std::move(command)) {}

private:
    std::vector<std::string> command_;

    Answer search(const aiger& model, const fs::path& scratch, const Stop& stop) const override {
        const auto input = scratch / "model.aig", certificate = scratch / "certificate", log = scratch / "log";
        write_circuit(*copy(model), input);
        auto args = command_;
        for (auto& arg : args)
            for (const auto& [name, file] : {std::pair{"{model}", &input}, {"{certificate}", &certificate}})
                for (std::size_t at = 0; (at = arg.find(name, at)) != arg.npos; at += file->native().size())
                    arg.replace(at, std::string_view(name).size(), file->native());
        const int status = run(std::move(args), log, stop);
        if (status < 0) return Unknown{"stopped"};
        std::string kind;
        std::ifstream(certificate) >> kind;
        if (kind == "aig" || kind == "aag") return Safe{read_circuit(certificate)};
        if (kind == "1") return read_run(certificate);
        const auto text = read_file(log);
        const auto end = text.find_last_not_of('\n');
        const auto line = end == text.npos ? "" : text.substr(text.rfind('\n', end) + 1, end - text.rfind('\n', end));
        return Unknown{command_[0] + " wrote no certificate (exit status " + std::to_string(status) + ")" +
                       (line.empty() ? "" : ": " + line)};
    }
};

class Abc : public Backend {
public:
    Abc(std::string program, std::string command) : program_(std::move(program)), command_(std::move(command)) {}

private:
    std::string program_, command_;

    // ABC wants latches that start at 0 and no constraints: complement a latch that starts at 1, read an uninitialized one
    // from an input until the latch `started' is set, and let the latch `violated' record a broken constraint.
    Answer search(const aiger& from, const fs::path& scratch, const Stop& stop) const override {
        const auto circuit = new_circuit();
        circuit->maxvar = from.maxvar;
        const Builder to{circuit.get()};
        const unsigned started = to.fresh();
        ::aiger_add_latch(circuit.get(), started, 1, "started");
        std::vector<unsigned> value(std::size_t(from.maxvar) + 1), uninitialized, constraints, bad;
        const auto of = [&](unsigned lit) { return value[lit >> 1] ^ (lit & 1); };
        for (unsigned i = 0; i < from.num_inputs; ++i) {
            const auto lit = from.inputs[i].lit;
            ::aiger_add_input(circuit.get(), lit, nullptr);
            value[lit >> 1] = lit;
        }
        for (unsigned i = 0; i < from.num_latches; ++i) {
            const auto& latch = from.latches[i];
            if (latch.reset > 1) {
                uninitialized.push_back(i);
                value[latch.lit >> 1] = to.lor(to.land(started, latch.lit), to.land(started ^ 1, to.input()));
            } else value[latch.lit >> 1] = latch.lit ^ latch.reset;
        }
        to.copy(from, value);
        for (unsigned i = 0; i < from.num_latches; ++i) {
            const auto& latch = from.latches[i];
            ::aiger_add_latch(circuit.get(), latch.lit, of(latch.next) ^ (latch.reset == 1), ("L" + std::to_string(i)).c_str());
        }
        for (unsigned i = 0; i < from.num_constraints; ++i) constraints.push_back(of(from.constraints[i].lit));
        for (const auto lit : bad_states(from)) bad.push_back(of(lit) ^ 1);
        const auto legal = to.all(constraints), violated = to.fresh();
        ::aiger_add_latch(circuit.get(), violated, 1, "violated"); // its next state needs its literal
        circuit->latches[circuit->num_latches - 1].next = to.lor(violated, legal ^ 1);
        ::aiger_add_output(circuit.get(), to.all({to.all(bad) ^ 1, legal, violated ^ 1}), nullptr);

        const auto model = scratch / "model.aig", cubes = scratch / "invariant.pla", trace = scratch / "run", log = scratch / "abc.log";
        write_circuit(*circuit, model);
        const auto command = command_ + (command_.rfind("pdr", 0) == 0 ? " -d -o -I " + cubes.string() : "");
        run({program_, "-c", "read_aiger " + model.string() + "; " + command + "; write_cex -a " + trace.string()}, log, stop);
        const auto answer = read_file(log);
        if (answer.find("was asserted in frame") != answer.npos) {
            // One line of register values, then one line of inputs per cycle.
            std::istringstream lines(read_file(trace));
            std::string line;
            std::getline(lines, line);
            Unsafe found;
            for (unsigned i = 0; i < from.num_latches; ++i) found.state.push_back(from.latches[i].reset == 1);
            while (std::getline(lines, line) && line.size() == circuit->num_inputs) {
                if (found.inputs.empty())
                    for (std::size_t i = 0; i < uninitialized.size(); ++i)
                        found.state[uninitialized[i]] = line[from.num_inputs + i] == '1';
                auto& cycle = found.inputs.emplace_back();
                for (unsigned i = 0; i < from.num_inputs; ++i) cycle.push_back(line[i] == '1');
            }
            return found;
        }
        // PDR gives a constant output no verdict of its own; it needs no invariant.
        if (answer.find("Property proved") == answer.npos && answer.find("All outputs solved") == answer.npos)
            return Unknown{"ABC has no answer"};
        return Safe{invariant(from, cubes)};
    }

    static std::shared_ptr<aiger> invariant(const aiger& from, const fs::path& cubes) {
        const auto result = new_circuit();
        const Builder out{result.get()};
        std::vector<unsigned> latch, reset;
        bool free = false;
        for (unsigned i = 0; i < from.num_latches; ++i) {
            latch.push_back(out.input());
            if (from.latches[i].reset > 1) free = true;
            else reset.push_back(latch.back() ^ from.latches[i].reset ^ 1);
        }
        // ABC's invariant speaks of the uninitialized latches only after the first step.
        const auto first = free ? out.all(reset) : 0;
        std::istringstream lines(read_file(cubes));
        std::vector<std::string> names;
        for (std::string line; std::getline(lines, line);) {
            std::istringstream words(line);
            std::string word;
            words >> word;
            if (word == ".ilb") while (words >> word) names.push_back(word);
            if (word.empty() || std::string_view("01-").find(word[0]) == std::string_view::npos) continue;
            if (word.size() != names.size()) throw std::runtime_error("cannot read ABC's invariant");
            // The cube is unreachable. One that needs `started' low or `violated' high says nothing here.
            std::vector<unsigned> cube;
            bool relevant = true;
            for (std::size_t i = 0; i < names.size(); ++i) {
                if (word[i] == '-') continue;
                const bool high = word[i] == '1';
                if (names[i] == "started") relevant &= high;
                else if (names[i] == "violated") relevant &= !high;
                else {
                    const auto k = std::stoul(names[i].substr(1));
                    cube.push_back(latch.at(k) ^ !high ^ (from.latches[k].reset == 1));
                }
            }
            if (relevant) ::aiger_add_output(result.get(), out.lor(first, out.all(cube) ^ 1), nullptr);
        }
        if (result->num_outputs == 0) ::aiger_add_output(result.get(), 1, nullptr);
        return result;
    }
};
} // namespace

std::unique_ptr<Backend> builtin() { return std::make_unique<Builtin>(); }
std::unique_ptr<Backend> abc(std::string program, std::string command) {
    return std::make_unique<Abc>(std::move(program), std::move(command));
}
std::unique_ptr<Backend> external(std::vector<std::string> command) { return std::make_unique<External>(std::move(command)); }

} // namespace crisp::ic3
