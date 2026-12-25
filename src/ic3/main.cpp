// crisp-ic3 MODEL [CERTIFICATE] [--timeout SECONDS]: IC3 on its own, for benchmarks and as an external backend.
// Prints SAFE, UNSAFE or UNKNOWN, and exits with 20, 10 or 0, or 1 after an error, as other model checkers do.
// CERTIFICATE is an AIGER circuit if the model is safe (see Safe in answer.hpp), and an AIGER witness if it is not.

#include "circuit.hpp"
#include "ic3.hpp"

#include <atomic>
#include <chrono>
#include <condition_variable>
#include <exception>
#include <iostream>
#include <mutex>
#include <new>
#include <thread>

namespace {
using namespace crisp::ic3;

// Sets a flag after some time, unless it is destroyed before.
class Alarm {
public:
    explicit Alarm(std::chrono::duration<double> time)
        : thread_([this, time] {
              std::unique_lock<std::mutex> lock(mutex_);
              if (!wake_.wait_for(lock, time, [this] { return ended_; })) rang_ = true;
          }) {}
    ~Alarm() {
        {
            std::lock_guard<std::mutex> lock(mutex_);
            ended_ = true;
        }
        wake_.notify_one();
        thread_.join();
    }
    bool rang() const { return rang_; }

private:
    std::mutex mutex_;
    std::condition_variable wake_;
    bool ended_ = false; // guarded by mutex_
    std::atomic<bool> rang_{false};
    std::thread thread_; // last: it uses the others
};

int run(int argc, char** argv) {
    std::vector<std::string> files;
    double seconds = 1e6;
    for (int i = 1; i < argc; ++i)
        if (const std::string argument = argv[i]; argument == "--timeout" && i + 1 < argc) seconds = std::stod(argv[++i]);
        else files.push_back(argument);
    if (files.empty() || files.size() > 2 || files[0].rfind("--", 0) == 0) {
        std::cerr << "usage: crisp-ic3 MODEL [CERTIFICATE] [--timeout SECONDS]\n";
        return 1;
    }
    const auto model = read_circuit(files[0]);
    if (bad_states(*model).empty()) throw std::runtime_error(files[0] + ": there is no bad state");
    const Alarm alarm{std::chrono::duration<double>(seconds)};
    const auto answer = check(*model, [&] { return alarm.rang(); });
    if (const auto* safe = std::get_if<Safe>(&answer)) {
        if (files.size() == 2) write_circuit(*safe->certificate, files[1]);
        std::cout << "SAFE\n";
        return 20;
    }
    if (const auto* unsafe = std::get_if<Unsafe>(&answer)) {
        if (files.size() == 2) write_run(*unsafe, files[1]);
        std::cout << "UNSAFE\n";
        return 10;
    }
    std::cout << "UNKNOWN\n";
    return 0;
}
} // namespace

int main(int argc, char** argv) {
    try {
        return run(argc, argv);
    } catch (const std::bad_alloc&) {
        std::cerr << "crisp-ic3: out of memory\n";
    } catch (const std::exception& error) {
        std::cerr << "crisp-ic3: " << error.what() << '\n';
    }
    return 1;
}
