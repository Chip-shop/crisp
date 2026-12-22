#include "SavedVerdicts.h"
#include "util/database/JsonEscape.h"
#include "util/database/Json.h"
#include <cmath>
#include <limits>
#include <istream>
#include <stdexcept>

namespace veval {
namespace environment {

// --- the verdict record -----------------------------------------------------
//
// Preserve the historical writer layout. Read through the shared linear JSON
// parser, then validate the complete record before returning any verdict.

namespace {

std::string verdictString(const json_objectt& row, const std::string& name,
                          bool required = false) {
    const auto& value = row[name];
    if (value.is_null() && !required) return {};
    if (!value.is_string())
        throw std::runtime_error("invalid verdict string field: " + name);
    return value.value;
}

std::vector<std::string> verdictStrings(const json_objectt& row,
                                        const std::string& name) {
    const auto& value = row[name];
    if (value.is_null()) return {};
    if (!value.is_array())
        throw std::runtime_error("invalid verdict string-array field: " + name);
    std::vector<std::string> result;
    for (const auto& element : to_json_array(value)) {
        if (!element.is_string())
            throw std::runtime_error("invalid verdict string-array element: " + name);
        result.push_back(element.value);
    }
    return result;
}

std::optional<double> verdictSeconds(const json_objectt& row) {
    const auto& value = row["seconds"];
    if (value.is_null()) return {};
    if (!value.is_number()) throw std::runtime_error("invalid verdict seconds type");
    std::size_t consumed = 0;
    const auto number = std::stod(value.value, &consumed);
    if (consumed != value.value.size() || !std::isfinite(number) || number < 0)
        throw std::runtime_error("invalid verdict seconds value");
    return number;
}

std::optional<long> verdictRss(const json_objectt& row) {
    const auto& value = row["peak_rss_kb"];
    if (value.is_null()) return {};
    if (!value.is_number()) throw std::runtime_error("invalid verdict RSS type");
    std::size_t consumed = 0;
    const auto number = std::stold(value.value, &consumed);
    if (consumed != value.value.size() || !std::isfinite(number) || number < 0 ||
        std::trunc(number) != number ||
        number > static_cast<long double>(std::numeric_limits<long>::max()))
        throw std::runtime_error("invalid verdict RSS value");
    return static_cast<long>(number);
}

}  // namespace

VerdictMap readVerdicts(std::istream& in, const std::string& sourcePath) {
    try {
        const std::string text((std::istreambuf_iterator<char>(in)),
                               std::istreambuf_iterator<char>());
        if (in.bad()) throw std::runtime_error("could not read verdict JSON");
        const auto document = result_validation::parse(text);
        if (!document.is_object() || !to_json_object(document)["verdicts"].is_array())
            throw std::runtime_error("invalid verdict JSON document");

        // No partially validated map escapes if any row is malformed.
        VerdictMap verdicts;
        for (const auto& entry : to_json_array(to_json_object(document)["verdicts"])) {
            if (!entry.is_object()) throw std::runtime_error("invalid verdict JSON row");
            const auto& row = to_json_object(entry);
            const auto instance = verdictString(row, "instance", true);
            const auto property = verdictString(row, "property", true);
            if (instance.find('\t') != std::string::npos)
                throw std::runtime_error("ambiguous tab in verdict instance key");
            lowering::ProofLine line;
            line.status = verdictString(row, "status", true);
            line.detail = verdictString(row, "detail");
            line.content = verdictString(row, "content");
            line.environment = verdictString(row, "environment");
            line.trace = verdictString(row, "trace");
            line.premiseTier = verdictString(row, "premise_tier");
            line.engine = verdictString(row, "engine");
            line.escalatedFrom = verdictString(row, "escalated_from");
            line.route = verdictString(row, "route");
            line.symEvalRecord = verdictString(row, "symeval_record");
            line.evidenceOrigin = verdictString(row, "evidence_origin");
            line.symEvalAntecedent = verdictString(row, "symeval_antecedent");
            if (!row["symeval"].is_null() && !row["symeval"].is_boolean())
                throw std::runtime_error("invalid verdict symeval marker");
            line.seconds = verdictSeconds(row);
            line.peakRssKb = verdictRss(row);
            line.assumptionsInForce = verdictStrings(row, "assumptions_in_force");
            line.assumptionsDropped = verdictStrings(row, "assumptions_dropped");
            const auto key = lowering::proofKey(instance, property);
            if (!verdicts.emplace(key, std::move(line)).second)
                throw std::runtime_error("duplicate verdict landing");
        }
        return verdicts;
    } catch (const std::exception& error) {
        if (sourcePath.empty()) throw;
        throw std::runtime_error("cannot read verdict ledger " + sourcePath + ": " + error.what());
    }
}

}  // namespace environment
}  // namespace veval
