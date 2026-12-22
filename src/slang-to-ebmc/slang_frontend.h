#ifndef EBMC_SLANG_FRONTEND_H
#define EBMC_SLANG_FRONTEND_H

#include <verilog/typed_frontend.h>

/// --frontend slang and slang-strict
class slang_frontendt final : public typed_frontendt
{
public:
  std::string name() const override
  {
    return "slang";
  }

  std::vector<std::string> selectors() const override
  {
    return {"slang", "slang-strict"};
  }

  std::string options() const override;
  std::string help() const override;
  void resolve_options(cmdlinet &) const override;
  void check_options(const cmdlinet &) const override;

  std::optional<verilog_elaborationt> elaborate(
    const cmdlinet &,
    message_handlert &,
    std::unique_ptr<typed_frontend_sessiont> *) override;

  verilog_injectiont inject(
    const verilog_elaborationt &,
    const verilog_instance_ordert &,
    const std::vector<verilog_injected_itemt> &,
    const typed_frontend_sessiont *,
    message_handlert &) override;
};

/// Makes --frontend slang and slang-strict available. A program that links
/// this front end calls it before ebmc_main(), or before it opens a resident
/// session. Repeated calls have no effect.
void slang_register_frontend();

/// Elaborates a design without keeping it open.
std::optional<verilog_elaborationt>
slang_elaborate(const cmdlinet &, message_handlert &);

#endif
