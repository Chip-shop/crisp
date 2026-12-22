// ebmc-slang: the EBMC command line with --frontend slang and slang-strict.
#include "slang_frontend.h"

#include <ebmc/ebmc_parse_options.h>

int main(int argc, const char **argv)
{
  slang_register_frontend();
  return ebmc_main(argc, argv);
}
