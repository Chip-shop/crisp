cmake_minimum_required(VERSION 3.20)
project(slang-ebmc LANGUAGES CXX)
set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

set(SLANG_SOURCE "" CACHE PATH "Patched checkout of slang v11.0")
if(NOT SLANG_SOURCE OR BUILD_SHARED_LIBS OR SLANG_USE_CPPTRACE)
  message(FATAL_ERROR "requires patched SLANG_SOURCE and static slang without cpptrace")
endif()
set(SLANG_INCLUDE_TESTS OFF CACHE BOOL "")
set(SLANG_INCLUDE_INSTALL OFF CACHE BOOL "")
set(SLANG_USE_MIMALLOC OFF CACHE BOOL "")
add_subdirectory("${SLANG_SOURCE}" slang EXCLUDE_FROM_ALL)

set(EBMC_SRC "" CACHE PATH "src directory of hw-cbmc")
if(NOT EBMC_SRC)
  message(FATAL_ERROR "requires EBMC_SRC")
endif()
set(CBMC "${EBMC_SRC}/../lib/cbmc/src")
add_library(slang-ebmc STATIC
  slang_frontend.cpp
  slang_simulate.cpp
  slang_driver.cpp
  slang_clock_alias.cpp
  slang_clock_contract.cpp
  slang_clock_gate.cpp
  slang_diagnostics.cpp
  slang_inject.cpp
  slang_index.cpp
  slang_cone.cpp
  slang_types.cpp
  slang_expr.cpp
  slang_stmt.cpp
  slang_sva_stmt.cpp
  slang_assertions.cpp
  slang_temporal.cpp
  slang_subroutine.cpp
  slang_module.cpp)
target_include_directories(slang-ebmc PRIVATE "${EBMC_SRC}" "${CBMC}")
target_compile_definitions(slang-ebmc PRIVATE "LOCAL_IREP_IDS=<hw_cbmc_irep_ids.h>")
target_link_libraries(slang-ebmc PRIVATE slang::slang)

# Make links EBMC's C++17 objects with this C++20 target and its dependencies.
file(GENERATE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/slang-ebmc.libs"
  CONTENT "$<TARGET_FILE:slang-ebmc> $<TARGET_FILE:slang::slang> $<TARGET_FILE:fmt::fmt>\n")
