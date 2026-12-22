# veval's tests, run by "make test-veval". src/check/ebmc.mk builds the programs in BIN; EBMC is build/ebmc-slang.
cmake_minimum_required(VERSION 3.16)
project(veval_test NONE)
enable_testing()
set(here "${CMAKE_CURRENT_SOURCE_DIR}")

foreach(top IN ITEMS dynamic_word_bit dynamic_row_column fixed_column
                     combinational_bit out_of_bounds_bit dynamic_vector_bit)
    set(frontend slang)
    if(top STREQUAL "out_of_bounds_bit")
        set(frontend native)
    endif()
    add_test(NAME veval.array_write.${top}
        COMMAND "${BIN}/veval-NestedArrayWrites" "${top}" "${here}/nested_array_writes.sv" ${frontend})
endforeach()
foreach(top IN ITEMS mixed mixed_comb)
    add_test(NAME veval.array_drivers.${top}
        COMMAND "${BIN}/veval-MixedArrayDrivers" "${top}" "${here}/mixed_array_drivers.sv" slang)
endforeach()
foreach(top IN ITEMS overlap dynamic_overlap static_outer_prefix)
    add_test(NAME veval.array_drivers.${top}
        COMMAND "${CMAKE_COMMAND}" "-DLOWER=${BIN}/veval-Lower" "-DTOP=${top}"
            "-DDESIGN=${here}/mixed_array_drivers.sv" -P "${here}/RejectMixedArrayDrivers.cmake")
endforeach()
add_test(NAME veval.dual_port_ram COMMAND "${BIN}/veval-DualPortRam" "${here}/dual_port_ram.sv")
add_test(NAME veval.dual_port_ram_ebmc
    COMMAND "${CMAKE_COMMAND}" "-DEBMC=${EBMC}" "-DDESIGN=${here}/dual_port_ram.sv" -P "${here}/DualPortRamEbmc.cmake")
add_test(NAME veval.aggregate_port_product
    COMMAND "${CMAKE_COMMAND}" "-DLOWER=${BIN}/veval-Lower" "-DEBMC=${EBMC}" "-DFIXTURES=${here}"
        -P "${here}/AggregatePortProduct.cmake")
add_test(NAME veval.aggregate_function_product
    COMMAND "${CMAKE_COMMAND}" "-DLOWER=${BIN}/veval-Lower" "-DEBMC=${EBMC}" "-DDESIGN=${here}/aggregate_function.sv"
        -P "${here}/AggregateFunctionProduct.cmake")
add_test(NAME veval.select_ranges_product
    COMMAND "${CMAKE_COMMAND}" "-DLOWER=${BIN}/veval-Lower" "-DEBMC=${EBMC}" "-DDESIGN=${here}/select_ranges.sv"
        -P "${here}/SelectRangesProduct.cmake")
