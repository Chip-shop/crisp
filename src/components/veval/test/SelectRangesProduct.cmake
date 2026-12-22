# Products of selects over offset and ascending packed arrays and vectors must
# name the source elements: EBMC proves every transported property. Slang gives
# vector_offset[j] a free value where j leaves the range, separately in the
# design and in the property. That property does not hold, and is not written.
if("$ENV{TMPDIR}" STREQUAL "" OR NOT IS_DIRECTORY "$ENV{TMPDIR}")
    message(FATAL_ERROR "Set TMPDIR to the project experiment directory")
endif()
foreach(frontend IN ITEMS native slang)
    string(RANDOM LENGTH 16 ALPHABET 0123456789abcdef suffix)
    set(work "$ENV{TMPDIR}/veval-select-ranges-${suffix}")
    execute_process(COMMAND "${VEVAL}" transport "${DESIGN}" --top select_boundary --frontend ${frontend}
        --out "${work}/products" RESULT_VARIABLE result ERROR_VARIABLE error OUTPUT_QUIET)
    set(product "${work}/products/select_dut_spec.sv")
    if(NOT result EQUAL 0 OR NOT EXISTS "${product}")
        message(FATAL_ERROR "Expected a select product in ${work}\n${error}")
    endif()
    execute_process(COMMAND "${EBMC}" --systemverilog --bound 1 --top select_dut_spec "${DESIGN}" "${product}"
        RESULT_VARIABLE result ERROR_VARIABLE error OUTPUT_VARIABLE output)
    set(labels packed_down_element packed_up_element packed_down_variable packed_inner_bit
               vector_offset_bit vector_up_bit vector_up_variable function_steps)
    if(frontend STREQUAL "native")
        list(APPEND labels vector_offset_variable)
    elseif(output MATCHES "vector_offset_variable")
        message(FATAL_ERROR "A property over a free value was published in ${product}")
    endif()
    set(failed "")
    foreach(label IN LISTS labels)
        if(NOT output MATCHES "\\.${label}\\][^\n]*: PROVED up to bound 1")
            list(APPEND failed ${label})
        endif()
    endforeach()
    if(failed)
        message(FATAL_ERROR "EBMC did not prove ${failed} on ${product}\n${output}\n${error}")
    endif()
    file(REMOVE_RECURSE "${work}")
endforeach()
