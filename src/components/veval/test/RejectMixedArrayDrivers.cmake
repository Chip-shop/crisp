# Slang and EBMC word the same refusal differently.
foreach(frontend IN ITEMS slang native)
    set(expected "`Verilog::\\$root\\.${TOP}\\.lane' has multiple drivers")
    if(frontend STREQUAL "slang" AND NOT TOP STREQUAL "static_outer_prefix")
        set(expected "cannot mix continuous and procedural assignments to variable 'lane")
    endif()
    execute_process(COMMAND "${VEVAL}" transport "${DESIGN}" --top "${TOP}" --frontend ${frontend}
        RESULT_VARIABLE result ERROR_VARIABLE error OUTPUT_VARIABLE output)
    if(NOT result EQUAL 1 OR NOT "${output}${error}" MATCHES "${expected}")
        message(FATAL_ERROR "${TOP}, ${frontend}: expected the overlapping-driver diagnostic, got ${result}\n${output}${error}")
    endif()
endforeach()
