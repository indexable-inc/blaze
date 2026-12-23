# Base tools

## Today

Blaze supplies [common programs](names.zig) itself.
A missing tool must fail the step by name. Searching the host would make results
depend on unrecorded inputs.

## Tools outside Blaze

Build one archive per platform from pinned sources. Its digest covers all programs
and belongs in the key of each step that runs one. Give the sandbox only those
programs and Blaze's own on its search path. Answer Git questions from recorded
facts so user configuration cannot affect the build.

Key unavoidable host inputs separately. The Apple SDK cannot be redistributed,
so record its version and ProductBuildVersion. Record the OS build for the kernel,
dynamic loader and system libraries.
