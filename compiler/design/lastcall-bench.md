# Three state machines on Apple silicon

These are benchmark inputs. No timings or compilation results yet. Each pair uses
the same read-only byte slice. The assembly takes its address in x0 and byte count
in x1 and returns the answer in x0. The [standalone driver](/compiler/tools/dev/bench/lastcall/src/main.bl) contains all nine kernels.
Build the folder `compiler/tools/dev/bench/lastcall` with Blaze at speed optimization on Apple silicon. Its default
run checks the short inputs. After inspecting recursion, pass `--long` for
full inputs and timing. Each TSV row gives machine, input, variant, median
nanoseconds, total bytes per sample and checksum. Use external profiling
for hardware counters and memory.

## Bytecode

The low two bits select increment, double, invert or shift right. Arithmetic wraps
at 64 bits. Each handler in the assembly has its own indirect jump. The table
stores byte offsets from its start and stays within 256 bytes.

## JSON structural lexer

Count completed strings and the six punctuation tokens outside strings. An
escape consumes one following byte. Ignore all other bytes and incomplete
strings. This measures structural scanning only. It omits validation and
scalar tokenization.

## Regular expression

Count matches of `ab*c` anywhere. An `a` in the middle starts a new candidate.

## Measurement protocol

Generate 65,536 bytes per machine by repeating its row and truncating.
Also run each machine on the same random stream. Start with unsigned 32-bit
state 1. Before each byte update it to `1664525 * state + 1013904223`
modulo 2³² and take the high byte.

| Machine | One period | Answer for one period |
|---|---|---|
| Bytecode | hex `00 01 00 02 03` | `0x7ffffffffffffffe` |
| JSON | ASCII `{"k":["a\",b",42]}` | 8 |
| Expression | ASCII `aabbcacxabbbd` | 2 |

Check the three answers against one another on every prefix of a period,
empty input, each single byte, and overlapping 257-byte windows starting at
offsets 0 through 63 of the random stream. All writes are local. Check the
full inputs separately. First inspect generated code for stack growth across
a cycle. If present, record the failure and skip large recursive runs.

Use a single thread and speed optimization. Pass runtime inputs through an
opaque call boundary and consume every answer in a wrapping sum. Warm each
variant once. Rotate loop, functions and assembly through first place over
nine rounds of 256 calls each. Report the median cycles and instructions per
byte, peak resident memory, code size including tables, checksum, CPU and
compiler revision. Inspect the hot path for stack traffic, calls and distinct
dispatch sites. Leave unavailable counters blank.
