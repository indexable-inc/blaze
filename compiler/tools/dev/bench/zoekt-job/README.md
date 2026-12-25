# Zoekt literal search

Run `dev versus zoekt` on Apple silicon. Use `zoekt/scan` or `zoekt/index` to select one job. The rival is the unchanged `zoekt.main` in Blood 0.0.20, `bench/zoekt/blood`. The Blaze port and [fixture generator](/compiler/tools/dev/bench/bench-inputs/src/zoekt.bl) follow that source, under its [MIT license](/compiler/tools/dev/bench/zoekt-job/LICENSE).

Both programs read the same UTF-8 corpus and queries. Each document has two NUL-terminated fields, a unique path in ascending order and its content. Each query has three, the field (`file` or `content`), matching mode (`exact` or `fold`) and a nonempty literal. Each match reports the document number, byte offset and byte length in the original text. Matches are leftmost and non-overlapping. Folding can change the encoded width. Short folded literals follow the pinned regex prefix rule.

Both commands use round zero. This runs all twelve queries once and prints every ordered range. Positive rounds in Blood batch queries until a clock deadline and include timestamps in the output, so they cannot guarantee equal work. The runner times the whole process, including parsing, building both field indexes when requested and writing the answer. It compares output byte for byte at each scale.

| Mode | Startup documents | Measured | Doubled |
| --- | ---: | ---: | ---: |
| Scan | 1 | 24,576 | 49,152 |
| Index | 1 | 8,192 | 16,384 |

The stock generator accepts 512 and 8,192 documents. The input test checks the 512-document files against its digests. The larger scales continue the same seeded sequence and recompute the late query for the new size. The scan needs a larger corpus to clear the startup gate. Compare each row against its own rival.

The scan uses the public substring and paired-byte searches. The index builds separate path and content postings, sorts packed trigram and position pairs, intersects the two rarest lists, checks document boundaries and verifies each whole needle. It scans short literals and rechecks fields containing non-ASCII case changes. This measures the pinned literal experiment. It does not cover ranking, repository lookup or a production Zoekt daemon.
