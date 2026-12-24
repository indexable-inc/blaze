# Interactive language examples

Keep one `Lessons::default()` per page. Each `update` writes HTML templates for
the changed elements. The host applies their contents to `data-target` and sets
the named attribute for `data-attr`. For inputs the value must also reach the
live field. The host supplies the surrounding controls and handles their keys.

| Input | Meaning |
| --- | --- |
| 100 | Fill the initial query |
| 101–104 | Text, table, calls and changes |
| 105–110 | Example queries in page order |
| 111 | Submit via `ask(out, query)` |
| 112–115 | Apply, discard, simulate a concurrent edit and undo |
| 116 | Advance the route example |
| 117–118 | Promise operator index and operand |
| 119–121 | Toggle cancel, return and commit |
| 122–125 | Select a signature clause |
| 126 | Toggle the missing file handler |
| 127–129 | Speed, time and operator index |
| 130 | Exclusive prime bound |
| 131 | Prepare a rename by definition number |

The example project has seven stable definition numbers and room for sixteen
changes. No input runs as code. The promise messages use the original compiler
witnesses. The package query uses the prototype's 23 December 2026 census,
stored as CSV in name, lines, functions, tests and unsafe order. It accepts
numeric comparisons joined with `&&` and `||`, plus `sort`, `take`, `count` and
`sum` on numeric fields. It shows the first seven matches.
Run `blaze test packages/page-lessons` to exercise the same state transitions
and output as the page.
