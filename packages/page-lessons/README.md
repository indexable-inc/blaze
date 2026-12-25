# Interactive language examples

Keep one `Lessons::default()` per page. Each `update` writes HTML templates for
the changed elements. The host applies their contents to `data-target` and sets
the named attribute for `data-attr`. For inputs the value must also reach the
live field. The host supplies the surrounding controls and handles their keys.

For a moving layout, `data-layout` selects the children to measure before and
after replacement. The project views identify names by definition number.
The upgrade lesson matches repeated words and punctuation in source order.
Its `data-motion` JSON maps each new token to its previous index or null and
supplies Web Animations keyframes and timings. A removed token keeps its
screen position until its animation starts. When checking the upgrade, try
the next version during the first move and check reduced motion separately.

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
| 184 | Explain a dotted word in a code sample and link to its source or design |

The example project has seven stable definition numbers and room for sixteen
changes. No input runs as code. The promise example checks the bounded domain
in Blaze, showing the first failing return or reporting division by zero.
The page test compiles [the displayed function](/packages/page/src/next.bl)
and compares it with the text inside the markup.
The package query reads the [directory](/packages/page-directory/README.md)
snapshot at build time. Each CSV row gives the path under packages, source
lines, named functions, test declarations and unsafe tokens. The Blaze REPL
counts .bl and .rs files under each member's src folder using rustc_lexer.
In .bl files, `test adds_two { assert_eq!(2 + 2, 4); }` counts as one test
and one function, just like `#[test] fn adds_two() { assert_eq!(2 + 2, 4); }`.
Comments and literals do not count as code tokens. A member without these
source files has zero counts. The census includes ignored tests.
The query accepts
numeric comparisons joined with `&&` and `||`, plus `sort`, `take`, `count` and
`sum` on numeric fields. It shows the first seven matches.
After regenerating the directory, refresh the numbers from the same checkout.
The page test checks every member path and the count returned by the example.

```sh
set -o pipefail
counts=$(mktemp)
blaze eval - < packages/page-lessons/census.repl | sed -n 's/^row //p' > "$counts" &&
  test -s "$counts" && cp "$counts" packages/page-lessons/src/snapshot.csv &&
  blaze test packages/page-lessons && blaze test packages/page
```
