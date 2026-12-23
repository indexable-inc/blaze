# CommonMark

The harness file viewer needs source ranges for blocks and list items, raw HTML,
task lists, tables, strikethrough and YAML front matter. HTML output preserves
raw markup. Use it only with trusted input.

Sources from the crates.io archives pinned in Cargo.lock at import

- [pulldown-cmark 0.13.6](https://crates.io/crates/pulldown-cmark/0.13.6) for parsing and HTML (LICENSE)
- [pulldown-cmark-escape 0.11.0](https://crates.io/crates/pulldown-cmark-escape/0.11.0) for escaping (LICENSE-ESCAPE)
- [unicase 2.10.0](https://crates.io/crates/unicase/2.10.0) for Unicode folding in reference labels (LICENSE-MIT and LICENSE-APACHE)

Only the scalar library path is included. Flag sets and byte scanning use Blaze packages.
