---
status: plan
phase: unstarted
summary: "Match rustdoc verdicts and source locations while rebuilding and running each example independently."
date: 2026-11-02
---
# Doctests without rustdoc

Use the pinned rustdoc as the oracle for discovery and verdicts. Run examples by
default with library tests. Give each example its own crate, executable and process,
even in edition 2024. Sharing a crate can change the meaning of inner attributes
and link-time definitions. Isolation also lets one example change without rebuilding
the rest.

## The rules, ported from rustdoc

| rule | rustdoc |
|---|---|
| which items are walked: the crate, modules, functions, ADTs with variants and fields, consts, statics, type aliases, traits and their items, impls and their items, macros, `use` and `extern crate` items, extern blocks | `doctest/rust.rs` `HirCollector` |
| test names: `{file} - {item path} (line {n})`, the file relative to the package, the path with no spaces | `doctest.rs` `ScrapedDocTest::new` |
| the line: the code block's opening fence, in the file the doc is written in | `doctest/rust.rs` `get_doctest_line` |
| code blocks: fenced and indented, Rust unless the info string names another language | `html/markdown.rs` `find_codes` |
| attributes: `ignore`, `ignore-<target>`, `no_run`, `should_panic`, `compile_fail`, error codes `E0xxx`, `edition20xx`, `test_harness`, `standalone_crate`, `rust`, unknown words (the tag iterator: `{.class}` and `{class=..}` blocks, `(comments)`, quoted strings, separators ` `, `,` and tab; an `ignore-x` turns a plain `ignore` off; `E` and four digits only; an unknown edition is none) | `html/markdown.rs` `LangString::parse`, `TagIterator` |
| hidden lines: `# x` is code, `##` is `#`, a lone `#` is an empty line | `html/markdown.rs` `map_line` |
| `#![doc(test(attr(..)))]` and `#![doc(test(no_crate_inject))]` | `doctest.rs` `scrape_test_config` |
| the example's inner attributes (lints to the module, the rest to the crate), its `extern crate`s and the text between, `fn main` found among items or written by a macro (a macro call statement only in braces or with its `;`, rustc's `StmtKind::MacCall`; one in parentheses with no `;` is an expression), a lone `;` kept with the rest, anything but items means no main of its own, a parse error compiles it as written | `doctest/make.rs` `parse_source`, `check_item`, `DocTestBuilder` |
| the program: `#![allow(unused)]` or the crate's test attributes, the example's crate attributes, module attributes and crates, an injected `extern crate r#lib` when the text names the library and has none, a `fn main` wrapping `_doctest_main_{id}` (returning a `Result` when the example ends with `(())`) unless the example has one, uses `test_harness` or is `no_std` | `doctest/make.rs` `generate_unique_doctest` |
| the program's id: the file with every non-alphanumeric as `_`, the line, the example's number at that line | `doctest.rs` `generate_test_id` |
| edition: the example's `edition20xx`, else the library's | `doctest.rs` `run_test` |
| ignore for a target: `ignore-x` matches when the target triple contains `x` | `doctest/runner.rs` `add_test` |
| line offset: the lines the program says it adds before the example's (its `extern crate` counted as one line though it writes two), which rustc is told to move the example's lines by | `doctest/make.rs` `generate_unique_doctest`, `doctest.rs` `UNSTABLE_RUSTDOC_TEST_LINE` |
| verdicts: `compile_fail` passes when refused with each error code (`error[E..]` in the errors), any other fails when refused ("Couldn't compile the test."), `no_run` passes once built, `should_panic` passes on any failing exit, any other on success; rustdoc's words for each | `doctest.rs` `run_test`, `TestFailure` |

## How it runs (the design)

1. **Discovery.** A library's examples are read from its doc comments once its names and
   expansions are done (`#[doc = ..]` attributes included), per module; the list is a record keyed by the library's docs and its test attributes, so
   adding, removing or editing an example adds, removes or rebuilds that example's unit only.
2. **Each example's crate.** A crate whose root is the example's written program, with the
   edition of the program, the library's cfgs (its features) but neither `doc` nor `doctest`
   (rustdoc sets those only to collect), and the library and its dev-dependencies as
   dependencies. A `test_harness` example is built as rustdoc's `--test` builds it: a test crate
   with `cfg(test)` and libtest's harness, so its `#[test]`s run under its own harness and it
   needs no `main`. Its key covers the program's source, the library and its flags
   (`keys-cover-every-input`); an edit of one example's doc text leaves every other example's
   key as it was.
3. **Build and run.** The crate is built as a test program is and run in its own process by the
   test runner, sandboxed like tests. The runner reports it under the libtest name rustdoc gives
   it, and judges it as rustdoc does: `ignore` is reported ignored and not built, `no_run` is
   built and not run, `should_panic` passes on a failing exit, `compile_fail` passes only
   when the build fails, and with error codes only when each code is among the errors.
4. **Lines.** A panic or diagnostic in the program is reported at the doc's line, in the
   documented file, as rustdoc has rustc report it (`UNSTABLE_RUSTDOC_TEST_LINE` and
   `UNSTABLE_RUSTDOC_TEST_PATH`), with no remapping: the written program puts each line of the
   example's rest on the line rustdoc shows it at (what rustdoc adds is joined onto as few lines
   as it fits, then padded with newlines). One known difference: `line!()` in an example gives
   the shown line, where rustdoc's gives the program's own.

## Open

1. Extraction details: items under `#[cfg(doctest)]` (rustdoc builds the library with
   `cfg(doctest)` when collecting), docs from `#[doc = include_str!(..)]` (the line is the fence
   line in the included file), `#[doc(hidden)]` items (rustdoc still tests them), re-exports
   (rustdoc tests an item where it is defined, once), `#[doc(test(attr))]` on modules and items
   read down each example's path, and items whose `#[target_feature]`s the target lacks
   (skipped with what is inside them).
2. The outcome comparison on crates with many doctests (`smallvec`, `itertools`,
   `regex-syntax`), each example's outcome against `cargo test --doc` at the pinned nightly.
