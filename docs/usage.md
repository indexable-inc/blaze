---
status: current
summary: "Getting started: using blaze on a project, in short."
---
# Using blaze

Not installed yet: [install.md](install.md).

## Use it on your project

```sh
cd my-project
blaze check
```

Keep your package on a Rust edition (2015–2024) if it relies on Rust macros. To opt into the
[Blaze edition](plan/design/edition.md), set `edition = "blaze-2026.11"` under `[package]`.
This and later Blaze editions ban `macro_rules!` and procedural macros. Use
`#[blaze::reflect]` and `inline for` to traverse fields, and a function such as
`comptime fn Partial(comptime T: Type) -> Type`
to generate structs or enums. See [pipes and postfix match](plan/design/edition.md#pipes-and-postfix-match)
for `|>` and `.match` examples and current formatter limits.

There is no daemon: each command is a process that answers and exits, from records kept under
blaze's home (docs/plan/design/bottom.md, "The commands"). No `cargo build` and no rustc run.

- `blaze run` and `blaze test` take `-p` and `--bin` as cargo does: `run` passes what follows
  `--` to your program, and `test` runs and reports the tests. `run` also takes a package
  of GitHub: `blaze run github:BurntSushi/ripgrep -- "text"` searches the folder you are in with the newest ripgrep.
  Your own program may use the network and write to its package and a temporary folder. One of GitHub only reads your
  folder and has no network, unless you add `--grant net`, `--grant fs=ro:PATH` or `--grant fs=rw:PATH` before `--`.
- `blaze check` reports the errors and makes no code.
- `blaze build` writes a JIT-on-call executable; `--release` a standalone PGO-optimized one.

The others: `ci` (the checks with structured reporting), `inspect` (a file, lines or an item
with inline types and docs), `why` (why a file or item was rechecked), `explain` (a diagnostic,
lint or exit code), `clean`, `gc`, `peer`, `toolchain`, `warm-toolchain`, `store publish` (built, off unless
chosen: [remote-cache.md](remote-cache.md)) and `version`. Their source is `crates/blaze-cli-spec/src/blaze_app.rs`.

`blaze help <command>` lists the flags each command takes. A build blaze can't do fails with
the reason and is not handed to cargo. Each is a bug
([#84](https://github.com/indexable-inc/blaze/issues/84), [the plan](no-rustc.md)).

## Evaluate an expression

```sh
blaze eval 'ls("src").where(.size > 10k).sort(-.size)'
blaze eval --grant fs=ro:src 'ls_all().where(.name.ends_with(".rs"))'
```

`blaze eval` evaluates one expression with the `blaze-rows` prelude and prints
the result. The first example lists entries larger than 10,000 bytes, largest
first. The second lists Rust files directly in the granted folder.

By default the command grants read access to the folder where you run it.
Writes and network access are denied by default. One `--grant fs=ro:PATH`
selects a different read root. `ls_all()` lists that root. Paths for `ls` and
`walk` are relative to it and cannot contain `..`.

## Plain `cargo build`

Plain cargo does not build through blaze: `blaze` is the only way in.

## What works and what doesn't yet

- **Platforms.** macOS on Apple silicon and Linux ARM64 first; Linux x86-64 has a release build, and CI runs no test on it.
  Intel Macs and Windows are not supported.
- **One Rust version, the latest nightly.** blaze builds with the dated nightly it pins
  (`pins/toolchain`, bumped by hand) whatever toolchain the project pins. Stable code and
  `#![feature(...)]` code both build; code that needs what that nightly lacks, such as a feature
  it removed, fails with blaze's error (see [install.md](install.md#what-you-need) and
  the pinned toolchain).
- **Correctness.** If a program behaves differently under blaze, that's a bug, and an
  [issue](https://github.com/indexable-inc/blaze/issues) is welcome.

