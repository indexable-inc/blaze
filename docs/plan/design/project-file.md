---
status: plan
summary: "What project.bl, package.bl and blaze.lock hold, and how a Cargo workspace moves to them."
date: 2026-12-23
phase: partial
built: [compiler/src/rust/package/project.zig, compiler/src/rust/package/package_file.zig, compiler/src/rust/package/from_cargo.zig]
---
# One project file

The code is the list of what a package depends on. A file says only what code cannot.

| File | Holds | Needed when |
|---|---|---|
| `project.bl` at the root | name, default edition, versions of outside crates, features this project turns on | always |
| `packages/NAME/package.bl` | facts about one package: `edition`, `features`, `default`, `test`, `summary`; or the pin of a tool outside | it has such a fact |
| `blaze.lock` at the root | one sorted line for each outside crate: name, version, digest | an outside crate is used |

A package of the project never has a row in the lock. An outside crate keeps its own Cargo.toml.

## Where each Cargo setting went

| Setting | Now |
|---|---|
| members | Derived: a folder with `lib`, `main` or `src/bin/`. Folders `vendor`, `target`, hidden ones and other projects are not searched |
| package and crate name | Derived from the folder. With `name: "blaze"` the folder `json` is `blaze-json`, and code may write `json::` or `blaze_json::` |
| edition | Derived: `.rs` is Rust 2024, `.bl` is blaze-2027. `package.bl` names an exception |
| dependencies | Derived from paths, `use`, `extern crate` and `#[path]`, under the conditions that hold |
| dev and build dependencies | Derived: only named by tests, or by `build.rs` |
| optional dependencies | Derived: named under a condition that a feature turns on |
| dependencies of one target | Derived from `#[cfg(...)]` |
| proc-macro | Derived from `#[proc_macro]`, `#[proc_macro_derive]` and `#[proc_macro_attribute]` |
| targets | Derived: `src/main` has the name of the folder, `src/bin/X` is `X`, `tests/X` is a test |
| features | `package.bl`. A project turns each on once, for all its programs |
| description | `summary` in `package.bl` |
| version | Default `0.0.0`. The release has the version |
| `[patch]` | Move the crate to `vendor/NAME` |
| profiles, lints, crate-type, doctest, benches, publish, license, authors | Dropped. The native compiler never read them |
| a renamed dependency | Moved to the source: `extern crate a as b;` |
| `required-features` | Moved to the source: a condition on the code |

Two packages of the same name are an error. A command at the root of a project is about every package.

## Leaving Cargo

1. `blaze from-cargo` writes `project.bl` and each `package.bl` that has something to say. It keeps
   the versions in Cargo.lock and prints what a person must move or rename. It deletes nothing.
2. `blaze from-cargo --compare` plans every package from both and prints each difference in crates,
   editions, features, dependencies and outside versions.
3. Delete the manifests when nothing differs that you did not mean.

Features can differ on purpose: Cargo turns them on for each build, a project once.

## Not built

- Names that come out of a macro's expansion are not followed. When a local module hides a package,
  the module wins and nothing says so.
- A pin cannot carry `edition` or features yet.
- A project outside this repository cannot name the packages here by one pin. The release of Blaze
  that it builds with should fix them all. `.blaze-toolchain` and `blaze.toml` pin a generation of
  tools for `blaze env` only, and the planner reads neither. Missing: the release in `project.bl`,
  a check that the running compiler is that release, and a provider that resolves the names of our
  packages to the sources of that release.
