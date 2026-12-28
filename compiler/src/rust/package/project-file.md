# One project file

The code is the list of what a package depends on. A file says only what code cannot.

| File | Holds | Needed when |
|---|---|---|
| `project.bl` at the root | name, licence, authors, repository, versions of outside crates, features this project turns on | always |
| `packages/NAME/package.bl` | facts about one package: `limit`, `features`, `default`, `test`, `summary`, `call_grant` and `call_context`; or the pin of a tool outside | it has such a fact |
| `blaze.lock` at the root | one sorted line for each outside crate of any supported platform: name, version, digest | an outside crate is used |

Both `.bl` files hold the fields of one [record](/compiler/design/records.md), as in a call. They are read as data
and never run:

```blaze
name: "blaze",
uses: (
    png: "0.18.2",
    block2: (version: "0.6.2", features: ["std"]),
),
```

The name of the file says which record it is, so no type and no bracket stands around the fields. A record inside of
it is in `( )`, because `{ }` holds code. An omitted field has its default, so there is no `..`.
A `package.bl` that says nothing is an error: delete it.

A package of the project never has a row in the lock. An outside crate keeps its own Cargo.toml.

One lock serves every machine. Wherever in the project it runs, `blaze lock` pins what each supported machine needs to
build the whole project for each supported target: with the default features, with tests, and with tests and all
features. It fetches the crates of all of them.

- If this machine cannot resolve the project for itself, that is an error and the lock stays as it was. So it is
  while a source is missing and cannot be fetched.
- Any other build that has no answer is left out, and a note says which and why: the reason with the crate, then the
  targets, the machines and the kinds of build.
- It asks the registry for newer versions before it leaves out a build that they could help, and also if the lock has a
  version that this machine does not know. If the registry is out of reach, it writes the lock from what is here and
  says so.

A build chooses among the pins alone and demands one for each crate that it uses. A version that is pinned for another
platform and needs a crate that is not pinned for this one is passed over. So each build of the whole project that
`blaze lock` resolved finds its crates in the lock. A package by itself does too, except in a rare case: the resolver
uses one version for two requests if it fits both, and what comes first in the package alone can be another version than
in the project.

A build checks no other configuration, and accepts other well-formed pins, as they can be of another platform.
`blaze lock` takes out those that nothing uses. The lock does not say which platform a pin is for, and that has two
effects where it has several versions of a crate:

- After an edit that needs a new lock, a build can go on to an older pinned version that still fits, and say nothing.
  Run `blaze lock` after each change of what the project or a vendored crate needs.
- A build needs the source of each pinned version that it tries, also if it then uses another.

## Where each Cargo setting went

| Setting | Now |
|---|---|
| members | Derived: a folder with `lib`, `main` or `src/bin/`. Folders `vendor`, `target`, hidden ones and other projects are not searched |
| package and crate name | Derived from the folder. With `name: "blaze"` the folder `json` is `blaze-json`, and code may write `json::` or `blaze_json::` |
| edition | Derived: the ending of a file says its language. `.rs` is Rust 2024, `.bl` is [the one Blaze](/compiler/design/one-blaze.md). `older` in `project.bl` lists the packages in `.bl` whose code is not moved yet |
| dependencies | Derived from paths, `use`, `extern crate` and `#[path]`, under the conditions that hold. See [what names a package](#what-names-a-package) |
| dev and build dependencies | Derived: only named by tests, or by `build.rs` |
| build script | `blaze-2027` refuses `build.rs` and `build.bl` before execution. Rust packages and outside Rust crates keep their sandboxed scripts, including under a Blaze root |
| optional dependencies | Derived: named under a condition that a feature turns on |
| dependencies of one target | Derived from `#[cfg(...)]` |
| proc-macro | Derived from `#[proc_macro]`, `#[proc_macro_derive]` and `#[proc_macro_attribute]` |
| targets | Derived: `src/main` has the name of the folder, `src/bin/X` is `X`, `tests/X` is a test |
| features | `package.bl`. A project turns each on once, for all its programs |
| description | `summary` in `package.bl` |
| version | Default `0.0.0`. The release has the version |
| `[patch]` | Move the crate to `vendor/NAME` |
| profiles, lints, crate-type, doctest, benches, publish, keywords | Dropped. The native compiler never read them |
| license, authors, repository | Once in `project.bl`, never in a package. Code from elsewhere keeps its licence text in its folder |
| `[package.metadata.blaze]` `call-grant`, `call-context` | `call_grant`, `call_context` in `package.bl` |
| `[workspace.metadata.blaze]` | Dropped. The native compiler never read it |
| a renamed dependency | Moved to the source: `extern crate a as b;` |
| `required-features` | Moved to the source: a condition on the code |

## What names a package

The first word of a path does: `json::read()`, `use json::Value`, `::json::Value`, `#[json::row]`. It does
not when the crate declares that name itself, or when it stands in:

- code that its condition or `#[test]` leaves out of this build;
- the body of a `macro_rules!` whose crate declares the name anywhere: it means what it means where the
  macro is used;
- `stringify!` or a macro with `quote` in its name: that is code of another crate.

An error about a cycle shows for each step the first line that names the next package.

Two packages of the same name are an error. A command at the root of a project is about every package.

A Cargo package outside the project can depend by path on a package of the project. It gets what the
project says about that package.

## Where package.bl goes

Away. No package names an edition: there is one Blaze. While packages are being moved to it, `project.bl` ends
with the list of those that are not moved:

```blaze
older: (
    "2024": [
        "own",
    ],
    "2026.11": [
        "view",
    ],
),
```

`"2024"` is the edition of Rust that the code follows. A package that is not in the list is today's Blaze. To move
one, change its code and take its name out in the same commit. Never add a name. When the list is empty, the field
goes from the language. A command at the root counts what is left, and refuses a name that no package has.

What else `package.bl` holds has a better home in the code:

- `summary` is the first line of the doc comment of the package.
- `bin` is a function: [a package is a set of functions to call](/compiler/design/call-any-function.md).
- `features` has no use for our own packages. A build compiles only what is reached, so a feature that only adds
  code changes nothing. One that changes what other code does is a parameter or two functions. Outside crates keep
  theirs in their Cargo.toml.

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
