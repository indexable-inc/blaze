---
status: plan
summary: "One project.bl names outside crates. Source paths select local packages and blaze.lock pins reached sources."
date: 2026-12-23
phase: partial
built: [compiler/src/rust/package/project.zig, compiler/src/rust/package/project_file.zig, compiler/src/rust/package/project_lock.zig]
---
# One project file

Write `project.bl` at the root. The catalog and project readers accept one data literal.
A final `..` supplies defaults. The default edition is `blaze-2027` and both tables start empty.

```blaze
Project {
    edition: "blaze-2027",
    uses: {
        serde: { version: "1.0.228", features: ["derive"], default_features: false },
        regex: "1.12.2",
    },
    packages: { "blaze-gpu": { features: ["metal"] } },
}
```

## Today

The native planner and the REPL's `project` queries share the reader. A root with both
manifests selects `project.bl` and reports the choice. Cargo projects and outside crates
keep their Cargo manifests. The native CLI has no `new` command.

A folder with `lib.bl` or `main.bl`, directly or in `src/`, names a package. The root
can be a package too. Hidden folders, `target/`, `vendor/` and nested projects are
outside discovery. Write `blaze_gpu::draw()` to reach `blaze-gpu`. Two folders with
the same crate name are an error even if only one is used.

Pass a package folder to select it. At the root Blaze selects the root package if
present, otherwise the programs, otherwise all libraries. It follows the first
segment of paths and imports through source modules. The scan understands simple
`cfg(test)` and `cfg(not(test))` conditions. General conditions, local shadowing and
macro expansion can still change which names a program uses.

## Updating outside crates

After editing `uses` or changing which crates the code reaches, run `blaze lock`
at the root and commit `blaze.lock`. The command resolves the selected programs or
libraries and their tests. A member build can use a subset of those rows.
`blaze lock DIR` writes the selection for DIR to the same project lock.

- Pin a crates.io version exactly. For a range Blaze looks for a matching suggestion
  in local sources. A vendored name gets its candidates from `vendor/NAME` or
  `vendor/NAME-VERSION`. The resolver can use an adjacent Cargo.lock.
- Pin GitHub with `"github:OWNER/REPO@COMMIT"` and all 40 lowercase hex digits.
  The package must be at the checkout root. A supplied `vendor/NAME-COMMIT`
  is trusted to come from that commit.
- Locking tries local sources first. Missing registry entries, archives and pinned
  checkouts can be fetched by the native fetchers. Builds stay offline and never
  rewrite the lock. They report the command to run when pins or bytes disagree.

Each sorted row contains a name, version or GitHub pin, and BLAKE3 digest. The
digest covers sorted relative file paths and their contents. Links are rejected.
An empty dependency set needs no lock file. End-to-end builds, fetching and the
new tests still need verification.

## Leaving Cargo.toml

Keep this repository's manifests while the older compiler builds `crates/` or
runs scripts that depend on the workspace. First move those builds, scripts,
release jobs and CI to the native compiler. Check each package's targets,
features, build scripts and generated inputs against the existing builds.
Move local entry files to the Blaze layout, resolve name collisions and verify
the resulting graph and lock before removing any Cargo manifests.
