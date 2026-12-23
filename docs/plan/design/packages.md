---
status: plan
summary: "Every package has one folder in packages/. Code names a package to use it, and bstd is split until nothing is left."
date: 2026-12-23
phase: partial
built: [packages/bstd, compiler/catalog.zig]
---
# Packages

The repository is Blaze and its packages in one tree, as if Nix and nixpkgs were one repository.

## Write or adopt, never depend

Blaze is self-contained. For every crates.io dependency, including tests, take the first option that fits.
1. Remove it if nothing needs it.
2. Use an existing package and add what it lacks.
3. Write the small part we need as a tested Blaze package in `packages/NAME`.
4. Adopt larger work in `packages/NAME` with its licence and origin. Keep only what we use and maintain it here.

## One folder, two kinds

`packages/NAME/` holds source, or a `package.bl` that pins a program elsewhere at a commit
([Blazepkgs](../../blazepkgs.md)). One name space covers both, so a name means one thing.
A folder is flat: `packages/json`, not `packages/data/json`. `packages/harness` is the exception.

## How a program uses one

Name it: `json::parse(text)`. The path is the dependency ([project files](project-file.md)). A program
writes no list of packages of this tree. `project.bl` lists only what comes from outside.
The compiler reads only the packages that the code reaches, so a large tree costs a small program nothing.

An embedded list in each manifest was the other choice. It says what the code says already, and it goes stale.

## No bstd

`bstd` is one crate of 188 modules, most of them unrelated: `yaml`, `gpu`, `jwt`, `block_fs`. Each
program that wants one takes the name space of all. It ends as nothing: `bstd::yaml` becomes `yaml`.

1. New code goes into a package of its own.
2. Move one module at a time out of `packages/bstd/src` into `packages/NAME`. Leave `pub use blaze_NAME as NAME;`
   behind, so callers stay as they are. A module that uses `crate::` items of others moves after them.
3. When a module has its package, change its callers to the package and delete the re-export.
4. What every program needs (`print`, `Text`, `assert`, `Vec`) stays in the prelude, which belongs to the edition.
5. Delete `packages/bstd` when it holds no line.

Still open: a package named like a local module. The local name must win, and the compiler must say so.
Today the reader takes the first segment without that rule.

## Names

A folder has no `blaze-` prefix. The crate in it still has, because `Cargo.toml` names must not
collide with crates.io. The prefix goes from the source when `Cargo.toml` goes.
