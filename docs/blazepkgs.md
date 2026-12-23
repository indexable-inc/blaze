---
status: current
summary: "Find, run and review Rust tools pinned in the Blazepkgs community catalog."
---
# Blazepkgs

Blazepkgs is the community catalog of Rust command-line tools in the public Blaze repository. Each [catalog entry](../packages/) identifies a binary at a specific GitHub commit.

## Run a tool

[Install Blaze](install.md), in a release newer than `0.20261222.2`. It includes a snapshot of the catalog. Inspect a pin before running it.

```sh
blaze pkgs
blaze pkgs ripgrep
blaze run ripgrep -- --version
```

`blaze pkgs` lists the tools in your installed snapshot. Add a name to see the full command with the pinned GitHub commit and binary. `blaze run NAME` runs the pinned binary with the default sandbox. Arguments after `--` go to the program.

A bare name always selects a catalog entry. To run a local directory named `abc`, use `blaze run ./abc` from its parent or `blaze run .` inside it. Use `blaze run -p abc` to select a workspace member by its Cargo package name, even when the directory has a different name.

## Grant access

Catalog and direct GitHub runs start with closed input, no inherited environment, no network and no access to your working files or the fetched source tree by default. The program gets its arguments, stdout, stderr, its executable, system runtime resources and a private temporary directory in `TMPDIR`. OS metadata may remain visible. Unless you grant the working directory, the program starts in a private directory with links to granted descendants at their canonical relative paths. Use absolute paths for files outside that tree. Fetching and building happen separately before this runtime policy applies.

Give the smallest grant before `--`. Repeat it for additional permissions.

```sh
blaze run ripgrep --grant fs=ro:src -- needle src
printf 'needle\n' | blaze run ripgrep --grant stdin -- needle -
```

`fs=ro:PATH` reads an existing file or directory. `fs=rw:PATH` also allows writes. Blaze rejects writable roots overlapping `~/.blaze`. `net` enables network access. `env=NAME` passes one variable of your environment. Program arguments after `--` never grant access.

For repeated use, create `~/.blaze/grants.bl` yourself. Copy the source and binary from `blaze pkgs ripgrep`. Use one literal per grant, with absolute paths and no escapes.

```blaze
[
    Grant {
        package: "ripgrep",
        source: "github:BurntSushi/ripgrep@4649aa9700619f94cf9c66876e9549d83420e16c",
        bin: "rg",
        allow: "fs=ro:/absolute/path/to/src",
    },
]
```

Only `blaze run ripgrep --use-grants -- needle /absolute/path/to/src` opts into the matching records. A missing file, invalid rule or changed pin without a matching grant stops the run. Saved grants cannot be combined with inline grants. Blaze never loads project grants. Keep this file outside writable project trees.

For an agent, have the host choose the package and grant flags, then put agent arguments after `--`. An agent with unrestricted shell access can grant itself permissions or run other commands. Local projects retain their own defaults.

### Limit a library

`blaze run . --caps parser=none --caps dates=clock` asks the compiler to reject a linked function in package `parser` that may use a host service, and lets `dates` use only the clock. Use the Cargo package name, even for a renamed dependency. One limit covers all linked versions. A limit never adds runtime permissions.

`blaze run . --caps-default none --caps dates=clock` applies a ceiling to every linked Rust dependency, including transitive and local path dependencies. Here only `dates` may use the clock. An explicit `--caps` replaces the default for that name in either order. The default excludes the selected binary’s own package, including its library. Use its package name to limit it too. Without a default, only listed packages are checked.

The supported list is `none` or a comma-separated subset of `files,network,clock,environment,process,random`. Blaze follows calls from compiled Rust instances across editions, including calls into other packages. It rejects unmatched names, unknown effects in the selected package, and builds that link custom native libraries. An operation on a file descriptor may count as both files and network.

This check covers the compiler’s model of host calls. It trusts the mapping from external symbols to effects and cannot isolate arbitrary unsafe code sharing a process. It does not cover build scripts or macros. Keep the process sandbox enabled.

## Add or update a package

Create `packages/NAME/package.bl` with a single named Blaze literal. The catalog reads it as data and executes no code. Here is [ripgrep](../packages/ripgrep/package.bl).

```blaze
Package {
    source: "github:BurntSushi/ripgrep@4649aa9700619f94cf9c66876e9549d83420e16c",
    bin: "rg",
    summary: "Search files recursively, respecting ignore rules.",
    ..
}
```

- Start `NAME` with a lowercase letter. Use up to 64 lowercase ASCII letters, digits and single hyphens between words.
- Pin a public GitHub repository to a full 40-character lowercase commit ID. Append `/PATH` for a package in a subdirectory.
- If the binary matches the folder name, omit `bin` and keep `..` to use that default. Write a summary of 1 to 120 printable ASCII characters without surrounding spaces.
- To list volunteer reviewers, ask for consent first. Put one numeric GitHub user ID per line in the optional sibling file `packages/NAME/maintainers`.

1. Check the upstream owner, source and binary at the chosen commit. For an update, review the changes since the previous pin.
2. Run `zig run compiler/catalog.zig` from the Blaze repository root to validate the checkout offline.
3. Smoke-test the unpublished entry in the default sandbox. Use `blaze run github:OWNER/REPO@COMMIT --bin rg -- --version` with the actual commit and binary. Append `/PATH` to the commit for a subdirectory. To run the changed entry by name, rebuild the native compiler first.
4. Open a pull request for the entry. Include the pin, platform, command, result and any changes in ownership or reviewer consent.

## Review a pull request

CI checks the catalog schema. For added or changed entries it checks the public manifest and binary source at the pin without executing the package. A human still needs to review the source, ownership and sandboxed smoke-test evidence.

The `pkg:only` label identifies a change to one catalog entry. For `pkg:maintainer`, the pull request must change only that entry's `package.bl` and the author's ID must already appear in `maintainers` on the base commit. Neither listing nor label grants access or triggers a merge.
