---
status: current
summary: "Find, run and review Rust tools pinned in the Blazepkgs community catalog."
---
# Blazepkgs

Blazepkgs is the community catalog of Rust command-line tools in the public Blaze repository. Each [catalog entry](../pkgs/) identifies a binary at a specific GitHub commit.

## Run a tool

[Install Blaze](install.md), in a release newer than `0.20261222.2`. It includes a snapshot of the catalog. Inspect a pin before running it.

```sh
blaze pkgs
blaze pkgs ripgrep
blaze run ripgrep -- --version
```

`blaze pkgs` lists the tools in your installed snapshot. Add a name to see the full command with the pinned GitHub commit and binary. `blaze run NAME` runs the pinned binary with the default sandbox. Arguments after `--` go to the program.

A bare name always selects a catalog entry. To run a local directory named `abc`, use `blaze run ./abc` from its parent or `blaze run .` inside it. Use `blaze run -p abc` to select a workspace member by its Cargo package name, even when the directory has a different name.

## Add or update a package

Create `pkgs/NAME/package.bl` with a single named Blaze literal. The catalog reads it as data and executes no code. Here is [ripgrep](../pkgs/ripgrep/package.bl).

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
- To list volunteer reviewers, ask for consent first. Put one numeric GitHub user ID per line in the optional sibling file `pkgs/NAME/maintainers`.

1. Check the upstream owner, source and binary at the chosen commit. For an update, review the changes since the previous pin.
2. Run `zig run compiler/catalog.zig` from the Blaze repository root to validate the checkout offline.
3. Smoke-test the unpublished entry in the default sandbox. Use `blaze run github:OWNER/REPO@COMMIT --bin rg -- --version` with the actual commit and binary. Append `/PATH` to the commit for a subdirectory. To run the changed entry by name, rebuild the native compiler first.
4. Open a pull request for the entry. Include the pin, platform, command, result and any changes in ownership or reviewer consent.

## Review a pull request

CI checks the catalog schema. For added or changed entries it checks the public manifest and binary source at the pin without executing the package. A human still needs to review the source, ownership and sandboxed smoke-test evidence.

The `pkg:only` label identifies a change to one catalog entry. For `pkg:maintainer`, the pull request must change only that entry's `package.bl` and the author's ID must already appear in `maintainers` on the base commit. Neither listing nor label grants access or triggers a merge.
