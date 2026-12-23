---
status: current
summary: "Find, run and review Rust tools pinned in the Blazepkgs community catalog."
---
# Blazepkgs

Blazepkgs is the community catalog of Rust command-line tools in the public Blaze repository. Each [catalog entry](../pkgs/) identifies a binary at a specific GitHub commit.

## Run a tool

[Install Blaze](install.md). The native compiler includes a snapshot of the catalog. Inspect a pin before running it.

```sh
blaze pkgs
blaze pkgs ripgrep
blaze run ripgrep -- --version
```

`blaze pkgs` lists the tools in your installed snapshot. Add a name to see the full command with the pinned GitHub commit and binary. `blaze run NAME` runs the pinned binary with the default sandbox. Arguments after `--` go to the program.

A bare name always selects a catalog entry. To run a local directory named `abc`, use `blaze run ./abc` from its parent or `blaze run .` inside it. Use `blaze run -p abc` to select a workspace member by its Cargo package name, even when the directory has a different name.

## Add or update a package

Use [ripgrep](../pkgs/ripgrep/package.json) as a template. Put only `package.json` in `pkgs/NAME/`. The name can contain up to 64 lowercase ASCII letters, digits and hyphens. Start with a letter and use single hyphens between words.

| Field | What to supply |
| --- | --- |
| `repo` | A public GitHub repository such as `BurntSushi/ripgrep`. |
| `commit` | The full commit ID in 40 lowercase hexadecimal characters. |
| `path` | The directory containing the package's `Cargo.toml`, relative to the repository root. Use `""` at the root. |
| `bin` | The Cargo binary name, such as `rg`. |
| `summary` | Use 1 to 120 printable ASCII characters without leading or trailing spaces. |
| `maintainers` | Use `[]` or up to 32 distinct positive numeric GitHub user IDs. Ask each volunteer for consent before listing them as a reviewer. |

1. Check the upstream owner, source and binary at the chosen commit. For an update, review the changes since the previous pin.
2. Run `zig run compiler/catalog.zig` from the Blaze repository root to validate the checkout offline.
3. Smoke-test the unpublished entry in the default sandbox. Use `blaze run github:OWNER/REPO@COMMIT --bin rg -- --version` with the actual commit and binary. Append `/PATH` to the commit for a subdirectory. To run the changed entry by name, rebuild the native compiler first.
4. Open a pull request for the entry. Include the pin, platform, command, result and any changes in ownership or reviewer consent.

## Review a pull request

CI checks the catalog schema. For added or changed entries it checks the public manifest and binary source at the pin without executing the package. A human still needs to review the source, ownership and sandboxed smoke-test evidence.

The `pkg:only` label means the pull request touches just one catalog entry. The `pkg:maintainer` label also requires the author's numeric GitHub ID to appear in that entry on the base commit. Listing a reviewer grants no rights. Neither label triggers an automatic merge.
