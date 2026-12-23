---
name: blazepkgs
description: Find or run a pinned Rust tool with blaze pkgs or blaze run NAME, add or update packages/NAME/package.bl, review a Blazepkgs pull request, or change how blaze run chooses a program.
---

# Blazepkgs

[Guide and schema](../../../docs/blazepkgs.md).

- Before you run a tool, inspect its repository, pin, package directory and binary: `blaze pkgs` lists the snapshot built into the native compiler, `blaze pkgs NAME` shows one entry.
- `blaze run NAME -- ARGS...` takes a catalog entry only. For a local directory use `blaze run ./abc`, or `blaze run .` inside it. For a workspace member by name use `blaze run -p abc`. A fetched tool needs explicit [grants](../../../docs/blazepkgs.md#grant-access) before `--`. Give the narrowest path you are allowed to. When access is denied, report it: never widen a grant or save one without permission.
- Write one named `Package { source: "...", summary: "...", .. }` literal in `packages/NAME/package.bl`. It is data, not code. With `..` and no `bin`, the binary is `NAME`.
- Verify the public upstream owner, commit, manifest and binary source. On an update compare the pins. Get consent before you add a volunteer to the sibling `maintainers` file, one numeric GitHub ID per line.
- Validate from the checkout root with `zig run compiler/catalog.zig`. To try an unpublished entry use `blaze run github:OWNER/REPO@COMMIT --bin BIN -- --version` (append `/PATH` to the commit for a subdirectory), or rebuild the native compiler.
- Put the sandboxed smoke command, platform, result and exact pin in the PR. Review source and ownership separately from metadata.
- `pkg:maintainer` needs a change to just one `package.bl` and the author's ID in that package's `maintainers` on the base commit. `pkg:only` and `pkg:maintainer` are for triage. Neither allows access or a merge.
- After a change to how a command chooses a program, test it end to end: give the competing inputs the same name and different outputs, then check which one ran.
