---
name: blazepkgs
description: Find or run a pinned Rust tool with blaze pkgs or blaze run NAME, add or update pkgs/NAME/package.bl, or review a Blazepkgs pull request.
---

# Blazepkgs

- [Guide and schema](../../../docs/blazepkgs.md). Use `blaze pkgs` then `blaze pkgs NAME` to inspect the native compiler’s built-in snapshot. Inspect the repository, pin, package directory and binary before running.
- `blaze run NAME -- ARGS...` selects a catalog entry only. Use `blaze run ./abc` for a local directory or `blaze run .` inside it. Workspace member by name → `blaze run -p abc`. Fetched tools need explicit [grants](../../../docs/blazepkgs.md#grant-access) before `--`. Use the narrowest authorized path. Never widen on failure or opt into saved grants without authorization.
- Write one named `Package { source: "...", summary: "...", .. }` literal in `pkgs/NAME/package.bl`. Treat it as data. With `..`, omitting `bin` selects `NAME`.
- Verify the public upstream owner, commit, manifest and binary source. Compare pins on updates. Get consent before adding a volunteer to the sibling `maintainers` file, one numeric GitHub ID per line.
- From the Blaze checkout root run `zig run compiler/catalog.zig`. To preview an unpublished entry use `blaze run github:OWNER/REPO@COMMIT --bin BIN -- --version` (append `/PATH` to the commit for a subdirectory), or rebuild the native compiler.
- Record the sandboxed smoke command, platform, result and exact pin in the PR evidence. Keep source and ownership review separate from metadata checks.
- `pkg:maintainer` requires a change to just one `package.bl` and the author's ID in that package's `maintainers` on the base commit. Both `pkg:only` and `pkg:maintainer` are for triage. Neither authorizes access or a merge.
