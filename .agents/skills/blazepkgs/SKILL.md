---
name: blazepkgs
description: Find or run a pinned Rust tool with blaze pkgs or blaze run NAME, add or update pkgs/NAME/package.json, or review a Blazepkgs pull request.
---

# Blazepkgs

- [Guide and schema](../../../docs/blazepkgs.md). Use `blaze pkgs` then `blaze pkgs NAME` to inspect the native compiler’s built-in snapshot. Inspect the repository, pin, package directory and binary before running.
- `blaze run NAME -- ARGS...` selects a catalog entry only. Use `blaze run ./abc` for a local directory or `blaze run .` inside it. Workspace member by name → `blaze run -p abc`. Keep the default sandbox. Report denied access or an unverified run.
- For a contribution, check the public upstream owner, commit, manifest and binary source. Compare the old and new pins on updates. Edit only the entry for a single-package PR. Require consent before adding a volunteer's numeric GitHub ID.
- From the Blaze checkout root run `zig run compiler/catalog.zig`. To preview an unpublished entry use `blaze run github:OWNER/REPO@COMMIT --bin BIN -- --version` (append `/PATH` to the commit for a subdirectory), or rebuild the native compiler.
- Record the sandboxed smoke command, platform, result and exact pin in the PR evidence. Keep source and ownership review separate from metadata checks.
- For review, compare the author's ID to the entry on the PR base. Treat `pkg:only` and `pkg:maintainer` as triage only. Neither grants access or authorizes a merge.
