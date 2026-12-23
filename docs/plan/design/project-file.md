---
status: plan
summary: "Make source discovery agree with name resolution and migrate the repository to project.bl."
date: 2026-12-23
phase: partial
built: [compiler/src/rust/package/project.zig, compiler/src/rust/package/project_file.zig, compiler/src/rust/package/project_lock.zig]
---
# One project file

## Today

The [planner](../../../compiler/src/rust/package/project.zig) follows the first segment of paths and imports.
General conditions, local shadowing and macro expansion can change which packages a program needs.
Make discovery agree with resolution in all three cases. When a local module hides a package,
choose the local module and tell the caller which name won.

## Leaving Cargo.toml

Check each package's targets,
features, build scripts and generated inputs against the existing builds.
Move local entry files to the Blaze layout, resolve name collisions and verify
the resulting graph and lock before removing any Cargo manifests.
