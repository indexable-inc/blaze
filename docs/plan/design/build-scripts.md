---
status: current
summary: Give a build script read access to a sibling workspace package.
---
# Read another package from a build script

`CARGO_MANIFEST_DIR` names the script's package. Workspace membership and ordinary
dependencies give the script no access to siblings.

If `a/build.rs` reads `../b/Cargo.toml`, add this to `a/Cargo.toml` and keep the
ordinary dependency if `a` also uses `b` at runtime.

```toml
[build-dependencies]
b = { path = "../b" }
```

This builds `b` for the host and [grants reads](../../../compiler/src/rust/host/images.zig)
of its whole directory, including files beyond the manifest.
