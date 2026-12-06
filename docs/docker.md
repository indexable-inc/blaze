---
status: current
summary: "Running blaze in Docker: minimal seccomp profile for io_uring, Landlock, and the Linux test sandbox, multi-stage BuildKit Dockerfile, and persistent cache layout."
---
# Running blaze in Docker

blaze can build standalone Rust executables inside multi-stage Docker builds with a persistent
incremental BuildKit cache and a minimal runtime image containing only your binary.

## Minimal seccomp profile

Docker's default seccomp profile blocks three syscall families that blaze relies on under Linux:

- **`io_uring`** (`io_uring_setup`, `io_uring_enter`, `io_uring_register`): used by blaze's async
  I/O engine (`crates/blaze-sys/src/linux/probe.rs`). Under Docker's default profile, `io_uring_setup`
  fails with `EPERM`.
- **Landlock** (`landlock_create_ruleset`, `landlock_add_rule`, `landlock_restrict_self`): used
  together with seccomp (`crates/blaze-sys/src/linux/confine.rs`) to confine build scripts and proc
  macros without root privileges or user namespaces.
- **Test sandbox namespaces & mount API** (`unshare`, `mount`, `open_tree`, `move_mount`,
  `mount_setattr`, `pivot_root`, `umount2`): used by `blaze test`'s Linux test sandbox
  (`crates/blaze-sys/src/linux/confine.rs`) to enter unprivileged user/net/IPC/mount namespaces,
  isolate `/` read-only, mask host runtime directories, and mount `CARGO_BIN_EXE_*` test binaries
  read-only. `clone` retains Docker's `CLONE_NEW*` mask.

Rather than disabling seccomp completely (`--security-opt seccomp=unconfined`) or running
`--privileged`, pass the minimal profile at `examples/docker/seccomp-blaze.json`. It starts from
Docker's default allowlist for Linux x86-64 and ARM64 and adds only those 13 syscalls:

```sh
docker run --rm \
  --security-opt seccomp=examples/docker/seccomp-blaze.json \
  -v blaze-home:/root/.blaze \
  -v "$PWD:/src" \
  -w /src \
  debian:bookworm-slim \
  blaze check
```

In a GitHub Actions `container:` job, pass the same profile path in `options:`:

```yaml
container:
  image: debian:bookworm-slim
  options: --security-opt seccomp=examples/docker/seccomp-blaze.json
```

If your Docker daemon or BuildKit worker does not permit a custom per-build seccomp profile, you can
configure `seccomp-blaze.json` as the daemon's `seccomp-profile` in `/etc/docker/daemon.json`, or
fall back to `--security-opt seccomp=unconfined` where a managed runner requires it (see
[install.md](install.md#what-you-need)).

## Multi-stage BuildKit build

`examples/docker/Dockerfile` shows a reproducible multi-stage build:

1. **Builder stage (`debian:bookworm-slim`)** — Debian 12 provides glibc 2.36 (above blaze's
   glibc 2.34 floor), `ca-certificates` for fetching crates, and `gcc` + `libc6-dev` for linking.
   Alpine and other musl images are not supported ([install.md](install.md#what-you-need)).
2. **Separate install prefix (`/opt/blaze`) from cache mount (`/root/.blaze`)** — Installing a
   pinned release with `BLAZE_HOME=/opt/blaze` keeps `blaze`, sibling binaries, and the bundled
   pinned toolchain shelf (`/opt/blaze/toolchain`) in the builder image layer so that mounting
   `--mount=type=cache,id=blaze-home,target=/root/.blaze` never shadows them.
3. **Persistent incremental cache (`BLAZE_HOME=/root/.blaze`)** — Each `blaze build` seeds the
   content-addressed toolchain files into `/root/.blaze/toolchain` (idempotent, no overwrites) and
   reuses the content-addressed store under `/root/.blaze` across `docker build` invocations.
   Editing one Rust function reuses unchanged records from the cache mount.
4. **Standalone executable export (`blaze build --aot-experimental -o /out/app`)** — Default
   `blaze build` (`--jit`) emits a slot-based JIT launcher that reads records from `BLAZE_HOME`.
   For a minimal container that ships neither blaze nor its store, pass `--aot-experimental` (and
   optionally `--opt-all` to optimize all functions with Optimizer instead of hot/PGO paths only) and
   `-o /out/app` (`crates/blaze-cli-spec/src/blaze_app.rs`).
5. **Minimal runtime stage (`gcr.io/distroless/cc-debian12:nonroot`)** — Copies only `/out/app`
   into a non-root distroless image with glibc and `libgcc_s` (no shell, no blaze, no toolchain).
   Bare `FROM scratch` is only suitable for fully static binaries without a glibc link dependency.

```sh
docker buildx build \
  -f examples/docker/Dockerfile \
  --build-arg BLAZE_VERSION=0.2 \
  --build-arg APP_PACKAGE=server \
  --build-arg APP_BIN=server \
  -t my-service:latest .
```

## Platform notes

- **Linux ARM64 (`aarch64-unknown-linux-gnu`)** is the primary Linux target for standalone
  `--aot-experimental` export (`crates/blaze-cli/src/build/mod.rs`).
- **Linux x86-64 (`x86_64-unknown-linux-gnu`)** is supported by the installer and default `check` /
  `run` / `test` commands; check [usage.md](usage.md#what-works-and-what-doesnt-yet) for current
  platform status.
- **Disk space**: reserve at least 3 GiB of free space for the BuildKit cache volume on a first cold
  build so the toolchain shelf, fetched crates, and compiled records have room.

See also: [install.md](install.md), [usage.md](usage.md), [toolchain.md](toolchain.md).
