---
status: current
summary: "Running blaze in Docker: minimal seccomp profile for io_uring, Landlock, and the Linux test sandbox, multi-stage BuildKit Dockerfile, and persistent cache layout."
---
# Running blaze in Docker

To run blaze in a container, pass the seccomp profile below. To ship a service, build it in one stage and copy only
the executable into the last ([example](#multi-stage-buildkit-build)).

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
Docker's default allowlist for Linux x86-64 and ARM64 and adds only those 13 syscalls. The image must have
blaze in it: `debian:bookworm-slim` below stands for yours.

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

`examples/docker/Dockerfile` builds one service in stages. It uses the standalone export of the
[older compiler](release.md#what-an-archive-holds), so it needs Linux ARM64. The compiler for x86-64 has no
`--aot-experimental`: there, use `blaze build --bin NAME -o /out/app`, which writes a standalone executable by default.

1. **Install stage (`debian:bookworm-slim`)**: Debian 12 has glibc 2.36, above blaze's floor of 2.34. The stage adds
   `ca-certificates` to fetch crates and `gcc` with `libc6-dev`, and installs a pinned release with `BLAZE_HOME=/opt/blaze`.
   Alpine and other musl images are not supported ([install.md](install.md#what-you-need)).
2. **Build stage**: mounts a BuildKit cache at `/opt/blaze/store`, one for each architecture and release, so an edit to one
   function reuses the unchanged records of the last `docker build`. It runs
   `blaze build --aot-experimental -p PACKAGE --bin BIN -o /out/app`. Add `--opt-all` to optimize every function and not
   only the hot ones.
3. **Runtime stage (`gcr.io/distroless/cc-debian12:nonroot`)**: holds only `/out/app`, glibc and `libgcc_s`. It has no
   shell, no blaze and no toolchain. `FROM scratch` works only for a static binary that needs no glibc.

```sh
docker buildx build \
  -f examples/docker/Dockerfile \
  --build-arg BLAZE_VERSION=0.20261222.2 \
  --build-arg APP_PACKAGE=server \
  --build-arg APP_BIN=server \
  -t my-service:latest .
```

## Platform notes

- **Linux ARM64 and x86-64** both run `check`, `run`, `test` and `build`
  ([what works](usage.md#what-works-and-what-doesnt-yet)). Only ARM64 has the older compiler.
- **Disk space**: reserve at least 3 GiB of free space for the BuildKit cache volume on a first cold
  build so the toolchain shelf, fetched crates, and compiled records have room.

See also: [install.md](install.md), [usage.md](usage.md), [toolchain.md](toolchain.md).
