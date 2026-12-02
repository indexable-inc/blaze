---
status: current
summary: Installing blaze: the install script, the release channels and what gets installed.
---
# Installing blaze

```sh
curl -fsSL https://ix.dev/blaze | sh
```

Then, in a project of yours:

```sh
blaze run
```

blaze builds all of it itself: no cargo or rustc runs. Change a function and run `blaze run`
again: it builds only what the edit changed, from the records the last run kept. What to do next: [usage.md](usage.md).

## What you need

- **macOS on Apple silicon, or Linux on x86-64 or ARM64.** Windows is out of scope for now,
  and the installer refuses it. Intel Macs are not supported.
- **On Linux, glibc 2.34 or newer**: RHEL 9, Debian 12, Ubuntu 22.04 and anything newer. Each
  is checked by installing there in a container with no Rust. Alpine and other musl systems are
  not supported; the installer says so.
- **A C compiler for linking**: `gcc` (or `cc`) on Linux, Apple's command line tools on macOS
  (`xcode-select --install`). The installer says so when it is missing.
- **User namespaces or Landlock.** Pure-Rust proc macros and build scripts are compiled by blaze
  to native host modules with zero-`unsafe` safe-Rust instrumented `std` (`blaze-comptime-sys`);
  code requiring `unsafe` or native tools is confined via an explicit allowlist and Linux
  namespaces ([build-scripts.md](plan/design/build-scripts.md)), or, where a
  user may not make them (Ubuntu 23.10 on), confined with Landlock (Linux 5.13 on), or blaze's
  micro-VM.
  Where neither can be had, as in a container whose seccomp profile refuses both: run the
  container with `--security-opt seccomp=unconfined` (`options: --security-opt
  seccomp=unconfined` for a GitHub Actions `container:` job). The error says so when it can
  tell it runs in a container.

- **On Linux, a file system that can share blocks (reflinks) for `~/.cache/blaze`** if your
  release still places std's outputs with `FICLONE` (the canary v0.20261105.x does): XFS with
  `reflink=1`, btrfs. ext4 and tmpfs fail with "cannot share blocks ... blaze does not copy
  instead". If your home is on ext4, an XFS loopback image is an optional fix, see
  [An XFS loopback for the cache](#an-xfs-loopback-for-the-cache).
- **On Linux, enough inotify watches for your tree.** blaze watches the checkout; a large one
  (a workspace with a big vendored tree) can pass the default `fs.inotify.max_user_watches`
  (65536 on Ubuntu) and fail with "the watch of the checkout ended: No space left on device".
  Raise it: `sudo sysctl fs.inotify.max_user_watches=1048576` (put it in `/etc/sysctl.d/` to keep it).

You do not need Rust or rustup. blaze is its own Rust toolchain ([toolchain.md](toolchain.md)):
`blaze-2026-10-27` today, the nightly of that date (`rustc 1.101.0-nightly (16d1ffac1
2026-10-26)`), moved to a newer one on blaze's schedule. blaze compiles your code and the
standard library itself and behaves as that nightly does. It reads that toolchain as records
under `~/.blaze`, never from rustup's directory, and downloads none of it (`blaze
toolchain`, which the installer runs, only prints the pinned nightly). blaze builds your project with
that nightly whatever its `rust-toolchain.toml` says, so a project on a stable release or an
older nightly builds as it is, and so does code that uses nightly features
(`#![feature(...)]`). Code the pinned nightly cannot build, such as a feature it removed, fails
with blaze's error.

## An XFS loopback for the cache

Only for Linux on a file system without reflinks (ext4 is Ubuntu's and Debian's default; tmpfs
has none either). It gives `~/.cache/blaze` its own XFS file system, in a sparse file that uses
disk only as the cache fills:

```sh
sudo apt-get install -y xfsprogs                      # mkfs.xfs (Fedora: sudo dnf install xfsprogs)
mkdir -p ~/blaze-fs ~/.cache/blaze
truncate -s 24G ~/blaze-fs/cache.img
mkfs.xfs -m reflink=1 ~/blaze-fs/cache.img
sudo mount -o loop ~/blaze-fs/cache.img ~/.cache/blaze
sudo chown "$USER": ~/.cache/blaze
# optional, to mount it at every boot:
echo "$HOME/blaze-fs/cache.img $HOME/.cache/blaze xfs loop,nofail 0 0" | sudo tee -a /etc/fstab
```

Stop any running blaze daemon (a `blaze ... serve` process) before mounting: it keeps the old
directory open. Undo it with `sudo umount ~/.cache/blaze`. A cache that fills the image fails
with "No space left on device": grow it with `truncate -s 48G ~/blaze-fs/cache.img`, `sudo losetup
-c <loop device>` and `sudo xfs_growfs ~/.cache/blaze`.

## Linux x86-64 today

Releases are built for arm64 macOS and arm64 Linux only (#2919), and a blaze built from source
does not yet make a native image for x86-64, so `blaze build` and `blaze run` stop with "no
native image is made for the target x86_64-unknown-linux-gnu". What works on an x86-64 box:

1. **A working local build: the canary.** Install it, put `~/.cache/blaze` on a file system with
   reflinks ([above](#an-xfs-loopback-for-the-cache); ext4 and tmpfs fail), and raise the inotify
   limit for a large checkout:

   ```sh
   curl -fsSL https://ix.dev/blaze | sh -s -- --version 0.20261105.4
   sudo sysctl fs.inotify.max_user_watches=1048576
   ~/.blaze/bin/blaze-0.20261105.4 run                    # in any crate
   ```

   It needs a lot of memory on a big workspace (about 17 GB for a 100-crate one). It cannot
   build blaze itself.
2. **blaze from source, for `check` only.** The pinned nightly builds it, and the toolchain
   shelf for x86-64 comes from `toolchain_cut`:

   ```sh
   git clone https://github.com/indexable-inc/blaze ~/blaze && cd ~/blaze
   export CARGO_BUILD_JOBS=3
   cargo build --release -p scripts --bin toolchain_cut
   target/release/toolchain_cut '{"tree":".","targets":["aarch64-apple-darwin",
     "aarch64-unknown-linux-gnu","wasm64-blaze-wasip1","x86_64-unknown-linux-gnu"],
     "registry":"'$(echo ~/.cargo/registry/cache/index.crates.io-*)'","sources":"",
     "shelf":"'$HOME'/.blaze/toolchain","write_pin":true,"check":false,"macro_side":true,"fetch":true}'
   git diff --stat crates/blaze-toolchain/PINNED           # unchanged if the shelf matches the tree
   cargo build --release -p blaze-cli                      # PINNED is compiled in
   target/release/blaze check                              # in any crate: works
   ```

   Only the binary and the shelf (`~/.blaze/toolchain`, 16 MB) are needed to run it, not the
   nightly. The cut takes a few minutes and downloads std's dependencies.

## The installer

The installer downloads the build for your machine from blaze's releases
(`https://blaze-releases.ix.dev`, an R2 bucket at Cloudflare's edge, [release.md](release.md#where-the-bytes-are);
the [GitHub releases](https://github.com/indexable-inc/blaze/releases) list the same ones with
their notes), checks it against the checksums
published with it, puts `blaze` in `~/.blaze/bin` (or `$BLAZE_HOME/bin`, printing the `PATH` line for zsh, bash, fish, and nushell if it is not already on `PATH`), and runs `blaze toolchain`, which on v2
prints the pinned nightly and downloads nothing. It asks nothing. Run it again to upgrade. Public
releases use `MAJOR.MINOR[.PATCH]` milestones (`0.1`, `0.2`, `1.0`), while daily `canary` builds
stay dated (`0.YYYYMMDD.N`); releases come in two channels ([release.md](release.md)): **stable**,
the default, and **canary**, the newest release. End the line with
`| sh -s -- --channel canary` (or set `BLAZE_CHANNEL=canary`) for canary, or with
`| sh -s -- --version 0.2` (or a dated canary `0.YYYYMMDD.N`) for a given release;
`--help` says what else it takes.
Over a blaze from before 2026-10-28 it removes the programs with their old names and says so.

## The old names

blaze had another name and another command before 2026-10-28, and no longer answers to either:
[rename.md](rename.md) maps them to the new ones and says what the installer does over a blaze
from before.

Building blaze itself from a checkout: [contributing.md](contributing.md).
