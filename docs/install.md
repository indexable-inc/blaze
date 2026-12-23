---
status: current
summary: "Installing blaze with Homebrew or the install script, updating, GitHub Actions and what gets installed."
---
# Installing blaze

```sh
curl -fsSL https://blaze-releases.ix.dev/install.sh | sh
```

Then, in a project of yours:

```sh
blaze run
```

blaze builds all of it itself: no cargo or rustc runs. Change a function and run `blaze run`
again: it builds only what the edit changed, from the records the last run kept. What to do next: [usage.md](usage.md).

## What you need

- **macOS on Apple silicon, Linux on ARM64 or x86-64, or Windows on x86-64.** There is no build for Intel Macs. Windows
  is new and can do less: see [Windows](#windows).
- **On Linux, glibc 2.34 or newer**: RHEL 9, Debian 12, Ubuntu 22.04 and anything newer. Alpine and other musl systems are
  not supported; the installer says so.
- **A C compiler for linking**: `gcc` (or `cc`) on Linux, Apple's command line tools on macOS
  (`xcode-select --install`). The installer says so when it is missing.
- **User namespaces or Landlock.** Pure-Rust proc macros and build scripts are compiled by blaze
  to native host modules with zero-`unsafe` safe-Rust instrumented `std` (`blaze-comptime-sys`);
  code requiring `unsafe` or native tools is confined via an explicit allowlist and Linux
  namespaces ([build-scripts.md](plan/design/build-scripts.md)), or, where a
  user may not make them (Ubuntu 23.10 on), confined with Landlock (Linux 5.13 on), or blaze's
  micro-VM.
  Where neither can be had, as in a container whose default seccomp profile refuses `io_uring`,
  Landlock, or `blaze test`'s unprivileged namespace/mount syscalls, pass the minimal profile in
  `examples/docker/seccomp-blaze.json` (see
  [docker.md](docker.md) for the profile and a multi-stage BuildKit Dockerfile) rather than
  disabling seccomp completely; where a managed runner forbids custom profiles, fall back to
  `--security-opt seccomp=unconfined` (`options: --security-opt seccomp=unconfined` for a GitHub
  Actions `container:` job). The error says so when it can tell it runs in a container.

You do not need Rust or rustup. Blaze compiles your code and the standard library itself.
The native compiler fetches its pinned standard library source and Zig as needed and caches
them under `~/.blaze`. A project's `rust-toolchain.toml` does not change those pins.

## Nix

From a checkout, build the pinned release with stable Nix and Nixpkgs on your search path.

```sh
nix-build
./result/bin/blaze --version
```

If `<nixpkgs>` is unavailable, use `nix-build -I nixpkgs=/path/to/nixpkgs`.
To add `pkgs.blaze` to an existing package set, import the overlay.

```nix
import <nixpkgs> { overlays = [ (import ./nix/overlay.nix) ]; }
```

You can also use `pkgs.callPackage ./nix/package.nix { }` directly.
With flakes enabled, `nix run github:indexable-inc/blaze -- --version` uses the same
package. The flake exports `overlays.default`, `packages.<system>.blaze` and
`packages.<system>.default`.

All entry points install the published binaries pinned in [nix/release.nix](../nix/release.nix).
Update the checkout or flake input to change releases.

## What works today

Every release is installed on clean machines and must pass this before the installer gives it to anyone:

| | macOS, Apple silicon | Linux, ARM64 and x86-64 |
|---|---|---|
| a new program: `blaze check`, `run`, `build -o app` and `test` | passes | passes |
| ripgrep 14.1.1: `blaze check`, `build` and `run` | passes | passes |
| ripgrep 14.1.1: `blaze test`, its own tests | passes | passes |

On Linux, build scripts and procedural macros need Landlock 3, which came with Linux 6.2. On an older kernel blaze runs
none of them and says so. A build script that starts a tool such as cmake or perl can still fail on every system.

## Windows

The first release with a build for Windows is the one after `0.20261222.2`. In PowerShell, on Windows 10 (1803) or newer:

```powershell
irm https://blaze-releases.ix.dev/install.ps1 | iex
```

It puts `blaze.exe` in `.blaze\bin` in your user folder and adds that folder to your `PATH`. No Visual Studio and no
other linker is needed. `blaze check`, `run`, `build` and `test` pass on a new program. What does not work yet:

- **Build scripts and procedural macros do not run**, so a project with such a dependency is not built. ripgrep is one.
- A panic ends the program: `catch_unwind` catches nothing, and the first test that fails ends the whole test run.
- `blaze test` runs every test each time, also those that nothing changed for.

`blaze run` and `blaze test` confine what they start in an AppContainer, as they confine it on the other systems. Three
things differ. The program reaches no address of this machine, `localhost` included. One that has the
network, as your own package has under `blaze run`, can also read the registry, and so can a test. And a test
could start a program that is not its package's: blaze ends that program and the run fails, but it can have run for a moment.

## Homebrew

On Apple silicon and on Linux (ARM64 or x86-64), you can inspect the
[formula](../Formula/blaze.rb) and install the same release archives with Homebrew.
Use the explicit Git URL because the tap lives in the compiler repository.

```sh
brew tap indexable-inc/blaze https://github.com/indexable-inc/blaze.git
brew install indexable-inc/blaze/blaze
blaze --version
```

If you also installed blaze with the script, `command -v blaze` shows which copy your
shell uses. Run `"$(brew --prefix blaze)/bin/blaze" --version` to check the Homebrew copy.

Update with `brew update && brew upgrade indexable-inc/blaze/blaze`. The tap follows
each release after its checksum update merges. To remove it, run
`brew uninstall indexable-inc/blaze/blaze` and then `brew untap indexable-inc/blaze`.
Your local cache in `~/.blaze` stays in place.

## The installer

The installer downloads the archive for your machine from `https://blaze-releases.ix.dev`
([release.md](release.md#where-the-bytes-are)), unpacks it while it arrives, and installs nothing
until it matches the release's checksum. A download that stalls resumes where it stopped. It puts
`blaze` in `~/.blaze/bin`, adds that folder to `PATH` in your login shell's startup file (zsh,
bash, fish or nushell), and installs completions and manual pages. Your first build
also compiles the parts of the standard library it uses, which takes a few seconds, once.

It asks nothing, and always installs the latest release. `blaze self update`, or running it again, updates blaze. To uninstall, delete `~/.blaze` and the
`PATH` line. The completions and manual pages are outside that folder: `blaze.fish`, `blaze.nu`,
`_blaze` and `blaze` under `~/.config` and `~/.local/share`, `man1/blaze*.1`, and on a Mac with
Homebrew `/opt/homebrew/share/zsh/site-functions/_blaze`.

| After `sh -s --` | |
|---|---|
| `--minimal` | only the programs: no `PATH` line, completions or manual |
| `--version 0.20261222.2` | that release instead of the latest |

## In GitHub Actions

```yaml
- uses: indexable-inc/blaze@main
- run: blaze test
```

It installs the latest release, or the one in `version:`, and keeps the store from one run to the next.

Building blaze itself from a checkout: [contributing.md](contributing.md).
