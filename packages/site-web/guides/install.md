# Installing blaze

```sh
curl -fsSL https://blaze-releases.ix.dev/install.sh | sh
```

On macOS or Linux, this command runs the downloaded script immediately. To read it first
or check who published the archive, follow [Verify a release](#verify-a-release).
On [Windows](#windows), use PowerShell.

## What the command does

- `curl` downloads the installer from the release site.
- `-fsSL` combines four options. `-f` fails on HTTP errors, `-s` hides the progress meter, `-S` keeps error messages visible and `-L` follows redirects.
- The pipe (`|`) sends the downloaded text to `sh`, which runs it with your account's permissions.

The installer checks the archive checksum, puts Blaze in `~/.blaze/bin` and adds that
folder to your shell's `PATH`. Open a new terminal so the change takes effect, then check
which version is installed.

```sh
blaze --version
```

Follow the [usage guide](usage.md) to check, run and test your first project.

## What you need

- **macOS on Apple silicon, Linux on ARM64 or x86-64, or Windows on x86-64.** There is no build for Intel Macs. Windows
  is new and can do less: see [Windows](#windows).
- **On Linux, glibc 2.34 or newer**: RHEL 9, Debian 12, Ubuntu 22.04 and anything newer. Alpine and other musl systems are
  not supported; the installer says so.
- **On Linux, kernel 6.2 or newer with Landlock.** `blaze run`, `blaze test`, build scripts and procedural macros are
  confined with it, and blaze refuses to run them without it. A container's default seccomp profile can block it. Then pass
  a [custom profile](docker.md) that allows Landlock.
- **No C compiler for Rust code.** Blaze writes the executable itself. A build script that compiles C uses the Zig that blaze
  fetches. On macOS it can also need the SDK in Apple's command line tools (`xcode-select --install`). The installer still
  asks for a C compiler when it finds none.

You do not need Rust or rustup. The compiler fetches its pinned standard library source and Zig as needed and caches
them under `~/.blaze`. A project's `rust-toolchain.toml` does not change those pins.

## What works today

On macOS and Linux, try `blaze check`, `blaze run` and `blaze test` on a small project.
A build script that starts a tool such as cmake or perl can still fail on every system.

For Rust projects, a successful `blaze check` can still miss a lint error. Blaze checks
`overflowing_literals`, but does not enforce `unsafe_code`, `unused_variables` or `unused_must_use`,
even with `deny` or `forbid` in source or in `[lints.rust]`. Keep a Rust toolchain check in CI
if you rely on those rules.

## Windows

The first release with a build for Windows is the one after `0.20261222.2`. In PowerShell, on Windows 10 (1803) or newer:

```powershell
irm https://blaze-releases.ix.dev/install.ps1 | iex
```

It puts `blaze.exe` and its host binaries (`blaze-host-tool.exe`, `blaze-host-worker.exe`, and `blaze-macro-host.dll`)
in `.blaze\bin` in your user folder and adds that folder to your `PATH`. No Visual Studio and no other linker is needed.
`blaze check`, `run`, `build` and `test` pass on a new program, build scripts, procedural macros, C/C++ via the pinned
Zig, and `ripgrep` `check`, `build`, and `run` work. What does not work yet:

- A panic ends the program: `catch_unwind` catches nothing, and the first test that fails ends the whole test run.
- `blaze test` runs every test each time, also those that nothing changed for.

`blaze run` and `blaze test` confine what they start in an AppContainer, as they confine it on the other systems. Three
things differ. The program reaches no address of this machine, `localhost` included. One that has the
network, as your own package has under `blaze run`, can also read the registry, and so can a test. And a test
could start a program that is not its package's: blaze ends that program and the run fails, but it can have run for a moment.

## Homebrew

On Apple silicon and on Linux (ARM64 or x86-64):

```sh
brew install indexable-inc/tap/blaze
blaze --version
```

If you also installed blaze with the script, `command -v blaze` shows which copy your
shell uses. Run `"$(brew --prefix blaze)/bin/blaze" --version` to check the Homebrew copy.

Update with `brew upgrade blaze`. The [tap](https://github.com/indexable-inc/homebrew-tap)
follows each release within about an hour. Remove it with `brew uninstall blaze`.

## The installer

The installer checks the release checksum before installing. It puts
`blaze` in `~/.blaze/bin` and adds that folder to `PATH` in your login shell's startup file (zsh,
bash, fish or nushell). Your first build also compiles the parts of the standard library it uses, which takes a few seconds, once.

It asks nothing and defaults to the latest release. `blaze self update`, or running it again, updates blaze. To uninstall, delete `~/.blaze` and the
`PATH` line. Earlier releases may have left completions and manual pages outside that folder, including `blaze.fish`, `blaze.nu`,
`_blaze` and `blaze` under `~/.config` and `~/.local/share`, `man1/blaze*.1`, and on a Mac with
Homebrew `/opt/homebrew/share/zsh/site-functions/_blaze`.

| After `sh -s --` | |
|---|---|
| `--minimal` | leave `PATH` alone |
| `--version 0.20261222.2` | that release instead of the latest |

## Verify a release

The macOS and Linux installer published with 0.20261222.2 checks a checksum
but ignores `BLAZE_VERIFY` and the offline options below. For those options,
use `packages/site-web/install.sh` from a trusted checkout that supports them.
Run these commands from the checkout root.

To authenticate the checksum list, install [GitHub CLI](https://cli.github.com/), sign in and set
`BLAZE_VERIFY=1`. The installer requires an attestation from the Blaze release workflow
on `main` on a GitHub-hosted runner. If verification fails, installation stops.

```sh
less packages/site-web/install.sh
BLAZE_VERIFY=1 sh packages/site-web/install.sh --minimal
```

On Windows, set `$env:BLAZE_VERIFY = '1'` before running your saved `install.ps1`.
Set `$env:BLAZE_MINIMAL = '1'` to leave `PATH` alone.

### Install offline

On a trusted connected machine, start in an empty folder. Pick a release and the target
of the offline machine. This example downloads the Apple silicon archive.

```sh
version=0.20261222.2
target=aarch64-apple-darwin
gh release download "v$version" -R indexable-inc/blaze \
  -p SHA256SUMS -p "blaze-v$version-$target.tar.gz"
gh attestation download SHA256SUMS -R indexable-inc/blaze
mv sha256*.jsonl bundle.jsonl
gh attestation trusted-root > trusted_root.jsonl
```

Transfer the files and the trusted checkout's `packages/site-web/install.sh` as `install.sh`.
Protect the trusted root separately from
untrusted downloads and [refresh it for each transfer](https://docs.github.com/en/actions/how-tos/secure-your-work/use-artifact-attestations/verify-attestations-offline).
On the offline machine, with GitHub CLI installed, run the saved installer from that folder.

```sh
BLAZE_VERSION=0.20261222.2 \
BLAZE_ARCHIVE=blaze-v0.20261222.2-aarch64-apple-darwin.tar.gz \
BLAZE_SHA256SUMS=SHA256SUMS BLAZE_BUNDLE=bundle.jsonl \
BLAZE_TRUSTED_ROOT=trusted_root.jsonl sh install.sh --minimal
```

On Windows use the same five environment variables with a Windows release and its
`x86_64-pc-windows-msvc` archive. Any local file option requires all four files and a version.
Offline installation always verifies the signature and archive. It does not fetch missing files.
Your first build can still need the standard library, Zig or project dependencies.

## In GitHub Actions

```yaml
- uses: indexable-inc/setup-blaze@v1
- run: blaze test
```

It installs the latest release or the one in `version:`. On GitHub-hosted runners it caches the
store by OS, architecture and compiler version. Set `cache: false` to skip this or `cache-scope:`
to isolate projects. The `cache-hit` output is `true` for an exact match and `false` for a partial
restore. Self-hosted runners always skip the hosted cache.

Building blaze itself from a checkout: [build instructions](/compiler/README.md#build-and-test).
