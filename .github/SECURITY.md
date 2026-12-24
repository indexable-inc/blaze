# Security and artifact verification

Report suspected vulnerabilities [privately to the maintainers](https://github.com/indexable-inc/blaze/security/advisories/new).
Include the affected commit, target, minimal reproducer and impact. Keep sensitive
details out of public issues. Fixes target `main` and the latest release. There is
no bounty or guaranteed response time. Blaze is a prototype without an independent
security audit.

## Verify before executing

You need an authenticated [GitHub CLI](https://cli.github.com/manual/gh_attestation_verify). This holds for
releases after `0.20261208.0`.

```bash
version=0.20261222.0
gh release download "v$version" -R indexable-inc/blaze -D release
cd release
sha256sum --strict -c SHA256SUMS
for file in *; do
  gh attestation verify "$file" -R indexable-inc/blaze \
    --signer-workflow indexable-inc/blaze/.github/workflows/release.yaml --deny-self-hosted-runners
done
```

The installers in this checkout check the archive against `SHA256SUMS`. They verify the
attestation on that file when you set `BLAZE_VERIFY=1` and always for an
[offline install](/packages/site-web/guides/install.md#install-offline).
An older installer can ignore these settings. Check the installer before relying on them.

## Native Zig compiler (`compiler/`)

The legacy C99 Stage-0 bootstrap (`tools/mblaze/`) has been removed in favor of
the native Zig `0.17.1` `blaze` compiler under `compiler/` (zero C, zero LLVM,
zero external linker). Build and verify from source with:

```bash
cd compiler
zig build -Doptimize=ReleaseFast
zig build test
```

## Trust boundaries

- Fresh hosted jobs separate building, signing and publishing, and restore no caches. Only `attest` can
  sign. It takes the archives of the same run and does not execute them. `publish` has the credentials,
  checks `SHA256SUMS` again and runs nothing from the archives.
- Protect `main`, version tags, CI code ownership and release credentials.
  Review workflow edits against a trusted base.
  Provenance binds bytes to a workflow and revision. It cannot exclude a
  compromised runner, malicious reviewed source or a compromised toolchain.
  [SLSA Build L3](https://docs.github.com/en/actions/concepts/security/artifact-attestations)
  requires independently controlled build and provenance infrastructure.
  These in-repository workflows alone establish no L3 or Scorecard rating.

## What to know before using it

- **The daemon runs your build.** It runs as your user and loads workspaces. It writes no
  build file into the checkout: a workspace builds into its directory under blaze's root
  (`$BLAZE_HOME`, else `~/.cache/blaze`).
- **Build scripts and proc macros run in a sandbox.** Pure-Rust proc macros and build scripts
  are compiled by blaze to native host modules with zero-`unsafe` safe-Rust instrumented `std`
  (`blaze-comptime-sys`) and run under explicit grants; code requiring `unsafe` or native tools
  is confined via an explicit allowlist and OS sandboxing (Seatbelt on macOS, Landlock and
  seccomp on Linux) or blaze's micro-VM. Where no sandbox can be made, blaze stops with an error and
  does not run them outside one, unless you opt out by a documented setting. The sandbox bounds what user code of a build can read and
  write; it has not been reviewed as a security boundary against hostile code. Tests and the
  programs `blaze run` starts are your code run as you: plain `blaze test` runs them outside
  any sandbox, as cargo does. See the [host implementation](/compiler/src/rust/host/README.md).
- **The daemon's socket is for one user.** It lives in a directory that must be owned by
  you with mode 0700, the socket is 0600, and a connection from another user is refused
  before its request is read. `blaze serve --http ADDR` listens on TCP only with a bearer
  token in `BLAZE_API_TOKEN`. On Windows the directory and peer checks are not implemented.
- **The local store is trusted.** Its records carry checksums against damage, not against
  tampering: anyone who can write to blaze's root can put code into your builds. Keep it
  writable by you alone.
- **There is no shared store.** The blaze of today pulls from and pushes to no remote cache,
  and holds no cloud credentials.
- **What blaze fetches is checked.** Registry packages are checked against the checksums of
  the lock file, and the toolchain against the sha256 blaze pins. Blaze has its own optimizer and
  machine code, so there is no LLVM to fetch.
- **blaze refuses what its checks find, and they are not all of rustc's.** Its borrow checker
  refuses the errors it finds, which is not yet every error rustc gives, so a program rustc
  rejects may build. See [borrow checking](/compiler/src/rust/flow/mod.zig).
