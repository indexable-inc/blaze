# Security and artifact verification

Report suspected vulnerabilities [privately to the maintainers](https://github.com/indexable-inc/blaze/security/advisories/new).
Include the affected commit, target, minimal reproducer and impact. Keep sensitive
details out of public issues. Fixes target `main` and the latest release. There is
no bounty or guaranteed response time. Blaze is a prototype without an independent
security audit.

## Verify before executing

Use a trusted checkout at the reviewed commit, Bash, GNU coreutils and an
authenticated [GitHub CLI](https://cli.github.com/manual/gh_attestation_verify).
Set `RELEASE_RUN` and `BOOTSTRAP_RUN` to successful Actions run IDs for that
commit. For different revisions, repeat the corresponding block at each checkout.
Use fresh download directories. The Actions artifacts include the full closure
even for canaries distributed through R2.

```bash
set -euo pipefail
repo=indexable-inc/blaze
sha=$(git rev-parse HEAD)
tree=$(git rev-parse HEAD^{tree})
check_closure() (
  cd "$1"
  test "$(awk '$1=="commit"{print $2}' source-closure.tsv)" = "$sha"
  test "$(awk '$1=="git-tree"{print $2}' source-closure.tsv)" = "$tree"
  test "$(awk '$1=="toolchain-pin"{print $2}' source-closure.tsv)" = "$(cat ../crates/blaze-toolchain/PINNED)"
  LC_ALL=C sort -c -k2,2 SHA256SUMS
  awk '$1=="output"{print $3 "  " $2}' source-closure.tsv | sha256sum --strict -c -
  sha256sum --strict -c SHA256SUMS
)

gh run download "$RELEASE_RUN" -R "$repo" -n release -D release
for file in release/*; do
  gh attestation verify "$file" -R "$repo" --source-digest "$sha" \
    --signer-workflow "$repo/.github/workflows/release.yaml" --deny-self-hosted-runners
done
# The installer also needs the uncompressed hashes in SHA256SUMS.
for file in release/blaze-*.gz; do gzip -dc "$file" > "${file%.gz}"; done
check_closure release

gh run download "$BOOTSTRAP_RUN" -R "$repo" -n bootstrap -D bootstrap
for file in bootstrap/*; do
  gh attestation verify "$file" -R "$repo" --source-digest "$sha" \
    --signer-workflow "$repo/.github/workflows/bootstrap-from-scratch.yaml" --deny-self-hosted-runners
done
check_closure bootstrap
cmp bootstrap/blaze-stage2 bootstrap/blaze-stage3
cmp bootstrap/blaze-stage3 bootstrap/blaze-stage4
tar -xOzf bootstrap/blaze-linux-x64.tar.gz stage4/blaze | cmp - bootstrap/blaze-stage4
```

Each release requires four native targets and `wasm32-unknown-unknown`. Version
tags and manual releases also require `aarch64-pc-windows-msvc`, built and
tested on Windows ARM64. Main-branch push canaries omit Windows ARM64, so
use a tagged release on that platform. Match the compiler, launcher and fact shim to the
same release and native triple. Use the matching BZEX01 sysroot with its
embedded BZWC01 segments. The loader must accept its target and toolchain
pin. A signature alone cannot prove ABI compatibility.

## Reproduce the bootstrap

Use a fresh Linux x86-64 environment with the Debian image, packages and
digest-checked Fil-C installation in [bootstrap](workflows/bootstrap-from-scratch.yaml)
and [C toolchain setup](actions/mblaze/action.yml). Set `FILC_SHA256` to the
verified archive digest from setup. From the reviewed source root, run the
independent C99 ladder with Clang, GCC and Fil-C.

```bash
set -euo pipefail
export GITHUB_WORKSPACE="$PWD" GITHUB_STEP_SUMMARY=/dev/null
export FILC_SHA256="${FILC_SHA256:?verify the Fil-C archive first}"
export RUNNER_TEMP=$(mktemp -d)
bash .github/scripts/mblaze-ddc.sh
cmp "$RUNNER_TEMP/SHA256SUMS.mblaze" bootstrap/SHA256SUMS.mblaze

# A fresh full run repeats DDC, verifies the BZHC01 Merkle chain and tests the fixpoint.
export RUNNER_TEMP=$(mktemp -d)
bash .github/scripts/bootstrap-from-scratch.sh
cmp "$RUNNER_TEMP/bootstrap/bootstrap_chain.bzhc01" bootstrap/bootstrap_chain.bzhc01
for i in 2 3 4; do cmp "$RUNNER_TEMP/bootstrap/stage$i/blaze" "bootstrap/blaze-stage$i"; done
```

The driver verifies the receipt against the Stage 0 genesis and reads it back.
Stage 4 equality is checked separately. Investigate any mismatch, including
differences in `compilers.tsv`, before trusting the seed.

## Trust boundaries

- PR jobs can restore caches. Only pushes to `main` save them. Release skips
  Actions caches. Cold bootstrap consumes no previous Blaze binaries, stores
  or run artifacts. Debian packages and Fil-C remain external trust inputs.
  Package installation uses the network, so the entire run is not hermetic.
- Fresh hosted jobs separate building, signing and publishing. Only `attest`
  receives OIDC and attestation write access. It hashes same-run outputs without
  executing them. Each publisher checks the SHA256SUMS digest supplied by
  the attestation job and regenerates the complete inventory before upload.
  B3SUMS is supplemental publication metadata generated after signing.
  Publisher credentials stay out of signing jobs.
- Protect `main`, version tags, CI code ownership and release credentials.
  Require the security gate and review workflow edits against a trusted base.
  Provenance binds bytes to a workflow and revision. It cannot exclude a
  compromised runner, malicious reviewed source or a compromised toolchain.
  [SLSA Build L3](https://docs.github.com/en/actions/concepts/security/artifact-attestations)
  requires independently controlled build and provenance infrastructure.
  These in-repository workflows alone establish no L3 or Scorecard rating.
- Run `bash .github/scripts/check-ci.sh` from the root to audit workflow policy,
  YAML and shell syntax without compiling anything. Run
  `bash .github/scripts/test-assets.sh` for synthetic release and bootstrap
  checks, including rejection of tampered downloads. On a reviewed checkout,
  run `bash .github/scripts/verify-ci-pins.sh` to resolve upstream tags and
  rehash the Debian registry manifest. This network check stays off the PR path.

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
  any sandbox, as cargo does. See [docs/plan.md](../docs/plan.md), "8. User code is
  sandboxed, and its reads are its key", and
  [proc-macros.md](../docs/plan/design/proc-macros.md).
- **The daemon's socket is for one user.** It lives in a directory that must be owned by
  you with mode 0700, the socket is 0600, and a connection from another user is refused
  before its request is read. `blaze serve --http ADDR` listens on TCP only with a bearer
  token in `BLAZE_API_TOKEN`. On Windows the directory and peer checks are not implemented.
- **The local store is trusted.** Its records carry checksums against damage, not against
  tampering: anyone who can write to blaze's root can put code into your builds. Keep it
  writable by you alone.
- **There is no shared store.** The blaze of today pulls from and pushes to no remote cache,
  and holds no cloud credentials. The plan for one, with its trust and signing, is
  [docs/remote-cache.md](../docs/remote-cache.md); nothing of it is a setting yet.
- **What blaze fetches is checked.** Registry packages are checked against the checksums of
  the lock file, and the toolchain and the pinned LLVM against the sha256 blaze pins.
- **blaze refuses what its checks find, and they are not all of rustc's.** Its borrow checker
  refuses the errors it finds, which is not yet every error rustc gives, so a program rustc
  rejects may build. See [docs/plan/design/flow.md](../docs/plan/design/flow.md).
