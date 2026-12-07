# Blaze Release Signing Keys

Official Blaze release metadata (`SHA256SUMS`, `B3SUMS`, and `manifest.json`) is signed with an
OpenSSH Ed25519 key (`SSHSIG` v1, namespace `blaze-release`, hash `sha512`) and accompanied by
GitHub SLSA Build Provenance Attestations.

## Official Release Signing Public Key

- **File:** `keys/release-signing.pub`
- **Identity / Principal:** `blaze-release@ix.dev`
- **Key type:** `ssh-ed25519`
- **Namespace:** `blaze-release`
- **SHA-256 fingerprint:** `SHA256:w0E8nZs7CBtr1AJ7uCyKIsWOsKTNQrfG3ar61sNWncU`

Inspect locally:

```sh
ssh-keygen -lf keys/release-signing.pub
# 256 SHA256:w0E8nZs7CBtr1AJ7uCyKIsWOsKTNQrfG3ar61sNWncU blaze-release@ix.dev (ED25519)
```

## Verifying a Release with OpenSSH (`ssh-keygen -Y verify`)

1. Build an `allowed_signers` file from `keys/release-signing.pub`:

   ```sh
   printf 'blaze-release@ix.dev %s\n' "$(cat keys/release-signing.pub)" > allowed_signers
   ```

2. Verify `SHA256SUMS`, `B3SUMS`, and `manifest.json`:

   ```sh
   ssh-keygen -Y verify -f allowed_signers -I blaze-release@ix.dev -n blaze-release -s SHA256SUMS.sig < SHA256SUMS
   ssh-keygen -Y verify -f allowed_signers -I blaze-release@ix.dev -n blaze-release -s B3SUMS.sig < B3SUMS
   ssh-keygen -Y verify -f allowed_signers -I blaze-release@ix.dev -n blaze-release -s manifest.json.sig < manifest.json
   ```

3. Verify the downloaded release archive against the verified `SHA256SUMS`:

   ```sh
   sha256sum -c --ignore-missing SHA256SUMS
   ```

## Verifying GitHub Build Provenance Attestations

Every published release archive and metadata file also carries a GitHub Actions SLSA build
provenance attestation (`actions/attest-build-provenance@v2`):

```sh
gh attestation verify blaze-v<VERSION>-<TRIPLE>.tar.xz --repo indexable-inc/blaze
gh attestation verify manifest.json --repo indexable-inc/blaze
```

## Key Management

- The private key is stored exclusively in the `BLAZE_RELEASE_SIGNING_KEY` GitHub Actions secret
  and is never committed to git or written to logs.
- All published `v<version>/*` release objects on R2 use conditional writes (`--if-none-match "*"`)
  and GitHub Releases are immutable; rotating keys publishes a new public key file and fingerprint
  before cutting the next release tag.
