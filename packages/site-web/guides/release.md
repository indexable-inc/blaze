# Release Blaze

Choose a commit on `main` that passed [CI](/.github/workflows/ci.yml).
A queue tests only its newest commit. If yours has no run, start one
with `gh workflow run ci.yml --ref main` while it is still the tip.

Pick an unused version of the form `0.YYYYMMDD.N`. Start the
[release workflow](/.github/workflows/release.yaml) on that commit.

    gh workflow run release.yaml --ref main -f version=0.20261222.0

Wait for [installation](/.github/workflows/install.yml) to pass before
announcing the release. A failed installation can leave a version published
without making it the latest. Fix the cause and publish a new version.
Never replace a published archive.

The installation also gives the new version a cell as its first command, in
an empty home folder. To repeat that with any published version, run

    zig build test-first-cell -Dblaze="$HOME/.blaze/bin/blaze"

in `compiler`.

## Homebrew

The [tap](https://github.com/indexable-inc/homebrew-tap) checks for updates
hourly. To request an earlier check, run

    gh workflow run formula.yml -R indexable-inc/homebrew-tap
