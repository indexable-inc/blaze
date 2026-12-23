# Releasing a store snapshot

From a project root, stage to a new directory without any GitHub calls.

```
blaze release --stage objects aarch64-apple-darwin x86_64-unknown-linux-gnu
```

The default is the host. A library gets checked for each target. Programs
also emit the native rows actually used by the build, before relocation.
The printed digest names the root tree. A failed stage can leave partial
files. Use a fresh directory for a new build.

For a human-started release, copy [the example](/.github/actions/release/example.yml)
into the project's workflows. Select an existing tag. The action expects
a Blaze version with the release command. Pin the action and compiler to
reviewed versions before use. Set the action input `targets` to the triples
above to build both. The action supplies a fresh `BLAZE_RELEASE_DIR` and
the job token. The command needs gh and the tag and repository variables
of GitHub Actions. Never run the publishing command to test it.

## Resolving a name

A tag names one asset called `root-HEX`. Its bytes are a store tree with
BLAKE3 digest HEX. Look up a target triple, then one of four trees.

| Tree | Lookup key | Value |
| --- | --- | --- |
| signatures | file digest, position and declaration name | declaration up to the body boundary |
| definitions | same | declaration including its body |
| native | BLAKE3 of the 32-byte compiler domain followed by the 32-byte function key | saved native row |
| programs | output name | executable or module |

All other assets use their store digest as name. A file includes the zero
tag. Look through earlier public releases of the repository too. Keep
them while any later root refers to their objects. An inventory hit
requires an identical SHA-256. Readers must still verify each object.
GitHub's asset limits apply to a single release.

## Consumption and trust

The CLI accepts `let z = import("github.com/x/y")` and resolves source
on the first `z::member(...)`. That path currently needs a checkout and
uses the confined cell runner with no inherited grants. It does not
install foreign code into a native cache.

For a store client, start at `index::machine` then `Index::open`.
The signature and definition trees share names. Resolve the signature
before fetching any definition. For each requested object keep its
partial file under its expected digest, outside the live store. Reopen
`resume::Download` with the persisted prefix length. A range response
must start there. Pass actual response bounds to `accept`. Flush the
prefix before recording progress. Only expose `verified()`.

The action attests the root. `github::Policy` needs the independently
pinned issuing certificate, repository URL, workflow path, source
commit and full ref. Supply a trusted time and decoded leaf, DSSE
payload and signature. Never use a bundle's unverified timestamp.
The code checks a direct issuer and the
[Fulcio claims](https://github.com/sigstore/fulcio/blob/main/docs/oid-info.md).
It has no transparency log or timestamp verifier. If the leaf is
expired and trusted signing time is unavailable, use source.
`Snapshot::function` checks the path from root to native object digest.
The separate explicit key policy verifies one object signed under
its build key. Our crypto has not been independently reviewed.

The driver must derive the input from local compilation facts. It
must cancel the losing job, retain partial bytes and schedule the idle
rebuild. A mismatch needs quarantine. These decisions are modeled
in `race`. The CLI does not yet drive the network race or idle audit.
