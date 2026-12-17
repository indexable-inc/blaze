---
status: plan
summary: "Pinned native inputs (D232): the root manifest's [workspace.metadata.blaze.native.<name>] names a pin file (per target: archive, size, SHA-256, top folder, tree digest), the variable a granted build script is given and the packages granted. The archive is verified (size, then SHA-256) before a byte is decoded, unpacked by the crate rule into a content-addressed record, its tree checked against the pin, and mounted read-only at /native/<name>; the tree digest is in the script's key, no machine path anywhere. Reader, verify/unpack, mount and env pieces written; wiring, bzip2/xz decoders, streaming download and the C-task root open."
date: 2026-11-27
---
# Pinned native inputs

A build script that needs a library or tool from outside its package (cef-dll-sys needs the
Chromium Embedded Framework's headers and wrapper sources, llvm-sys an LLVM prefix) gets it as a
**pinned native input**: bytes named by digest in the repository, fetched once, checked, and
served read-only inside the sandbox. It is the only way in: no script runs outside the sandbox
(`unsandboxed-build-scripts` and `build-script-link-dirs` are deleted, never read since the
rebuild), and nothing of the machine is read (D192).

## The manifest row

    [workspace.metadata.blaze.native.cef]
    pin = "pins/cef.json"      # workspace-relative, no `.`/`..`/empty part
    env = "CEF_PATH"           # set to /native/cef for each granted script
    packages = ["cef-dll-sys"] # `pkg`, or `pkg/feature`: given only with that feature on

Read by `blaze_manifest::native::NativeInputs::read` over the root manifest's document. Strict:
an unknown key is an error naming it, its path and the known keys; a name is `[a-z0-9-]+`; `env`
is `[A-Z_][A-Z0-9_]*` and none blaze sets itself (`OUT_DIR`, `TARGET`, `HOST`, `NUM_JOBS`,
`OPT_LEVEL`, `PROFILE`, `DEBUG`, `RUSTC*`, `RUSTDOC`, `PATH`, `HOME`, `CARGO_*`, `DEP_*`,
`BLAZE_*`); one variable is set by one input; an input granted to no package is refused.

## The pin file

    {"version": "...", "release": "https://host/folder/",
     "targets": {"<triple>": {"name": "x.tar.gz", "size": 123, "sha256": "<64 hex>",
                              "top": "x", "tree": "<64 hex>" | "PENDING"}},
     "source": {...provenance...}, "about": "..."}

`blaze_manifest::native::NativePin::read`, strict as above. `release` is `https://` ending in
`/`; the URL is `release` + the percent-encoded `name` (`blaze_fetch::native::url_in`). `top` is
the one folder every entry is under, stripped. `tree` is the BLAKE3 of the unpacked tree's
listing (blaze-fetch `tree`, `PackView::tree`); `PENDING` until the first fetch, which refuses
and prints the digest to pin (as base-tools.md). `source` and `about` are words, in no key.

## Fetch, verify, unpack (blaze-fetch `native`)

1. `admit`: the pinned size within `Limits::most_archive` and the name's format readable,
   before anything is fetched; the download is bounded by the pinned size.
2. `verify`: exact length, then SHA-256 over the whole archive. It returns `Verified`, the only
   argument `record_in` takes (rule 74): a refused digest cannot reach the unpacker.
3. `record_in`: decode (`.tar`, `.tar.gz`/`.tgz` a piece at a time, `.tar.zst` whole under the
   bound), read as tar (blaze-tar: checksums, no absolute path, no `..`, links only inside,
   sizes bounded), each entry placed by `unpack::place`, the one rule `.crate`s use (under `top`,
   no hard link, links kept inside); into a `pack::Kind::Tree` record whose source is the
   archive's SHA-256.
4. The record's tree digest equals the pin's, or the record is refused.

The record is stored content-addressed under `native::unit_key(sha256)`: one record for anyone
who pins the same bytes; no path, host or time in it.

## Served to the script

- `DepViews::with_native(&[NativeMount { name, tree, files }])` mounts each granted input at
  `/native/<name>` beside the `links` mounts, read-only (a write is refused naming the input),
  `files` read in place (`NativeTree`), never copied whole into a run.
- Its content tag (5) and tree digest join `content_id`, so `DepViews::key` moves with the pin.
  This is an additional mount, not a new `SeenRoot` (the package's root is unchanged).
- `Env::give_native(var, "/native/<name>")` sets the variable in its sorted place, so it is in
  the key; a variable already set is refused, never overwritten.

## Open (in order)

1. **Wiring.** `Setting` gains the granted inputs (`(NativeMount, var)` per package, from
   `NativeInputs::granted` and the unit's features), set where the setting is made
   (blaze-cli `scripts.rs`, `native_module_compile.rs`, the example and `native_setting_tests.rs`);
   `prepare_viewing_on` calls `give_native` after `env()`, and `outputs_viewing_on` calls
   `with_native` on the views. The record is opened from the store as a `NativeTree` over a
   mapped `PackView` (lazy per file).
2. **The C-task root.** A deferred C compile's `-I/native/<name>/..` and sources need
   `GuestRoot::Native(name)` in blaze-build-script `c_tasks.rs` `GuestRoots`, laid for the clang
   step (`native_c_tasks.rs`, blaze-cli `native_runner_c.rs`) from the same record, its tree in
   the compile's key.
3. **Decoders.** CEF ships `.tar.bz2`, LLVM and clang `.tar.xz`. A bzip2 decoder and an
   xz/LZMA2 decoder, each a crate of its own beside blaze-deflate (streaming, bounded output and
   memory), until then `Format::of` refuses naming the piece. Re-hosting the archive recompressed
   is no answer: the pin is the upstream bytes.
4. **Streaming download and unpack.** `Machine` holds whole bodies; a 1.5 GB LLVM archive wants
   the hash and decode fed from the wire into a store reservation.
5. **llvm.json in this shape.** Add `size`, `top`, `tree`; move `repo`/`ref`/`commit` under
   `source`; port `blaze-pins` (the old llvm-sys pin and Python fetcher were removed).
6. **blaze.lock** (lock-policy.md): every input's per-target digests recorded there.
