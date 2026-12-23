---
status: plan
summary: "Key parts (class 4): a key digest is written only through `blaze_ids::key::KeyWriter`, a field id and a typed `KeyPart` at a time, each part tagged by its form and length-prefixed, so two inputs cannot encode alike; a read's outcome is `Read<T, R>` (have / absent / refused by a kind with its own tag) and an index is an `Ordinal` whose MAX cannot be made. Built: the module, its golden and distinctness tests, blaze-ladder code_reads.rs ported (domain bumped); written, not registered: the `raw-key-bytes` lint and its seeded ratchet."
date: 2026-11-27
---
# Key parts: two inputs cannot share a key's bytes

## What

`packages/ids/src/key.rs` (home row "key encoding (KeyPart, KeyWriter)" in compiler/tools/dev/homes.txt):

- `KeyWriter::new(&DOMAIN).field(F, &value)...finish() -> ContentId`. A field is
  `Field::new(n)`, written as a u16 LE before its part. `field_with` takes a fallible fill, so a
  term that can fail stops the key rather than writing a stand-in.
- `trait KeyPart { fn put(&self, w: &mut PartWriter) }`: each part writes exactly one tagged
  part. `PartWriter` offers `part`, `variant(n, &payload)`, `kinded(KindTag, &payload)`,
  `some_with`, `have_with` and `seq_with`. It has no method that takes raw bytes.
- `Read<T, R: Refusal> { Have(T), Absent, Refused(R) }`. Each refusal kind's `RefusalTag` is
  its own, and `refusal_tags_distinct::<R>()` checks this over `R::ALL`.
- `Ordinal<K>` wraps `NonZeroU32` (holding `n + 1`). `Ordinal::new(u32::MAX)` is an error, so
  "none" has to be `Option<Ordinal<K>>` (4 bytes, the same as the old sentinel).
- The one escape is `KeyWriter::raw_bytes_for(&DOMAIN, Legacy::KeyedKindHeader)`. `Legacy` is
  a closed enum of named old forms, which the ratchet counts.

## Why

Class 4 of the 2026-11-27 cleanup: three keys conflated two inputs, fixed by hand in 28ea1c9b2e.

- **run.rs:** a resolve that errored was digested as `None`.
- **code_reads.rs:** a failed `track_caller` lookup was digested as `None::<bool>`.
- **poly_canon.rs:** `u32::MAX` meant both "no index" and the last index.

Each was a `Hasher` fed raw bytes, where nothing said which form a byte was. The fixes were by
review. This module makes the class unwritable. Rule 21 (keys-cover-every-input), rule 73
(type, then lint, then rule).

## The encoding (pinned by `golden_bytes_of_every_form`)

All integers are little-endian. A length or count is a u64. Field ids and kinds are u16.

| tag | form | body after the tag |
|---|---|---|
| 0x01 | bool | 1 byte, 0 or 1 |
| 0x02..0x06 | u8, u16, u32, u64, u128 | the value at its width |
| 0x07..0x0B | i8, i16, i32, i64, i128 | the value at its width |
| 0x0C | char | its scalar as u32 |
| 0x0D, 0x0E | `F32Bits`, `F64Bits` | the bits as u32 or u64 (a raw float has no impl) |
| 0x10 | bytes (`[u8]`, `[u8; N]`) | length u64, bytes |
| 0x11 | str | length u64, UTF-8 |
| 0x14 | `RelPath` | length u64, the root-relative text |
| 0x20 | ContentId | 32 bytes |
| 0x21 | Fingerprint | u128 |
| 0x22 | kinded newtype | kind u16, then the payload part |
| 0x23 | `ProducerId<P>` | row byte, 32 bytes |
| 0x24 | `Ordinal<K>` | kind u16, the index as u32 |
| 0x30 / 0x31 | None / Some | nothing / the part |
| 0x38 / 0x39 / 0x3A | Have / Absent / Refused | the part / nothing / the refusal tag (u8) |
| 0x40 | tuple (arity 0..8) | arity u8, the parts in order |
| 0x41 | `Seq` | count u64, the parts |
| 0x50 | enum variant | variant u16, then the payload part |

A key is laid out as `field u16, part` repeated, in the order the writer calls them. The fields of
one key are distinct, and their order is part of that key's form.

There are no impls for `Result` (its error has no tag, so use `Read`), raw floats (`-0.0`/`0.0`,
NaN payloads), `usize`/`isize` (their width is the machine's), `Path`/`OsStr` (machine paths, so
use `RelPath`), pointers, `Instant` or `SystemTime`.

Kinds are registered once in `key::kinds`: ITEM_KEY 1, TYPECK_ITEM 2, TYPECK_NAME 3,
INSTANCE_KEY 4, VTABLE_KEY 5, EXPR 6, VARIANT 7, BODY_ORDINAL 8. A crate adds its kind there,
never a literal at the call site.

Each form is injective and prefix-free, so a sequence of them is too. Proof: the tag fixes the
body's shape, and the body is either fixed-width or carries its length. So no part's bytes are a
prefix of another part's.

## Losing alternative

**Keep `Hasher` and add a lint for each shape** (`[████░░░░░░]` effort):

- It is cheaper now, and it leaves every key's bytes alone.
- It is rejected because a lint sees only the token shapes it knows. The three bugs were written
  in three different shapes. A type with no raw-bytes method rules them all out.
- The lint (`raw-key-bytes`) stays, to count and shrink the existing hand-fed sites.

**`#[derive(KeyPart)]`** is the end state for structs. It waits on Tier-0 `#[comptime]`
reflection; until then, impls are written by hand.

## Migration

1. **Done:** blaze-ladder `code_reads.rs`.
   - The domain moved from `"blaze-ladder code entry read answer"` to `"... answer 2"`. The old
     bytes and the new can never be equal: the domain differs, so the derive_key context
     differs.
   - Old read lists are never read under the new key. They are found only by the code key, and
     the code key holds `ProducerId<CodeBuilder>`. That id is a digest of blaze-ladder's source
     and its deps (`CODE_BUILDER_SOURCE`), and this change edits that source. So every code key
     moves with it, and no old entry is met under a new answer.
   - That is the same argument 28ea1c9b2e made, except that the producer is derived from source,
     not from the binary.
   - `term` is generic over `TermOut`, so `front2/program.rs`'s `Hasher` call keeps its bytes.
2. **Next, per crate, largest first in the former raw-key-bytes ratchet:** blaze-cli,
   blaze-ladder, blaze-scope, blaze-engine, blaze-remote.
   - Each port either bumps its domain or proves its bytes are identical (a golden test of the
     old bytes).
   - poly_canon.rs's index moves to `Ordinal<kinds::BODY_ORDINAL>`.
   - blaze-keyed `KeyHasher`'s kind header is the first `Legacy` row; it goes when blaze-keyed is
     ported.
3. **Typed parts other crates must supply:**
   - blaze-typeck (`ItemKey`, `Name`, `PTy` terms),
   - blaze-build (`InstanceKey`, `IntRepr`),
   - blaze-id.
   Until they exist, code_reads.rs wraps them in `Item`, `NameOf` and `ByHash`.
4. **The lint:** `blaze::raw_key_bytes`, rule 57, a module rule in
   `crates/blaze-lint/src/rules/raw_key_bytes.rs` (two shapes, test code skipped, key.rs
   exempt by the ratchet). Warn by default; denied when a crate's row reaches 0.

## Proof

- **`blaze-ids` key tests:**
  - golden bytes of every form, field, variant and kinded part;
  - the writer's digest equals the tape's digest under the domain (including a 100-byte part);
  - the tags, kinds and refusal tags are distinct, with a rejected `Twins` control;
  - `Ordinal` refuses MAX, and `Option<Ordinal>` is 4 bytes;
  - 148 shapes of `Option<Read<(&str, &str, Seq<u8>), Why>>` are injective and prefix-free;
  - a planted encoder (no length, refusal written as absent) is caught by the same oracle.
- **`code_reads` tests:**
  - per kind, every listed distinct answer digests apart, and so does every pair across kinds;
  - a planted `track_caller` (refusal read as `None`) is caught;
  - `answer_bytes_are_pinned` pins one answer's tape and digest.
- **`raw_key_bytes` test:** each shape is found at its token. With the cause removed (no digest
  type, a `KeyWriter`, test code, a comment, a string), the finding goes.
- **Not yet run:**
  - `blaze test -p blaze-ids key`
  - `blaze test -p blaze-ladder code_reads`
  - `blaze test -p blaze-lint raw_key_bytes`
  - `blaze check`
