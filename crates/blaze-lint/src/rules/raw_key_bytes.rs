//! `raw-key-bytes` (`blaze::raw_key_bytes`; class 4, docs/v2/plan/design/key-parts.md): a key
//! digest fed by hand. Two token shapes, each only inside a function that names a digest type
//! (`Hasher`, `ContentId`, `blake3`, `Digest`), so a CRC, a checksum or a length check elsewhere
//! stays quiet:
//!
//! | kind | shape |
//! |---|---|
//! | `raw-bytes` | `.update(..)` or `.part(..)` whose argument holds `to_le_bytes`, `to_ne_bytes` or `as_bytes`: an integer's or a string's bytes fed with no tag that says which (two fields of one width swap unseen; `to_ne_bytes` is the machine's order besides) |
//! | `sentinel` | `u32::MAX`, `u64::MAX` or `usize::MAX`: an index sentinel beside a digest, the shape of poly_canon.rs's before 28ea1c9b2e ("no index" and the last index were one value) |
//!
//! The fix for both is `blaze_ids::key::KeyWriter` (a field and a typed part; an index is an
//! `Ordinal`, whose `MAX` cannot be made; "none" is `Option`). Test code is not read
//! (`exempt: TestBits::ANY`); comments are no tokens and a string is one literal, so neither is
//! read. blaze-ids src/key.rs, the encoding's one home, is exempt by its caller (the
//! `raw-key-bytes` ratchet, which counts this rule's findings through `blaze_lint::lint` with
//! `Rule::RawKeyBytes`, as `discarded` counts `discarded-error`'s). A function is read in its
//! own unit (a nested item is a hole); functions nested deeper than [`FRAMES`] are read as part
//! of their parent. No kind has a mechanical fix: which field and part a value is, is the
//! author's decision.

use super::{Kind, Module, Sink, View};
use crate::engine::K;
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::RawKeyBytes,
    template: Template::RawKeyBytes,
    name: "raw-key-bytes",
    lint: "raw_key_bytes",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "raw-bytes",
            message: "a key digest fed raw bytes: write it with blaze_ids::key::KeyWriter (`.field(F, &value)`), whose parts carry their form's tag and length",
        },
        Kind {
            name: "sentinel",
            message: "an integer's MAX beside a key digest is a sentinel that one real value shares: write the index as blaze_ids::key::Ordinal (its MAX cannot be made) and \"none\" as Option, through blaze_ids::key::KeyWriter",
        },
    ],
    check,
};

const RAW_BYTES: u8 = 0;
const SENTINEL: u8 = 1;

/// The deepest nesting of functions followed in one unit (rule 18); a deeper one is read as
/// part of its parent.
const FRAMES: usize = 16;

/// A function's body: the brace depth inside it, and whether it named a digest type yet.
#[derive(Clone, Copy)]
struct Frame {
    depth: u32,
    digest: bool,
}

/// A `.update(`/`.part(` call being read: its `.`, its parenthesis depth, and whether an
/// argument fed raw bytes.
#[derive(Clone, Copy)]
struct Call {
    dot: usize,
    parens: u32,
    raw: bool,
}

pub(crate) fn check(v: &View<'_>, sink: &mut Sink<'_, '_>) {
    let mut frames = [Frame { depth: 0, digest: false }; FRAMES];
    let mut frames_len = 0usize;
    let mut depth = 0u32;
    let mut parens = 0u32;
    // A `fn` read whose body has not opened yet, and whether its signature named a digest.
    let mut fn_pending = false;
    let mut sig_digest = false;
    // A `.update`/`.part` read; its `(` is next.
    let mut call_pending: Option<usize> = None;
    let mut call: Option<Call> = None;
    // Bounded: one turn per token.
    for i in 0..v.len() {
        let Some(tok) = v.tok(i) else { break };
        if tok.k != K::P(b'(') {
            call_pending = None;
        }
        let top = frames_len.checked_sub(1);
        let in_digest = top.is_some_and(|at| frames[at].digest);
        match tok.k {
            K::P(b';') => fn_pending = false,
            K::P(b'{') => {
                depth += 1;
                if fn_pending {
                    fn_pending = false;
                    if frames_len < FRAMES {
                        frames[frames_len] = Frame { depth, digest: sig_digest };
                        frames_len += 1;
                    }
                }
            }
            K::P(b'}') => {
                if top.is_some_and(|at| frames[at].depth == depth) {
                    frames_len -= 1;
                }
                depth = depth.saturating_sub(1);
            }
            K::P(b'(') => {
                parens += 1;
                if let Some(dot) = call_pending.take()
                    && call.is_none()
                {
                    call = Some(Call { dot, parens, raw: false });
                }
            }
            K::P(b')') => {
                if let Some(open) = call
                    && open.parens == parens
                {
                    call = None;
                    if open.raw && in_digest {
                        sink.report(v.span(open.dot, i), RAW_BYTES);
                    }
                }
                parens = parens.saturating_sub(1);
            }
            K::Ident | K::Raw => match v.str_at(i) {
                "fn" => {
                    fn_pending = true;
                    sig_digest = false;
                }
                // In a signature (`-> ContentId`), the function about to open names it.
                "Hasher" | "ContentId" | "blake3" | "Digest" => {
                    if fn_pending {
                        sig_digest = true;
                    } else if let Some(at) = top {
                        frames[at].digest = true;
                    }
                }
                "update" | "part" if i > 0 && v.punct(i - 1, b'.') => call_pending = Some(i - 1),
                "to_le_bytes" | "to_ne_bytes" | "as_bytes" => {
                    if let Some(open) = call.as_mut() {
                        open.raw = true;
                    }
                }
                "MAX" if i >= 3 && in_digest && v.colons(i - 2) && matches!(v.ident(i - 3), Some("u32" | "u64" | "usize")) => {
                    sink.report(v.span(i - 3, i), SENTINEL);
                }
                _ => {}
            },
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec as StdVec;

    use super::super::tests::{FILE, found, kinds, none};
    use crate::{Rule, Scope, Template, TestBits};

    const R: Rule = Rule::RawKeyBytes;

    fn sorted(text: &str) -> StdVec<&'static str> {
        let mut all = kinds(R, text);
        all.sort_unstable();
        all
    }

    #[test]
    fn names_and_registration() {
        assert_eq!(R.name(), "raw-key-bytes");
        assert_eq!(Rule::from_lint("raw_key_bytes"), Some(R));
        assert_eq!(Template::RawKeyBytes.rule(), R);
    }

    /// Each shape is found at its tokens, and the controls (no digest named, a `KeyWriter`, a
    /// sentinel with no digest, a comment, a string) stay quiet: with the cause removed, the
    /// finding goes.
    #[test]
    fn finds_each_shape_and_keeps_quiet_without_a_digest() {
        let raw = "fn key(x: u64) -> ContentId { let mut h = Hasher::new(\"d\"); h.update(&x.to_le_bytes()); h.finish() }";
        assert_eq!(found(R, raw, FILE), [("raw-bytes", ".update(&x.to_le_bytes())")]);
        let sentinel = "fn key(i: Option<u32>) -> ContentId { let mut h = Hasher::new(\"d\"); h.part(&i.unwrap_or(u32::MAX).to_le_bytes()); h.finish() }";
        assert_eq!(sorted(sentinel), ["raw-bytes", "sentinel"]);
        assert!(found(R, sentinel, FILE).contains(&("sentinel", "u32::MAX")));
        let text = "fn name(n: &str) -> ContentId { let mut h = Hasher::new(\"d\"); h.update(n.as_bytes()); h.finish() }";
        assert_eq!(kinds(R, text), ["raw-bytes"]);
        // The digest named in the body, not the signature.
        assert_eq!(kinds(R, "fn key(x: u64) { let mut h = Hasher::new(\"d\"); h.update(&x.to_le_bytes()); }"), ["raw-bytes"]);
        // A function after a digest's is read on its own.
        assert_eq!(kinds(R, "fn key(x: u64) -> ContentId { h.update(&x.to_le_bytes()) }\nfn next() { u64::MAX; }"), ["raw-bytes"]);

        // The cause removed: no digest named, a typed writer, a sentinel with no digest,
        // comments and strings.
        none(
            R,
            &[
                "fn crc(x: u64, c: &mut Crc) { c.update(&x.to_le_bytes()); }",
                "fn key(x: u64) -> ContentId { KeyWriter::new(&D).field(F, &x).finish() }",
                "fn len(v: &[u8]) -> u32 { if v.is_empty() { u32::MAX } else { 0 } }",
                "fn k() -> ContentId { // h.update(&x.to_le_bytes()) u32::MAX\n let s = \"h.update(&x.to_le_bytes())\"; }",
            ],
        );
    }

    /// Test code is not read (`exempt: TestBits::ANY`: set it to NONE and these flip); a
    /// function after a test item is read again.
    #[test]
    fn test_code_is_exempt() {
        none(
            R,
            &[
                "#[cfg(test)] mod tests { fn t() -> ContentId { h.update(&1u8.to_le_bytes()) } }",
                "#[test] fn t() -> ContentId { h.update(&1u8.to_le_bytes()); u32::MAX }",
            ],
        );
        assert!(found(R, "fn t() -> ContentId { h.update(&1u8.to_le_bytes()) }", Scope::file(TestBits::ANY, false, false)).is_empty());
        assert_eq!(kinds(R, "#[cfg(test)] mod t { fn a() {} }\nfn key(x: u64) -> ContentId { h.update(&x.to_le_bytes()) }"), ["raw-bytes"]);
    }
}
