//! `raw-key-bytes` (`blaze::raw_key_bytes`; class 4, docs/plan/design/key-parts.md): a key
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
use crate::sequences::{W_FN, word};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::RawKeyBytes,
    template: Template::RawKeyBytes,
    name: "raw-key-bytes",
    lint: "raw_key_bytes",
    version: 2,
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
};

const RAW_BYTES: u8 = 0;
const SENTINEL: u8 = 1;

pub(super) const HASHER: u16 = word("Hasher");
pub(super) const CONTENT_ID: u16 = word("ContentId");
const BLAKE3: u16 = word("blake3");
const DIGEST: u16 = word("Digest");
const UPDATE: u16 = word("update");
const PART: u16 = word("part");
const TO_LE_BYTES: u16 = word("to_le_bytes");
const TO_NE_BYTES: u16 = word("to_ne_bytes");
const AS_BYTES: u16 = word("as_bytes");
const MAX: u16 = word("MAX");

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

pub(crate) struct Stream {
    frames: [Frame; FRAMES],
    frames_len: usize,
    depth: u32,
    parens: u32,
    // A `fn` read whose body has not opened yet, and whether its signature named a digest.
    pending_body: Option<usize>,
    sig_digest: bool,
    // A `.update`/`.part` read; its `(` is next.
    call_pending: Option<usize>,
    call: Option<Call>,
}

impl Stream {
    pub(crate) const fn new() -> Self {
        Self {
            frames: [Frame { depth: 0, digest: false }; FRAMES],
            frames_len: 0,
            depth: 0,
            parens: 0,
            pending_body: None,
            sig_digest: false,
            call_pending: None,
            call: None,
        }
    }

    pub(crate) fn token(&mut self, v: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
        let Some(tok) = v.tok(i) else { return };
        if tok.k != K::P(b'(') {
            self.call_pending = None;
        }
        let top = self.frames_len.checked_sub(1);
        let in_digest = top.is_some_and(|at| self.frames[at].digest);
        match tok.k {
            K::P(b'{') => {
                self.depth += 1;
                if self.pending_body == Some(i) {
                    self.pending_body = None;
                    if self.frames_len < FRAMES {
                        self.frames[self.frames_len] = Frame { depth: self.depth, digest: self.sig_digest };
                        self.frames_len += 1;
                    }
                }
            }
            K::P(b'}') => {
                if top.is_some_and(|at| self.frames[at].depth == self.depth) {
                    self.frames_len -= 1;
                }
                self.depth = self.depth.saturating_sub(1);
            }
            K::P(b'(') => {
                self.parens += 1;
                if let (Some(dot), None) = (self.call_pending.take(), self.call) {
                    self.call = Some(Call { dot, parens: self.parens, raw: false });
                }
            }
            K::P(b')') => {
                if let Some(open) = self.call.filter(|call| call.parens == self.parens) {
                    self.call = None;
                    if open.raw && in_digest {
                        sink.report(v.span(open.dot, i), RAW_BYTES);
                    }
                }
                self.parens = self.parens.saturating_sub(1);
            }
            K::Ident => match tok.word() {
                W_FN if !tok.in_attr() && v.path_ident(i + 1).is_some() => {
                    self.pending_body = super::find_fn_parts(v, i).map(|(_, _, body, _)| body);
                    self.sig_digest = false;
                }
                // In a signature (`-> ContentId`), the function about to open names it.
                HASHER | CONTENT_ID | BLAKE3 | DIGEST => {
                    if self.pending_body.is_some() {
                        self.sig_digest = true;
                    } else if let Some(at) = top {
                        self.frames[at].digest = true;
                    }
                }
                UPDATE | PART if i > 0 && v.punct(i - 1, b'.') => self.call_pending = Some(i - 1),
                TO_LE_BYTES | TO_NE_BYTES | AS_BYTES => {
                    if let Some(open) = self.call.as_mut() {
                        open.raw = true;
                    }
                }
                MAX if i >= 3 && in_digest && v.colons(i - 2) && matches!(v.ident(i - 3), Some("u32" | "u64" | "usize")) => {
                    sink.report(v.span(i - 3, i), SENTINEL);
                }
                _ => {}
            },
            K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::{FILE, Rows, found, kinds, none};
    use crate::{Rule, Scope, Template, TestBits};

    const R: Rule = Rule::RawKeyBytes;

    fn sorted(text: &str) -> Rows<&'static str> {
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
        let signature = "fn key(h: Hasher, f: fn([u8; 4])) using { alloc: Alloc<'_> } { h.update(n.as_bytes()); }";
        assert_eq!(found(R, signature, FILE.in_blaze_edition()), [("raw-bytes", ".update(n.as_bytes())")]);
        assert!(kinds(R, "fn crc(f: fn([u8; 4])) using { alloc: Alloc<'_> } { h.update(n.as_bytes()); }").is_empty());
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
