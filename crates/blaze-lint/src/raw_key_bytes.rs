//! `raw-key-bytes`: a key digest fed by hand (class 4, docs/v2/plan/design/key-parts.md). Two
//! token shapes, each only inside a function that names a digest type (`Hasher`, `ContentId`,
//! `blake3`, `Digest`), so a CRC, a checksum or a length check elsewhere stays quiet:
//!
//! - `.update(..)` or `.part(..)` whose argument holds `to_le_bytes`, `to_ne_bytes` or
//!   `as_bytes`: an integer's or a string's bytes fed with no tag that says which (two fields of
//!   one width swap unseen; `to_ne_bytes` is the machine's order besides);
//! - `u32::MAX`, `u64::MAX` or `usize::MAX`: an index sentinel beside a digest, the shape of
//!   poly_canon.rs's before 28ea1c9b2e ("no index" and the last index were one value).
//!
//! The fix for both is `blaze_ids::key::KeyWriter` (a field and a typed part; an index is an
//! `Ordinal`, whose `MAX` cannot be made; "none" is `Option`). Test code (`#[cfg(test)]` and
//! `#[test]` items) is skipped; comments and strings are tokens of their own, so never read.
//! blaze-ids src/key.rs, the encoding's one home, is exempt by its caller. Sans-IO: the text
//! in, each site out through the caller's callback; no allocation. Public (`pub mod
//! raw_key_bytes` in lib.rs) so the `raw-key-bytes` ratchet's script counts with this scanner
//! and no copy of its shapes; the engine's `Rule` row is the step after.

use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};

/// What a site is.
#[derive(Clone, Copy, PartialEq, Eq)]
pubenum Shape {
    /// `.update(`/`.part(` of `to_le_bytes`/`to_ne_bytes`/`as_bytes` beside a digest.
    RawBytes,
    /// `u32::MAX`/`u64::MAX`/`usize::MAX` beside a digest.
    Sentinel,
}

impl Shape {
    pubconst fn message(self) -> &'static str {
        match self {
            Shape::RawBytes => {
                "a key digest fed raw bytes: write it with blaze_ids::key::KeyWriter (`.field(F, &value)`), whose parts carry their form's tag and length"
            }
            Shape::Sentinel => {
                "an integer's MAX beside a key digest is a sentinel that one real value shares: write the index as blaze_ids::key::Ordinal (its MAX cannot be made) and \"none\" as Option, through blaze_ids::key::KeyWriter"
            }
        }
    }
}

/// One site: where its first token starts, in bytes from the text's start.
#[derive(Clone, Copy, PartialEq, Eq)]
pubstruct Site {
    pubat: usize,
    pubshape: Shape,
}

/// A significant token, as this rule tells them apart.
#[derive(Clone, Copy, PartialEq, Eq)]
enum T {
    Ident,
    Dot,
    Colon,
    Pound,
    OpenBracket,
    CloseBracket,
    OpenParen,
    CloseParen,
    OpenBrace,
    CloseBrace,
    Semi,
    Other,
}

#[derive(Clone, Copy)]
struct Tok {
    t: T,
    start: usize,
    end: usize,
}

const NO_TOK: Tok = Tok { t: T::Other, start: 0, end: 0 };

/// The longest shape read back: `# [ cfg ( test ) ]`.
const RING: usize = 7;

/// The deepest nesting of functions followed; a deeper one is read as part of its parent.
const FRAMES: usize = 16;

/// A function's body: the brace depth inside it, and whether it named a digest type yet.
#[derive(Clone, Copy)]
struct Frame {
    depth: u32,
    digest: bool,
}

/// A `.update(`/`.part(` call being read: where it starts, its parenthesis depth, and whether
/// an argument fed raw bytes.
#[derive(Clone, Copy)]
struct Call {
    at: usize,
    parens: u32,
    raw: bool,
}

struct Scan<'t> {
    text: &'t str,
    ring: [Tok; RING],
    depth: u32,
    parens: u32,
    frames: [Frame; FRAMES],
    frames_len: usize,
    fn_pending: bool,
    /// The pending function's signature named a digest type.
    sig_digest: bool,
    test_pending: bool,
    /// The brace depth a skipped test item closes back to.
    skip_to: Option<u32>,
    /// A `.update`/`.part` seen; its `(` is next.
    call_pending: Option<usize>,
    call: Option<Call>,
}

/// Every site of `text` (one item's or one file's bytes), in order, to `found`.
pubfn scan(text: &str, mut found: impl FnMut(Site)) {
    let mut s = Scan {
        text,
        ring: [NO_TOK; RING],
        depth: 0,
        parens: 0,
        frames: [Frame { depth: 0, digest: false }; FRAMES],
        frames_len: 0,
        fn_pending: false,
        sig_digest: false,
        test_pending: false,
        skip_to: None,
        call_pending: None,
        call: None,
    };
    let mut pos = 0usize;
    for token in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        // A token's length is a u32: it fits the usize of every target blaze builds for (32 or
        // 64 bits), so the `else` is never taken; were it, the scan would end, not misplace.
        let Ok(len) = usize::try_from(token.len) else { return };
        let start = pos;
        pos = pos.saturating_add(len);
        let t = match token.kind {
            TokenKind::Ident | TokenKind::RawIdent => T::Ident,
            TokenKind::Dot => T::Dot,
            TokenKind::Colon => T::Colon,
            TokenKind::Pound => T::Pound,
            TokenKind::OpenBracket => T::OpenBracket,
            TokenKind::CloseBracket => T::CloseBracket,
            TokenKind::OpenParen => T::OpenParen,
            TokenKind::CloseParen => T::CloseParen,
            TokenKind::OpenBrace => T::OpenBrace,
            TokenKind::CloseBrace => T::CloseBrace,
            TokenKind::Semi => T::Semi,
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. } => continue,
            _ => T::Other,
        };
        s.step(Tok { t, start, end: pos }, &mut found);
    }
}

impl<'t> Scan<'t> {
    fn word(&self, tok: Tok) -> &'t str {
        if tok.t != T::Ident {
            return "";
        }
        self.text.get(tok.start..tok.end).unwrap_or("")
    }

    /// The token `back` places before the newest (0: the newest).
    fn back(&self, back: usize) -> Tok {
        self.ring.get(RING - 1 - back).copied().unwrap_or(NO_TOK)
    }

    fn top(&mut self) -> Option<&mut Frame> {
        let len = self.frames_len;
        len.checked_sub(1).and_then(|top| self.frames.get_mut(top))
    }

    fn step(&mut self, tok: Tok, found: &mut impl FnMut(Site)) {
        if let Some(to) = self.skip_to {
            match tok.t {
                T::OpenBrace => self.depth += 1,
                T::CloseBrace => {
                    self.depth = self.depth.saturating_sub(1);
                    if self.depth == to {
                        self.skip_to = None;
                    }
                }
                _ => {}
            }
            return;
        }
        self.ring.rotate_left(1);
        if let Some(last) = self.ring.last_mut() {
            *last = tok;
        }
        if tok.t != T::OpenParen {
            self.call_pending = None;
        }
        match tok.t {
            T::CloseBracket => {
                let test_attr = self.word(self.back(1)) == "test" && self.back(2).t == T::OpenBracket && self.back(3).t == T::Pound;
                let cfg_test = self.back(1).t == T::CloseParen
                    && self.word(self.back(2)) == "test"
                    && self.back(3).t == T::OpenParen
                    && self.word(self.back(4)) == "cfg"
                    && self.back(5).t == T::OpenBracket
                    && self.back(6).t == T::Pound;
                if test_attr || cfg_test {
                    self.test_pending = true;
                }
            }
            T::Semi => {
                self.fn_pending = false;
                self.test_pending = false;
            }
            T::OpenBrace => {
                if self.test_pending {
                    self.test_pending = false;
                    self.fn_pending = false;
                    self.skip_to = Some(self.depth);
                    self.depth += 1;
                    return;
                }
                self.depth += 1;
                if self.fn_pending {
                    self.fn_pending = false;
                    let digest = self.sig_digest;
                    if let Some(frame) = self.frames.get_mut(self.frames_len) {
                        *frame = Frame { depth: self.depth, digest };
                        self.frames_len += 1;
                    }
                }
            }
            T::CloseBrace => {
                let depth = self.depth;
                if self.top().is_some_and(|frame| frame.depth == depth) {
                    self.frames_len -= 1;
                }
                self.depth = self.depth.saturating_sub(1);
            }
            T::OpenParen => {
                self.parens += 1;
                if let Some(at) = self.call_pending.take()
                    && self.call.is_none()
                {
                    self.call = Some(Call { at, parens: self.parens, raw: false });
                }
            }
            T::CloseParen => {
                if let Some(call) = self.call
                    && call.parens == self.parens
                {
                    self.call = None;
                    if call.raw && self.top().is_some_and(|frame| frame.digest) {
                        found(Site { at: call.at, shape: Shape::RawBytes });
                    }
                }
                self.parens = self.parens.saturating_sub(1);
            }
            T::Ident => self.ident(tok, found),
            T::Dot | T::Colon | T::Pound | T::OpenBracket | T::Other => {}
        }
    }

    fn ident(&mut self, tok: Tok, found: &mut impl FnMut(Site)) {
        let word = self.word(tok);
        match word {
            "fn" => {
                self.fn_pending = true;
                self.sig_digest = false;
            }
            // In a signature (`-> ContentId`), the function about to open names it.
            "Hasher" | "ContentId" | "blake3" | "Digest" => {
                if self.fn_pending {
                    self.sig_digest = true;
                } else if let Some(frame) = self.top() {
                    frame.digest = true;
                }
            }
            "update" | "part" if self.back(1).t == T::Dot => self.call_pending = Some(self.back(1).start),
            "to_le_bytes" | "to_ne_bytes" | "as_bytes" => {
                if let Some(call) = self.call.as_mut() {
                    call.raw = true;
                }
            }
            "MAX" => {
                let ty = self.back(3);
                let sentinel = self.back(1).t == T::Colon && self.back(2).t == T::Colon && matches!(self.word(ty), "u32" | "u64" | "usize");
                if sentinel && self.top().is_some_and(|frame| frame.digest) {
                    found(Site { at: ty.start, shape: Shape::Sentinel });
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sites(text: &str) -> ([u32; 2], usize) {
        let mut by_shape = [0u32; 2];
        let mut first = usize::MAX;
        scan(text, |site| {
            let at = match site.shape {
                Shape::RawBytes => 0,
                Shape::Sentinel => 1,
            };
            by_shape[at] += 1;
            first = first.min(site.at);
        });
        (by_shape, first)
    }

    /// Each shape is found where it is, and the controls (no digest named, a `KeyWriter`, test
    /// code, a comment, a string) stay quiet: with the cause removed, the finding goes.
    #[test]
    fn finds_each_shape_and_keeps_quiet_without_a_digest() {
        let raw = "fn key(x: u64) -> ContentId { let mut h = Hasher::new(\"d\"); h.update(&x.to_le_bytes()); h.finish() }";
        let (found, at) = sites(raw);
        assert_eq!(found, [1, 0]);
        assert_eq!(Some(at), raw.find(".update"));

        let sentinel = "fn key(i: Option<u32>) -> ContentId { let mut h = Hasher::new(\"d\"); h.part(&i.unwrap_or(u32::MAX).to_le_bytes()); h.finish() }";
        assert_eq!(sites(sentinel).0, [1, 1]);
        let text = "fn name(n: &str) -> ContentId { let mut h = Hasher::new(\"d\"); h.update(n.as_bytes()); h.finish() }";
        assert_eq!(sites(text).0, [1, 0]);

        // The cause removed: no digest named, a typed writer, a sentinel with no digest.
        assert_eq!(sites("fn crc(x: u64, c: &mut Crc) { c.update(&x.to_le_bytes()); }").0, [0, 0]);
        assert_eq!(sites("fn key(x: u64) -> ContentId { KeyWriter::new(&D).field(F, &x).finish() }").0, [0, 0]);
        assert_eq!(sites("fn len(v: &[u8]) -> u32 { if v.is_empty() { u32::MAX } else { 0 } }").0, [0, 0]);
        assert_eq!(sites("fn key(x: u64) -> ContentId { h.update(&x.to_le_bytes()) }\nfn next() { u64::MAX; }").0, [1, 0]);
        // Test code, comments and strings.
        assert_eq!(sites("#[cfg(test)] mod tests { fn t() -> ContentId { h.update(&1u8.to_le_bytes()) } }").0, [0, 0]);
        assert_eq!(sites("#[test] fn t() -> ContentId { h.update(&1u8.to_le_bytes()); u32::MAX }").0, [0, 0]);
        assert_eq!(sites("fn k() -> ContentId { // h.update(&x.to_le_bytes()) u32::MAX\n let s = \"h.update(&x.to_le_bytes())\"; }").0, [0, 0]);
        // After a skipped test item, the next function is read again.
        assert_eq!(sites("#[cfg(test)] mod t { fn a() {} }\nfn key(x: u64) -> ContentId { h.update(&x.to_le_bytes()) }").0, [1, 0]);
        assert!(!Shape::RawBytes.message().is_empty() && Shape::Sentinel.message().contains("KeyWriter"));
    }
}
