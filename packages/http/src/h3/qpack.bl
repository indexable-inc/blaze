//! QPACK (RFC 9204) with the static table only. Both sides of a blaze connection advertise a
//! dynamic table of capacity 0, so a field section that references one is refused, never
//! guessed at. Strings are read with or without Huffman, and written without.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::{fmt, str};

use blaze_own::{AllocFailure, DropWith, SharedAlloc, cap, replace_linear};
use crate::Scratch;

use super::frame::{MOST_FRAME, code};
use super::huffman::{self, HuffmanError};

/// The most fields one section may hold.
pub(crate) const MOST_FIELDS: usize = 128;
const FIELD_OVERHEAD: usize = 32;

/// RFC 9204's static table (Appendix A), index by index.
pub(crate) const STATIC: [(&str, &str); 99] = [
    (":authority", ""),
    (":path", "/"),
    ("age", "0"),
    ("content-disposition", ""),
    ("content-length", "0"),
    ("cookie", ""),
    ("date", ""),
    ("etag", ""),
    ("if-modified-since", ""),
    ("if-none-match", ""),
    ("last-modified", ""),
    ("link", ""),
    ("location", ""),
    ("referer", ""),
    ("set-cookie", ""),
    (":method", "CONNECT"),
    (":method", "DELETE"),
    (":method", "GET"),
    (":method", "HEAD"),
    (":method", "OPTIONS"),
    (":method", "POST"),
    (":method", "PUT"),
    (":scheme", "http"),
    (":scheme", "https"),
    (":status", "103"),
    (":status", "200"),
    (":status", "304"),
    (":status", "404"),
    (":status", "503"),
    ("accept", "*/*"),
    ("accept", "application/dns-message"),
    ("accept-encoding", "gzip, deflate, br"),
    ("accept-ranges", "bytes"),
    ("access-control-allow-headers", "cache-control"),
    ("access-control-allow-headers", "content-type"),
    ("access-control-allow-origin", "*"),
    ("cache-control", "max-age=0"),
    ("cache-control", "max-age=2592000"),
    ("cache-control", "max-age=604800"),
    ("cache-control", "no-cache"),
    ("cache-control", "no-store"),
    ("cache-control", "public, max-age=31536000"),
    ("content-encoding", "br"),
    ("content-encoding", "gzip"),
    ("content-type", "application/dns-message"),
    ("content-type", "application/javascript"),
    ("content-type", "application/json"),
    ("content-type", "application/x-www-form-urlencoded"),
    ("content-type", "image/gif"),
    ("content-type", "image/jpeg"),
    ("content-type", "image/png"),
    ("content-type", "text/css"),
    ("content-type", "text/html; charset=utf-8"),
    ("content-type", "text/plain"),
    ("content-type", "text/plain;charset=utf-8"),
    ("range", "bytes=0-"),
    ("strict-transport-security", "max-age=31536000"),
    ("strict-transport-security", "max-age=31536000; includesubdomains"),
    ("strict-transport-security", "max-age=31536000; includesubdomains; preload"),
    ("vary", "accept-encoding"),
    ("vary", "origin"),
    ("x-content-type-options", "nosniff"),
    ("x-xss-protection", "1; mode=block"),
    (":status", "100"),
    (":status", "204"),
    (":status", "206"),
    (":status", "302"),
    (":status", "400"),
    (":status", "403"),
    (":status", "421"),
    (":status", "425"),
    (":status", "500"),
    ("accept-language", ""),
    ("access-control-allow-credentials", "FALSE"),
    ("access-control-allow-credentials", "TRUE"),
    ("access-control-allow-headers", "*"),
    ("access-control-allow-methods", "get"),
    ("access-control-allow-methods", "get, post, options"),
    ("access-control-allow-methods", "options"),
    ("access-control-expose-headers", "content-length"),
    ("access-control-request-headers", "content-type"),
    ("access-control-request-method", "get"),
    ("access-control-request-method", "post"),
    ("alt-svc", "clear"),
    ("authorization", ""),
    ("content-security-policy", "script-src 'none'; object-src 'none'; base-uri 'none'"),
    ("early-data", "1"),
    ("expect-ct", ""),
    ("forwarded", ""),
    ("if-range", ""),
    ("origin", ""),
    ("purpose", "prefetch"),
    ("server", ""),
    ("timing-allow-origin", "*"),
    ("upgrade-insecure-requests", "1"),
    ("user-agent", ""),
    ("x-forwarded-for", ""),
    ("x-frame-options", "deny"),
    ("x-frame-options", "sameorigin"),
];

/// Appends the field section of `fields`, names lowercase: each field as the static table's
/// entry when it has the pair, as a literal with the table's name when it has the name, and as
/// a literal otherwise. Required Insert Count and Base are 0.
pub(crate) fn encode(fields: &[(&str, &str)], out: &mut Scratch<'_, u8>) {
    out.extend_from_slice(&[0, 0]);
    for &(name, value) in fields {
        if let Some(at) = STATIC.iter().position(|&pair| pair == (name, value)) {
            // Indexed field line, static: 1 1 index(6).
            put_int(out, 6, 0b1100_0000, u64::try_from(at).unwrap_or(u64::MAX));
        } else {
            if let Some(at) = STATIC.iter().position(|&(n, _)| n == name) {
                // Literal with name reference, static: 0 1 0 1 index(4).
                put_int(out, 4, 0b0101_0000, u64::try_from(at).unwrap_or(u64::MAX));
            } else {
                // Literal with literal name, no Huffman: 0 0 1 0 0 length(3).
                put_int(out, 3, 0b0010_0000, u64::try_from(name.len()).unwrap_or(u64::MAX));
                out.extend_from_slice(name.as_bytes());
            }
            put_int(out, 7, 0, u64::try_from(value.len()).unwrap_or(u64::MAX));
            out.extend_from_slice(value.as_bytes());
        }
    }
}

/// Why a field section is not one this endpoint reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum QpackError {
    Allocation(AllocFailure),
    /// The section references QPACK's dynamic table, which this endpoint advertised as empty.
    Dynamic(DynamicRef),
    /// The section has more than [`MOST_FIELDS`] fields.
    TooManyFields,
    /// The encoded or uncompressed section exceeds the local byte limit.
    SectionTooLarge,
    /// A signed Delta Base would put Base below zero.
    NegativeBase,
    /// A static table index past its 99 entries.
    StaticIndex { index: u64 },
    /// The section ends inside an integer.
    CutInteger,
    /// An integer is past 64 bits.
    IntegerPast64Bits,
    /// A string of `len` bytes runs past the section.
    StringPastSection { len: u64 },
    /// Field line `line`'s literal name has uppercase letters (RFC 9114, 4.2).
    UppercaseName { line: usize },
    /// A string of field line `line` is not UTF-8.
    NotUtf8 { line: usize, why: str::Utf8Error },
    /// A decoded string range does not address the section's text.
    InvalidRange { line: usize },
    /// A Huffman-coded string is not one.
    Huffman(HuffmanError),
}

/// Which part of a field section names the dynamic table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DynamicRef {
    /// Its Required Insert Count is not 0.
    RequiredInsertCount,
    /// An indexed field line names the dynamic table.
    IndexedLine,
    /// A literal's name reference names the dynamic table.
    NameReference,
    /// A field line uses a post-base index.
    PostBase,
}

impl fmt::Display for QpackError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            QpackError::Allocation(why) => write!(f, "allocating the field section: {why}"),
            QpackError::Dynamic(what) => {
                f.write_str(match what {
                    DynamicRef::RequiredInsertCount => "its Required Insert Count is not 0",
                    DynamicRef::IndexedLine => "an indexed field line names the dynamic table",
                    DynamicRef::NameReference => {
                        "a literal's name reference names the dynamic table"
                    }
                    DynamicRef::PostBase => "a field line uses a post-base index",
                })?;
                f.write_str(
                    ": the field section references QPACK's dynamic table, which this endpoint advertised as empty",
                )
            }
            QpackError::TooManyFields => {
                write!(f, "the field section has more than {MOST_FIELDS} fields")
            }
            QpackError::SectionTooLarge => {
                write!(f, "the field section exceeds {MOST_FRAME} bytes")
            }
            QpackError::NegativeBase => f.write_str("the field section has a negative Base"),
            QpackError::StaticIndex { index } => {
                write!(f, "static table index {index} is past its 99 entries")
            }
            QpackError::CutInteger => f.write_str("the field section ends inside an integer"),
            QpackError::IntegerPast64Bits => {
                f.write_str("an integer in the field section is past 64 bits")
            }
            QpackError::StringPastSection { len } => {
                write!(f, "a string of {len} bytes runs past the field section")
            }
            QpackError::UppercaseName { line } => {
                write!(f, "field line {line}'s name has uppercase letters (RFC 9114, 4.2)")
            }
            QpackError::NotUtf8 { line, why } => write!(f, "field line {line} is not UTF-8: {why}"),
            QpackError::InvalidRange { line } => write!(f, "invalid decoded range on field line {line}"),
            QpackError::Huffman(why) => write!(f, "a field's string: {why}"),
        }
    }
}

impl core::error::Error for QpackError {}

impl QpackError {
    /// Only malformed QPACK representations are decompression failures.
    pub(super) fn code(self) -> u64 {
        match self {
            Self::Allocation(_) | Self::Huffman(HuffmanError::Allocation(_))
            | Self::InvalidRange { .. } => code::H3_INTERNAL_ERROR,
            Self::TooManyFields | Self::SectionTooLarge
            | Self::Huffman(HuffmanError::OutputLimit) => code::H3_EXCESSIVE_LOAD,
            Self::UppercaseName { .. } | Self::NotUtf8 { .. } => code::H3_MESSAGE_ERROR,
            Self::Dynamic(_) | Self::NegativeBase | Self::StaticIndex { .. }
            | Self::CutInteger | Self::IntegerPast64Bits | Self::StringPastSection { .. }
            | Self::Huffman(HuffmanError::CodePast30Bits | HuffmanError::Eos
                | HuffmanError::LongPadding | HuffmanError::PaddingNotOnes) => {
                code::QPACK_DECOMPRESSION_FAILED
            }
        }
    }
}

/// One name or value of a decoded section: borrowed from the block (a literal written as it
/// is) or the static table, or at `start..end` of the section's own decoded text (a literal
/// written with Huffman).
#[derive(Clone, Copy, Debug)]
enum Text<'b> {
    Borrowed(&'b str),
    Decoded { start: u16, end: u16 },
}

// The range fits beside the null data pointer of the borrowed variant.
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Text<'static>>() == 16);

impl<'b> Text<'b> {
    fn of<'s>(self, decoded: &'s str) -> Option<&'s str>
    where
        'b: 's,
    {
        match self {
            Text::Borrowed(text) => Some(text),
            Text::Decoded { start, end } => decoded.get(usize::from(start)..usize::from(end)),
        }
    }
}

/// A decoded field section, its fields in order. Names and values are borrowed from the block
/// and the static table; only Huffman-coded strings are copied, into one buffer the section
/// holds. Two allocations a section at most (its lines, and its Huffman text when it has any),
/// none a field.
pub(crate) struct Section<'b, 'a> {
    grant: SharedAlloc<'a>,
    lines: cap::SmallVec<(Text<'b>, Text<'b>)>,
    /// Every Huffman-coded string, decoded, back to back: each a whole UTF-8 string, so each
    /// [`Text::Decoded`]'s range is on character boundaries.
    decoded: cap::SmallString,
}

// At least one 32-byte field charge precedes any decoded text.
const _: () = assert!(MOST_FRAME <= 65_536 && FIELD_OVERHEAD > 0 && MOST_FIELDS <= 65_535);
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Section<'static, 'static>>() == 32);

impl Drop for Section<'_, '_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let lines = replace_linear(&mut self.lines, cap::SmallVec::new());
        let decoded = replace_linear(&mut self.decoded, cap::SmallString::new());
        (lines, decoded).drop_with(self.grant.local());
    }
}

impl<'b, 'a> Section<'b, 'a> {
    /// Each field, as (name, value), in order.
    pub(crate) fn iter(&self) -> impl Iterator<Item = (&str, &str)> + '_ {
        let decoded = self.decoded.as_str();
        // decode validates both ranges before storing a line. The text is immutable here.
        self.lines.iter().map_while(move |&(name, value)| {
            Some((name.of(decoded)?, value.of(decoded)?))
        })
    }

    /// The value of the first field named `name`.
    pub(crate) fn get(&self, name: &str) -> Option<&str> {
        self.iter().find(|&(it, _)| it == name).map(|(_, value)| value)
    }
}

impl fmt::Debug for Section<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Section").field("fields", &self.lines.len()).finish()
    }
}

/// The fields of the section `block`, in order, or why it is not one this endpoint reads. The
/// section's lines and Huffman text are in `alloc`; everything else is borrowed from `block`.
pub(crate) fn decode<'b, 'a>(
    block: &'b [u8],
    alloc: SharedAlloc<'a>,
) -> Result<Section<'b, 'a>, QpackError> {
    let Ok(limit) = usize::try_from(MOST_FRAME) else { return Err(QpackError::SectionTooLarge) };
    if block.len() > limit {
        return Err(QpackError::SectionTooLarge);
    }
    let mut at = 0;
    let (_, required) = get_int(block, &mut at, 8)?;
    if required != 0 {
        return Err(QpackError::Dynamic(DynamicRef::RequiredInsertCount));
    }
    // With Required Insert Count zero, subtracting Delta Base + 1 always underflows.
    let (sign, _) = get_int(block, &mut at, 7)?;
    if sign != 0 {
        return Err(QpackError::NegativeBase);
    }
    let mut strings = Strings {
        block,
        remaining: limit,
        // A Huffman string's bytes before they are checked as UTF-8: reused for each.
        scratch: Scratch::new(alloc),
        section: Section { grant: alloc, lines: cap::SmallVec::new(), decoded: cap::SmallString::new() },
    };
    while at < block.len() {
        let line = strings.section.lines.len();
        if line == MOST_FIELDS {
            return Err(QpackError::TooManyFields);
        }
        // RFC 9114 §4.2.2 counts both decoded strings and 32 bytes per field.
        // Charge each part before allocating space for the next.
        strings.charge(FIELD_OVERHEAD)?;
        let first = *block.get(at).ok_or(QpackError::CutInteger)?;
        let field = if first & 0b1000_0000 != 0 {
            if first & 0b0100_0000 == 0 {
                return Err(QpackError::Dynamic(DynamicRef::IndexedLine));
            }
            let (_, index) = get_int(block, &mut at, 6)?;
            let (name, value) = entry(index)?;
            strings.charge(name.len())?;
            strings.charge(value.len())?;
            (Text::Borrowed(name), Text::Borrowed(value))
        } else if first & 0b0100_0000 != 0 {
            if first & 0b0001_0000 == 0 {
                return Err(QpackError::Dynamic(DynamicRef::NameReference));
            }
            let (_, index) = get_int(block, &mut at, 4)?;
            let (name, _) = entry(index)?;
            strings.charge(name.len())?;
            let value = strings.get(&mut at, 7, line)?;
            (Text::Borrowed(name), value)
        } else if first & 0b0010_0000 != 0 {
            let name = strings.get(&mut at, 3, line)?;
            let text = name.of(&strings.section.decoded).ok_or(QpackError::InvalidRange { line })?;
            if text.bytes().any(|it| it.is_ascii_uppercase()) {
                return Err(QpackError::UppercaseName { line });
            }
            let value = strings.get(&mut at, 7, line)?;
            (name, value)
        } else {
            return Err(QpackError::Dynamic(DynamicRef::PostBase));
        };
        let decoded = strings.section.decoded.as_str();
        field.0.of(decoded).ok_or(QpackError::InvalidRange { line })?;
        field.1.of(decoded).ok_or(QpackError::InvalidRange { line })?;
        with alloc = strings.section.grant.local() {
            strings.section.lines.try_push(field).map_err(|e| QpackError::Allocation(e.why))?;
        }
    }
    Ok(strings.section)
}

fn entry(index: u64) -> Result<(&'static str, &'static str), QpackError> {
    let past = QpackError::StaticIndex { index };
    let Ok(at) = usize::try_from(index) else { return Err(past) };
    STATIC.get(at).copied().ok_or(past)
}

/// Appends `value` as an integer with an `n`-bit prefix (RFC 7541, 5.1), `flags` in the
/// first byte's high bits.
fn put_int(out: &mut Scratch<'_, u8>, n: u32, flags: u8, value: u64) {
    // A full byte prefix has no flag bits.
    let most = !u8::MAX.checked_shl(n).unwrap_or(0);
    let Some(mut rest) = value.checked_sub(u64::from(most)) else {
        let [low, ..] = value.to_le_bytes();
        out.push(flags | low);
        return;
    };
    out.push(flags | most);
    while rest >= 0x80 {
        let [low, ..] = rest.to_le_bytes();
        out.push(low | 0x80);
        rest = rest.saturating_div(128);
    }
    let [low, ..] = rest.to_le_bytes();
    out.push(low);
}

/// The integer with an `n`-bit prefix at `*at`, and its first byte's bits above the prefix.
pub(super) fn get_int(block: &[u8], at: &mut usize, n: u32) -> Result<(u8, u64), QpackError> {
    let first = *block.get(*at).ok_or(QpackError::CutInteger)?;
    *at = at.checked_add(1).ok_or(QpackError::CutInteger)?;
    let most = u64::from(!u8::MAX.checked_shl(n).unwrap_or(0));
    let flags = first.checked_shr(n).unwrap_or(0);
    let mut value = u64::from(first) & most;
    if value < most {
        return Ok((flags, value));
    }
    let mut shift = 0u32;
    loop {
        let byte = *block.get(*at).ok_or(QpackError::CutInteger)?;
        *at = at.checked_add(1).ok_or(QpackError::CutInteger)?;
        // The tenth group has room for one payload bit and no continuation.
        if shift == 63 && byte > 1 {
            return Err(QpackError::IntegerPast64Bits);
        }
        let group = u64::from(byte & 0x7f)
            .checked_shl(shift)
            .ok_or(QpackError::IntegerPast64Bits)?;
        value = value.checked_add(group).ok_or(QpackError::IntegerPast64Bits)?;
        if byte & 0x80 == 0 {
            return Ok((flags, value));
        }
        shift = shift.checked_add(7).ok_or(QpackError::IntegerPast64Bits)?;
    }
}

/// The string literals of one section as it is decoded: the block they are read from, and
/// where the Huffman-coded ones go.
struct Strings<'b, 'a> {
    block: &'b [u8],
    remaining: usize,
    scratch: Scratch<'a, u8>,
    section: Section<'b, 'a>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Strings<'static, 'static>>() == 88);

impl<'b, 'a> Strings<'b, 'a> {
    fn charge(&mut self, bytes: usize) -> Result<(), QpackError> {
        self.remaining = self.remaining.checked_sub(bytes).ok_or(QpackError::SectionTooLarge)?;
        Ok(())
    }

    /// The string of field line `line` with an `n`-bit length prefix at `*at`, its Huffman bit
    /// just above the prefix: borrowed from the block when it is written as it is, else decoded
    /// onto [`Section::decoded`].
    fn get(&mut self, at: &mut usize, n: u32, line: usize) -> Result<Text<'b>, QpackError> {
        let block = self.block;
        let (flags, len) = get_int(block, at, n)?;
        let past = QpackError::StringPastSection { len };
        let Ok(size) = usize::try_from(len) else { return Err(past) };
        let end = at.checked_add(size).ok_or(past)?;
        let raw = block.get(*at..end).ok_or(past)?;
        *at = end;
        let invalid = |why| QpackError::NotUtf8 { line, why };
        if flags & 1 == 0 {
            self.charge(raw.len())?;
            return str::from_utf8(raw).map(Text::Borrowed).map_err(invalid);
        }
        self.scratch.clear();
        huffman::decode(raw, &mut self.scratch, self.remaining).map_err(QpackError::Huffman)?;
        self.charge(self.scratch.len())?;
        let text = str::from_utf8(self.scratch.as_slice()).map_err(invalid)?;
        let Ok(start) = u16::try_from(self.section.decoded.len()) else {
            return Err(QpackError::SectionTooLarge);
        };
        with alloc = self.section.grant.local() {
            self.section.decoded.try_push_str(text).map_err(QpackError::Allocation)?;
        }
        let Ok(end) = u16::try_from(self.section.decoded.len()) else {
            return Err(QpackError::SectionTooLarge);
        };
        Ok(Text::Decoded { start, end })
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing;

    use super::{
        AllocFailure, DynamicRef, HuffmanError, MOST_FRAME, QpackError, Scratch, code, decode,
        encode, get_int, put_int,
    };
    use crate::{must_err, must_ok, must_some};

    #[test]
    fn field_errors_distinguish_message_limits_and_wire_corruption() {
        let alloc = testing::heap().shared();
        let failure = |bytes: &[u8]| must_err(decode(bytes, alloc), "invalid field section").code();
        assert_eq!(failure(&[0, 0, 0x21, b'A', 0]), code::H3_MESSAGE_ERROR);
        assert_eq!(failure(&[0, 0, 0x50, 0x81, 0]), code::QPACK_DECOMPRESSION_FAILED);
        assert_eq!(QpackError::SectionTooLarge.code(), code::H3_EXCESSIVE_LOAD);
    }

    #[test]
    fn failed_decode_releases_partial_lines_and_huffman_text() {
        use blaze_own::{Erased, testing::{Counting, FailAt}};

        // Static :status 200, then :authority with the Huffman encoding of "0".
        let block = [0, 0, 0xd9, 0x50, 0x81, 0x07];
        let counted = Counting::new(testing::heap().shared());
        let clean = Erased::new(FailAt::never(&counted));
        let fields = must_ok(decode(&block, clean.shared()), "valid Huffman section");
        assert_eq!(fields.get(":authority"), Some("0"));
        drop(fields);
        counted.assert_empty();
        for at in 0..clean.inner().seen() {
            let failing = Erased::new(FailAt::at(&counted, at));
            let error = must_err(decode(&block, failing.shared()), "allocation refused");
            assert_eq!(error.code(), code::H3_INTERNAL_ERROR);
            assert!(matches!(
                error,
                QpackError::Allocation(AllocFailure::Refused { .. })
                | QpackError::Huffman(HuffmanError::Allocation(AllocFailure::Refused { .. }))
            ), "allocation {at}: {error}");
            counted.assert_empty();
        }
    }

    #[test]
    fn integer_high_bit_and_base_underflow() {
        let alloc = testing::heap().shared();
        let mut block = Scratch::new(alloc);
        put_int(&mut block, 6, 0, u64::MAX);
        let mut at = 0;
        assert_eq!(get_int(block.as_slice(), &mut at, 6), Ok((0, u64::MAX)));
        assert_eq!(at, block.len());
        *must_some(block.as_mut_slice().last_mut(), "encoded integer") = 2;
        at = 0;
        assert_eq!(get_int(block.as_slice(), &mut at, 6), Err(QpackError::IntegerPast64Bits));
        assert_eq!(must_err(decode(&[0, 0x80], alloc), "invalid field section"), QpackError::NegativeBase);
    }

    #[test]
    fn huffman_budget_counts_static_and_literal_fields() {
        let alloc = testing::heap().shared();
        // Indexed age: 0 (36), literal x (33 + len), indexed name cookie and
        // Huffman value "0" (39). At the limit the final symbol still fits.
        for extra in [0usize, 1] {
            let mut block = Scratch::from_slice_in(&[0, 0, 0xc2, 0x21, b'x'], alloc);
            let len = must_ok(usize::try_from(MOST_FRAME), "frame limit") - 108 + extra;
            put_int(&mut block, 7, 0, must_ok(u64::try_from(len), "field length"));
            must_ok(block.try_resize(block.len() + len, b'a'), "allocate field");
            block.extend_from_slice(&[0x55, 0x81, 0x07]);
            let result = decode(block.as_slice(), alloc);
            if extra == 0 {
                assert_eq!(must_ok(result, "at field limit").get("cookie"), Some("0"));
            } else {
                let error = must_err(result, "over field limit");
                assert_eq!(error, QpackError::Huffman(HuffmanError::OutputLimit));
                assert_eq!(error.code(), code::H3_EXCESSIVE_LOAD);
            }
        }
    }

    #[test]
    fn section_debug_omits_credentials() {
        use core::fmt::Write as _;

        let alloc = testing::heap().shared();
        let mut block = Scratch::new(alloc);
        encode(&[("authorization", "Bearer secret"), ("cookie", "id=secret")], &mut block);
        let fields = must_ok(decode(block.as_slice(), alloc), "decode field section");
        let mut debug = blaze_own::FixedString::<128>::new();
        must_ok(write!(&mut debug, "{fields:?}"), "render field diagnostics");
        assert!(!debug.as_str().contains("secret"));
        assert_eq!(fields.get("authorization"), Some("Bearer secret"));
    }

    #[test]
    fn section_limit_includes_per_field_overhead() {
        let alloc = testing::heap().shared();
        let mut block = Scratch::new(alloc);
        for extra in [0usize, 1] {
            block.clear();
            block.extend_from_slice(&[0, 0, 0x21, b'x']);
            let len = must_ok(usize::try_from(MOST_FRAME), "the frame limit fits usize") - 33 + extra;
            put_int(&mut block, 7, 0, must_ok(u64::try_from(len), "frame length fits u64"));
            must_ok(block.try_resize(block.len() + len, b'a'), "allocate the field section");
            let result = decode(block.as_slice(), alloc);
            if extra == 0 {
                let fields = must_ok(result, "at field limit");
                assert_eq!(must_some(fields.get("x"), "literal field").len(), len);
            } else {
                assert_eq!(must_err(result, "over field limit"), QpackError::SectionTooLarge);
            }
        }
    }

    #[test]
    fn a_connect_and_its_answer_round_trip() {
        let alloc = testing::heap().shared();
        let fields = [
            (":method", "CONNECT"),
            (":protocol", "webtransport"),
            (":scheme", "https"),
            (":authority", "127.0.0.1:4433"),
            (":path", "/explore/v1"),
            ("origin", "https://ix.dev"),
            ("sec-webtransport-http3-draft02", "1"),
        ];
        let mut block = Scratch::new(alloc);
        encode(&fields, &mut block);
        let back = must_ok(decode(block.as_slice(), alloc), "decode field section");
        assert!(back.iter().eq(fields.iter().copied()), "{back:?}");
        assert_eq!(back.get(":path"), Some("/explore/v1"));
        assert_eq!(back.get("content-type"), None);
        let mut ok = Scratch::new(alloc);
        encode(&[(":status", "200")], &mut ok);
        assert_eq!(ok.as_slice(), [0, 0, 0xd9], "`:status 200` is static entry 25");
        let mut forbidden = Scratch::new(alloc);
        encode(&[(":status", "403")], &mut forbidden);
        let back = must_ok(decode(forbidden.as_slice(), alloc), "decode field section");
        assert!(back.iter().eq([(":status", "403")]), "{back:?}");
    }

    /// A field as Chrome writes it: a literal with a static name reference and a Huffman value
    /// (`www.example.com`, RFC 7541's C.4.1), and a long index with a continuation byte.
    #[test]
    fn huffman_values_and_long_indexes_are_read() {
        let alloc = testing::heap().shared();
        let mut block = Scratch::from_slice_in(&[0, 0, 0x50, 0x80 | 12], alloc);
        block.extend_from_slice(&[
            0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff,
        ]);
        // Indexed, static, index 95 (`user-agent`): 0xff then 95 - 63 = 32.
        block.extend_from_slice(&[0xff, 32]);
        let fields = must_ok(decode(block.as_slice(), alloc), "decode field section");
        assert!(
            fields.iter().eq([(":authority", "www.example.com"), ("user-agent", "")]),
            "{fields:?}"
        );
    }

    #[test]
    fn the_dynamic_table_is_refused_by_name() {
        let alloc = testing::heap().shared();
        let cases: [(&[u8], DynamicRef); 5] = [
            (&[1, 0], DynamicRef::RequiredInsertCount),
            (&[0, 0, 0x80], DynamicRef::IndexedLine),
            (&[0, 0, 0x40, 0], DynamicRef::NameReference),
            (&[0, 0, 0x10], DynamicRef::PostBase),
            (&[0, 0, 0x00], DynamicRef::PostBase),
        ];
        for (block, what) in cases {
            assert_eq!(must_err(decode(block, alloc), "invalid field section"), QpackError::Dynamic(what), "{block:?}");
        }
        assert_eq!(
            must_err(decode(&[0, 0, 0xc0 | 0x3f, 0x7f], alloc), "invalid field section"),
            QpackError::StaticIndex { index: 0x3f + 0x7f }
        );
        assert_eq!(
            must_err(decode(&[0, 0, 0x27, 0x01], alloc), "invalid field section"),
            // A 3-bit prefix full (7), then 1 more: 8 bytes, with none left.
            QpackError::StringPastSection { len: 8 }
        );
        assert_eq!(
            must_err(decode(&[0, 0, 0x21, b'A', 0x00], alloc), "invalid field section"),
            QpackError::UppercaseName { line: 0 }
        );
    }
}
