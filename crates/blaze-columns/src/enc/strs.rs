//! A string column (bytes; UTF-8 is the caller's to keep): its strings end to end with an
//! integer column of where each ends ("plain"), FSST codes with the same offsets over the
//! codes ([`super::fsst`]), or a dictionary of whole strings: the distinct strings in order of
//! first use as a plain or FSST column, and each row's code as an integer column (names repeat
//! in a compiler's records; BtrBlocks cascades a dictionary's strings into FSST the same way).
//!
//! # Layout
//!
//! Each starts with its kind (1 byte) and its count `n` (`u32`):
//!
//! - plain (0): the offsets column's bytes (`u32`); the offsets (`n + 1` ends, from 0); the
//!   bytes (as many as the last offset).
//! - FSST (1): the table's bytes (`u32`), the offsets column's bytes (`u32`); the table; the
//!   offsets over the codes; the codes.
//! - dictionary (2): the strings' column's bytes (`u32`); the distinct strings as a plain or
//!   FSST column (never a dictionary: nothing recurses); the codes column.
//!
//! The offsets are an [`IntView`] chosen with a constant `get` (a sorted column is a frame
//! against a line), so a string is two loads of offsets and its bytes.
//!
//! # Choosing
//!
//! Plain and the dictionary are sized exactly; FSST is estimated from a sample (every k-th
//! string up to [`fsst::SAMPLE`] bytes): the table is built from it and the sample encoded,
//! and the column's codes taken to shrink by the same ratio. The smallest estimate wins, a
//! tie going to the earlier of [`StrScheme::ALL`]; then only the winner is encoded.

use blaze_int::Int;
use blaze_kit::Dict;
use blaze_own::{Alloc, LinearGuard, cap::Vec};

use super::block::GetCost;
use super::fsst::{self, Decoder, Table};
use super::ints::{DictUse, IntPolicy, encode_ints, ints_size};
use super::{EncError, Output, IntView, len32, patch32, read8, read32};

const KIND_PLAIN: u8 = 0;
const KIND_FSST: u8 = 1;
const KIND_DICT: u8 = 2;

/// How a string column is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StrScheme {
    Plain,
    Fsst,
    /// A dictionary whose distinct strings are plain.
    DictPlain,
    /// A dictionary whose distinct strings are FSST codes.
    DictFsst,
}

impl StrScheme {
    /// In the order a tie goes by.
    pub const ALL: [StrScheme; 4] = [StrScheme::Plain, StrScheme::Fsst, StrScheme::DictPlain, StrScheme::DictFsst];

    pub const fn name(self) -> &'static str {
        match self {
            StrScheme::Plain => "plain",
            StrScheme::Fsst => "fsst",
            StrScheme::DictPlain => "dict+plain",
            StrScheme::DictFsst => "dict+fsst",
        }
    }
}

/// How a string column is chosen.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StrPolicy {
    /// The dearest `get` a dictionary's codes may cost.
    pub max_get: GetCost,
    /// This scheme, else the chooser's.
    pub only: Option<StrScheme>,
}

impl StrPolicy {
    pub const RECORD: StrPolicy = StrPolicy { max_get: GetCost::Log, only: None };
}

/// What the chooser wrote.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StrChoice {
    pub scheme: StrScheme,
    pub bytes: usize,
    /// Symbols of the FSST table, 0 with none.
    pub symbols: usize,
}

/// A flat column also needs an initial zero in its u32-counted offsets.
fn offset_count(rows: usize) -> Result<usize, EncError> {
    let what = "a string column's offset count";
    let count = rows.checked_add(1).ok_or(EncError::TooLong { what, len: rows })?;
    let _ = len32(count, what)?;
    Ok(count)
}

/// Each string's end, from a 0 before the first, and the total bytes for sizing.
fn ends<'a>(strs: &[&[u8]]) -> Result<(LinearGuard<Vec<u64>, impl FnOnce(Vec<u64>)>, usize), EncError>
using alloc: Alloc<'a> {
    let mut ends = super::scratch(offset_count(strs.len())?)?;
    let mut at = 0u64;
    ends.push(0);
    for s in strs {
        at = at.checked_add(s.len().widen_to::<u64>()).ok_or(EncError::TooLong {
            what: "a string column's bytes",
            len: usize::MAX,
        })?;
        ends.push(at);
    }
    Ok((ends, usize::try_from(at).unwrap_or(usize::MAX)))
}

/// Bytes the plain column of `strs` takes.
fn plain_size(strs: &[&[u8]]) -> Result<usize, EncError> using alloc: Alloc<'_> {
    let (ends, total) = ends(strs)?;
    Ok(total.saturating_add(9).saturating_add(ints_size(&ends, IntPolicy::CONSTANT, alloc)?))
}

/// FSST's table for `strs` from its sample, and the bytes its column is estimated to take.
fn fsst_estimate(strs: &[&[u8]]) -> Result<(Table, usize), EncError> using alloc: Alloc<'_> {
    let (ends, total) = ends(strs)?;
    let stride = (total / fsst::SAMPLE).max(1);
    let mut sample = super::scratch::<&[u8]>(0)?;
    let mut raw = 0usize;
    for s in strs.iter().step_by(stride) {
        if raw >= fsst::SAMPLE {
            break;
        }
        // Bound the encoded sample as well as the training pass. Empty
        // strings consume no byte budget and need no scratch slots.
        let s = &s[..s.len().min(fsst::SAMPLE - raw)];
        if s.is_empty() {
            continue;
        }
        sample.try_reserve(1)?;
        sample.push(s);
        raw += s.len();
    }
    let table = Table::build(&sample)?;
    let mut codes = super::scratch(0)?;
    for s in sample.iter() {
        table.encode(s, &mut codes)?;
    }
    // Repeated references can make the product overflow even when the
    // estimated size after division fits. Preserve the chooser's exact ratio.
    let coded = if raw == 0 {
        // The stride can hit only empty rows. An empty table emits one
        // escape and one literal for every byte in the unsampled rows.
        total.saturating_mul(2)
    } else {
        let estimate = total.widen_to::<u128>() * codes.len().widen_to::<u128>() / raw.widen_to::<u128>();
        usize::try_from(estimate).unwrap_or(usize::MAX)
    };
    let size = coded.saturating_add(13 + table.size()).saturating_add(ints_size(&ends, IntPolicy::CONSTANT, alloc)?);
    Ok((table, size))
}

fn write_plain(
    strs: &[&[u8]],
    #[blaze::consumes] out: &mut Vec<u8>,
) -> Result<(), EncError> using alloc: Alloc<'_> {
    let (ends, _) = ends(strs)?;
    out.put(&[KIND_PLAIN])?;
    out.put(&len32(strs.len(), "a string column")?.to_le_bytes())?;
    let size_at = out.len();
    out.put(&[0; 4])?;
    let offsets = encode_ints(&ends, IntPolicy::CONSTANT, out)?;
    patch32(out, size_at, len32(offsets.bytes, "a string column's offsets")?)?;
    for s in strs {
        out.put(s)?;
    }
    Ok(())
}

fn write_fsst(
    strs: &[&[u8]],
    table: &Table,
    #[blaze::consumes] out: &mut Vec<u8>,
) -> Result<(), EncError> using alloc: Alloc<'_> {
    let mut ends = super::scratch(offset_count(strs.len())?)?;
    let mut codes = super::scratch(0)?;
    ends.push(0u64);
    for s in strs {
        table.encode(s, &mut codes)?;
        ends.push(codes.len().widen_to::<u64>());
    }
    out.put(&[KIND_FSST])?;
    out.put(&len32(strs.len(), "a string column")?.to_le_bytes())?;
    out.put(&len32(table.size(), "a symbol table")?.to_le_bytes())?;
    let size_at = out.len();
    out.put(&[0; 4])?;
    table.write(out.zeros(table.size())?);
    let offsets = encode_ints(&ends, IntPolicy::CONSTANT, out)?;
    patch32(out, size_at, len32(offsets.bytes, "a string column's offsets")?)?;
    out.put(&codes)
}

/// Appends `strs` as a column under `policy`. Supply the allocator of `out` for both
/// growth and scratch.
pub fn encode_strs(
    strs: &[&[u8]],
    policy: StrPolicy,
    #[blaze::consumes] out: &mut Vec<u8>,
) -> Result<StrChoice, EncError>
using alloc: Alloc<'_> {
    let count = len32(strs.len(), "a string column")?;
    let start = out.len();
    let codes_policy = IntPolicy { max_get: policy.max_get, dict: DictUse::Never, only: None };
    let wants_dict = !matches!(policy.only, Some(StrScheme::Plain | StrScheme::Fsst));
    let mut dict = Dict::<u32, &[u8], Alloc<'_>>::new_in(alloc);
    if wants_dict {
        for &s in strs {
            let _ = dict.try_push(s).map_err(|refused| EncError::Alloc(refused.why))?;
        }
    }
    // The tables the estimates built, kept for the write.
    let (mut all_table, mut dict_table) = (None, None);
    let scheme = match policy.only {
        Some(only) => only,
        None => {
            let mut codes = super::scratch(strs.len())?;
            for &c in dict.codes() {
                codes.push(u64::from(c));
            }
            let codes_size = ints_size(&codes, codes_policy, alloc)?.saturating_add(9);
            let (table, fsst_size) = fsst_estimate(strs)?;
            all_table = Some(table);
            let (table, dict_fsst_size) = fsst_estimate(dict.values())?;
            dict_table = Some(table);
            let sizes = [
                plain_size(strs)?,
                fsst_size,
                codes_size.saturating_add(plain_size(dict.values())?),
                codes_size.saturating_add(dict_fsst_size),
            ];
            StrScheme::ALL.into_iter().zip(sizes)
                .min_by_key(|&(_, size)| size)
                .map(|(scheme, _)| scheme)
                .ok_or(EncError::Corrupt { what: "no string schemes", at: start })?
        }
    };
    let mut symbols = 0;
    match scheme {
        StrScheme::Plain => write_plain(strs, out)?,
        StrScheme::Fsst => {
            let table = match all_table {
                Some(table) => table,
                None => fsst_estimate(strs)?.0,
            };
            symbols = table.len();
            write_fsst(strs, &table, out)?;
        }
        StrScheme::DictPlain | StrScheme::DictFsst => {
            out.put(&[KIND_DICT])?;
            out.put(&count.to_le_bytes())?;
            let size_at = out.len();
            out.put(&[0; 4])?;
            let inner_at = out.len();
            if scheme == StrScheme::DictFsst {
                let table = match dict_table {
                    Some(table) => table,
                    None => fsst_estimate(dict.values())?.0,
                };
                symbols = table.len();
                write_fsst(dict.values(), &table, out)?;
            } else {
                write_plain(dict.values(), out)?;
            }
            let size = len32(out.len() - inner_at, "a dictionary's strings")?;
            patch32(out, size_at, size)?;
            let mut codes = super::scratch(strs.len())?;
            for &c in dict.codes() {
                codes.push(u64::from(c));
            }
            let _ = encode_ints(&codes, codes_policy, out)?;
        }
    }
    Ok(StrChoice { scheme, bytes: out.len() - start, symbols })
}

/// A plain or FSST column, checked by [`Flat::open`].
#[derive(Clone, Debug)]
pub struct Flat<'a> {
    offsets: IntView<'a>,
    /// The strings' bytes, or their codes.
    bytes: &'a [u8],
    fsst: Option<Decoder>,
}

impl<'a> Flat<'a> {
    /// The plain or FSST column at the start of `bytes`, and the bytes it takes.
    fn open(bytes: &'a [u8], at: usize) -> Result<(Flat<'a>, usize), EncError> {
        let corrupt = |what, off: usize| EncError::Corrupt { what, at: at + off };
        let kind = read8(bytes, 0, "a string column's kind")?;
        let n = blaze_int::idx(read32(bytes, 1, "a string column's count")?);
        let (fsst, offsets_size_at, offsets_at) = match kind {
            KIND_PLAIN => (None, 5, 9),
            KIND_FSST => {
                let table_size = blaze_int::idx(read32(bytes, 5, "a symbol table's size")?);
                let table = bytes.get(13..).ok_or(corrupt("a missing symbol table", 13))?;
                let (decoder, size) = Decoder::open(table, at + 13)?;
                if size != table_size {
                    return Err(corrupt("a symbol table of another size", 5));
                }
                (Some(decoder), 9, 13 + size)
            }
            _ => return Err(corrupt("not a plain or FSST string column", 0)),
        };
        let offsets_size = blaze_int::idx(read32(bytes, offsets_size_at, "an offsets column's size")?);
        let encoded = bytes.get(offsets_at..).ok_or(corrupt("missing string offsets", offsets_at))?;
        let (offsets, size) = IntView::open_at(encoded, at + offsets_at)?;
        if size != offsets_size || offsets.len().checked_sub(1) != Some(n) {
            return Err(corrupt("offsets of another size or count", offsets_at));
        }
        let data_at = offsets_at + size;
        let past_end = || corrupt("strings past the column's end", data_at);
        let Ok(data_len) = usize::try_from(offsets.get(n)) else { return Err(past_end()) };
        let end = data_at.checked_add(data_len).ok_or_else(past_end)?;
        let data = bytes.get(data_at..end).ok_or_else(past_end)?;
        Ok((Flat { offsets, bytes: data, fsst }, end))
    }

    pub fn len(&self) -> usize {
        self.offsets.len() - 1
    }

    /// Where string `i`'s bytes or codes are, clamped inside them.
    #[inline(always)]
    fn range(&self, i: usize) -> Option<&'a [u8]> {
        let clamp = |v: u64| usize::try_from(v).unwrap_or(usize::MAX).min(self.bytes.len());
        let (start, end) = self.offsets.offsets(i);
        let end = clamp(end);
        self.bytes.get(clamp(start).min(end)..end)
    }

    /// The buffer string `i` may need, or zero for an absent row.
    pub fn need(&self, i: usize) -> usize {
        if i >= self.len() {
            return 0;
        }
        match self.fsst {
            None => 0,
            Some(_) => self.range(i).map_or(0, Decoder::bound),
        }
    }

    #[inline(always)]
    fn get<'b>(&'b self, i: usize, buf: &'b mut [u8]) -> Result<&'b [u8], EncError> {
        let bytes = self.range(i).ok_or(EncError::Corrupt { what: "invalid string offsets", at: i })?;
        match &self.fsst {
            None => Ok(bytes),
            Some(decoder) => {
                let n = decoder.decode(bytes, buf, i)?;
                buf.get(..n).ok_or(EncError::Buffer { index: i, need: n, have: buf.len() })
            }
        }
    }
}

/// A string column, checked once by [`StrView::open`]: reads through it check nothing again.
#[derive(Clone, Debug)]
pub enum StrView<'a> {
    Flat(Flat<'a>),
    Dict { strings: Flat<'a>, codes: IntView<'a> },
}

impl<'a> StrView<'a> {
    /// The column that is all of `bytes`.
    pub fn open(bytes: &'a [u8]) -> Result<StrView<'a>, EncError> {
        let (view, size) = match read8(bytes, 0, "a string column's kind")? {
            KIND_DICT => {
                let n = blaze_int::idx(read32(bytes, 1, "a string column's count")?);
                let inner_size = blaze_int::idx(read32(bytes, 5, "a dictionary's strings' size")?);
                let rest = bytes.get(9..).ok_or(EncError::Corrupt { what: "missing dictionary strings", at: 9 })?;
                let (strings, size) = Flat::open(rest, 9)?;
                if size != inner_size {
                    return Err(EncError::Corrupt { what: "a dictionary's strings of another size", at: 5 });
                }
                let encoded = rest.get(size..).ok_or(EncError::Corrupt { what: "missing dictionary codes", at: 9 + size })?;
                let (codes, codes_size) = IntView::open_at(encoded, 9 + size)?;
                if codes.len() != n || (strings.len() == 0 && n > 0) {
                    return Err(EncError::Corrupt { what: "a dictionary's codes of another count", at: 1 });
                }
                (StrView::Dict { strings, codes }, 9 + size + codes_size)
            }
            _ => {
                let (flat, size) = Flat::open(bytes, 0)?;
                (StrView::Flat(flat), size)
            }
        };
        if size != bytes.len() {
            return Err(EncError::Corrupt { what: "bytes after the column", at: size });
        }
        Ok(view)
    }

    pub fn len(&self) -> usize {
        match self {
            StrView::Flat(flat) => flat.len(),
            StrView::Dict { strings, codes } => if strings.len() == 0 { 0 } else { codes.len() },
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Which string of a flat column row `i` is.
    #[inline(always)]
    fn row(&self, i: usize) -> Option<(&Flat<'a>, usize)> {
        // A public Dict can pair empty strings or empty codes with nonempty data.
        if i >= self.len() {
            return None;
        }
        match self {
            StrView::Flat(flat) => Some((flat, i)),
            StrView::Dict { strings, codes } => {
                let code = usize::try_from(codes.get(i)).unwrap_or(usize::MAX).min(strings.len().saturating_sub(1));
                Some((strings, code))
            }
        }
    }

    /// The buffer [`StrView::get`] of row `i` may need: 0 for plain bytes, which are borrowed.
    pub fn need(&self, i: usize) -> usize {
        self.row(i).map_or(0, |(flat, row)| flat.need(row))
    }

    /// String `i` (below `len`): borrowed from the column when it is plain, else decoded into
    /// `buf` (at least [`StrView::need`] long).
    #[inline(always)]
    pub fn get<'b>(&'b self, i: usize, buf: &'b mut [u8]) -> Result<&'b [u8], EncError> {
        let (flat, row) = self.row(i)
            .ok_or(EncError::Corrupt { what: "a row without a string", at: 1 })?;
        flat.get(row, buf)
    }
}

#[cfg(test)]
mod tests {
    use super::{EncError, Flat, IntPolicy, IntView, StrView, encode_ints, fsst, fsst_estimate, write_fsst};
    use crate::enc::tests::{buffer, global};

    #[test]
    fn the_initial_offset_must_fit_the_count() {
        let limit = blaze_int::idx(u32::MAX);
        assert_eq!(super::offset_count(limit - 1), Ok(limit));
        assert!(matches!(super::offset_count(limit), Err(EncError::TooLong { .. })));
    }

    #[test]
    fn an_empty_sample_counts_escapes_for_unsampled_rows() {
        // A stride of two visits only the empty first row.
        let bytes = alloc::vec![b'x'; 2 * fsst::SAMPLE];
        let rows: [&[u8]; 2] = [b"", &bytes];
        let (table, estimate) = with alloc = global() { fsst_estimate(&rows) }.unwrap();
        assert!(table.is_empty());
        assert!(estimate >= 2 * bytes.len());
        let mut out = buffer();
        let choice = with alloc = global() { super::encode_strs(&rows, super::StrPolicy::RECORD, &mut *out) }.unwrap();
        assert_eq!(choice.scheme, super::StrScheme::Plain);
    }

    #[test]
    fn a_single_large_string_cannot_extend_the_sample() {
        let mut bytes = alloc::vec![b'a'; 2 * fsst::SAMPLE];
        let estimate = |s: &[u8]| {
            with alloc = global() { fsst_estimate(&[s]) }.expect("a bounded sample").1
        };
        let size = estimate(&bytes);
        bytes[fsst::SAMPLE..].fill(b'z');
        assert_eq!(estimate(&bytes), size);
    }

    #[test]
    fn a_dictionary_with_no_strings_refuses_its_codes() {
        let mut data = buffer();
        let mut rows = buffer();
        with alloc = global() {
            write_fsst(&[], &fsst::Table::empty(), &mut *data).expect("empty strings");
            encode_ints(&[0], IntPolicy::CONSTANT, &mut *rows).expect("one code");
        };
        let (strings, _) = Flat::open(&data, 0).expect("empty strings");
        let codes = IntView::open(&rows).expect("one code");
        let view = StrView::Dict { strings, codes };
        assert!(view.is_empty());
        assert_eq!(view.need(0), 0);
        assert!(matches!(view.get(0, &mut []), Err(EncError::Corrupt { .. })));
    }
}
