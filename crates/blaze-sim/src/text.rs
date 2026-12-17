//! A tape as text: what a failure prints and `BLAZE_SIM_TAPE` gives back. Values in decimal with
//! one space between, a run of two or more zeros as `0*n`, trailing zeros cut, so a shrunk tape
//! of a few choices that are not calm prints as a short line.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use crate::board::{at, u64_of};
use crate::tape::Tape;

/// The fewest zeros written as a run `0*n`: a lone zero is shorter written `0` than `0*1`, so
/// `print` writes runs from two zeros on and `parse` takes no shorter run.
const LEAST_RUN: usize = 2;

/// What a run repeats, the part of a `0*n` token before its `*`: runs are of zeros only.
const RUN_OF: &str = "0";

/// [`Tape::MOST_CHOICES`] as a count of values.
const MOST: usize = at(Tape::MOST_CHOICES);

/// A tape as text: its values in decimal, a space between, a run of `n >= 2` zeros as `0*n`,
/// trailing zeros cut. The empty tape is the empty string. The old form, a std `String`, kept
/// while its callers outside the crate move to [`write_tape`].
#[blaze::nonblocking]
pub fn print(values: &[u64]) -> String {
    print_runs(values, LEAST_RUN)
}

/// A tape as text ([`print`]'s form, the one home of it), written into `out`: allocates nothing
/// of its own, so a caller writes it into a buffer in its own allocator or straight to a report.
pub fn write_tape(out: &mut impl fmt::Write, values: &[u64]) -> fmt::Result {
    write_runs(out, values, LEAST_RUN)
}

/// The report's tape text in the driver's allocator.
pub(crate) fn tape_text(values: &[u64]) -> blaze_own::cap::String using alloc: blaze_own::Alloc<'_> {
    let mut out = blaze_own::cap::String::new();
    push_runs(values, LEAST_RUN, |ch| out.push(ch));
    out
}

fn leading_zeros(values: &[u64]) -> usize {
    let mut zeros = 0;
    while let Some(&0) = values.get(zeros) {
        zeros += 1;
    }
    zeros
}

fn push_runs(mut values: &[u64], least_run: usize, mut push: impl FnMut(char)) {
    while let Some((&0, rest)) = values.split_last() {
        values = rest;
    }
    let mut first = true;
    while let Some((&head, rest)) = values.split_first() {
        if !first {
            push(' ');
        }
        first = false;
        let zeros = leading_zeros(values);
        if zeros > 0 && zeros >= least_run {
            push('0');
            push('*');
            push_decimal(&mut push, u64_of(zeros));
            values = values.get(zeros..).unwrap_or(&[]);
        } else {
            push_decimal(&mut push, head);
            values = rest;
        }
    }
}

fn push_decimal(push: &mut impl FnMut(char), mut n: u64) {
    let mut buf = ['0'; 20];
    let mut len = 0usize;
    for slot in buf.iter_mut().rev() {
        *slot = digit_char_u64(n % 10);
        n /= 10;
        len += 1;
        if n == 0 {
            break;
        }
    }
    for &ch in buf.iter().skip(buf.len().saturating_sub(len)) {
        push(ch);
    }
}

const fn digit_char_u64(d: u64) -> char {
    match d {
        0 => '0',
        1 => '1',
        2 => '2',
        3 => '3',
        4 => '4',
        5 => '5',
        6 => '6',
        7 => '7',
        8 => '8',
        9.. => '9',
    }
}

/// `print`, writing a run of zeros as `0*n` from `least_run` zeros on. `print` is 2; a control
/// passes 1, the planted bug its test catches.
#[blaze::nonblocking]
pub(crate) fn print_runs(values: &[u64], least_run: usize) -> String {
    let mut out = String::new();
    push_runs(values, least_run, |ch| out.push(ch));
    out
}

/// `write_tape`, writing a run of zeros as `0*n` from `least_run` zeros on.
fn write_runs(out: &mut impl fmt::Write, mut values: &[u64], least_run: usize) -> fmt::Result {
    while let Some((&0, rest)) = values.split_last() {
        values = rest;
    }
    let mut first = true;
    while let Some((&head, rest)) = values.split_first() {
        if !first {
            out.write_char(' ')?;
        }
        first = false;
        let zeros = leading_zeros(values);
        if zeros > 0 && zeros >= least_run {
            write!(out, "{RUN_OF}*{zeros}")?;
            values = values.get(zeros..).ok_or(fmt::Error)?;
        } else {
            write!(out, "{head}")?;
            values = rest;
        }
    }
    Ok(())
}

/// The inverse, strict: one space between tokens, no leading or trailing space, `0*n` only with
/// `n >= 2`, no other run form. The old form, a std `Vec`, kept while its callers outside the
/// crate move to [`parse_in`].
#[blaze::nonblocking]
pub fn parse(text: &str) -> Result<Vec<u64>, TextError> {
    let mut values = Vec::new();
    parse_runs(text, |end, value| values.resize(end, value))?;
    Ok(values)
}

/// [`parse`], the values in a list in `alloc`.
#[blaze::nonblocking]
pub fn parse_in<A: Allocator>(text: &str, alloc: A) -> Result<blaze_own::Vec<u64, A>, TextError> {
    let mut values = blaze_own::Vec::new_in(alloc);
    parse_runs(text, |end, value| values.resize(end, value))?;
    Ok(values)
}

/// Validate a saved tape without expanding its runs or allocating a throwaway list.
pub(crate) fn validate(text: &str) -> Result<(), TextError> {
    parse_runs(text, |_, _| {})
}

/// Emit the exclusive end and repeated value of each token after checking its size.
fn parse_runs(text: &str, mut emit: impl FnMut(usize, u64)) -> Result<(), TextError> {
    if text.is_empty() {
        return Ok(());
    }
    let mut len = 0;
    let mut at = 0;
    let bytes = text.as_bytes();
    loop {
        let mut end = at;
        while let Some(&byte) = bytes.get(end) {
            if byte == b' ' {
                break;
            }
            end += 1;
        }
        if end == at {
            // The space that should not be there: the one at `at`, or for a trailing space, the
            // last byte.
            let space = if at < text.len() { at } else { at - 1 };
            return Err(TextError { at: space, problem: Problem::ExtraSpace });
        }
        let token = bytes.get(at..end).ok_or(TextError { at, problem: Problem::NotANumber })?;
        let (count, value) = take_token(token).map_err(|problem| TextError { at, problem })?;
        if count > MOST - len {
            return Err(TextError { at, problem: Problem::TooLong });
        }
        len += count;
        emit(len, value);
        if end == bytes.len() {
            return Ok(());
        }
        at = end + 1;
    }
}

fn all_ascii_digits(bytes: &[u8]) -> bool {
    for &b in bytes {
        if !b.is_ascii_digit() {
            return false;
        }
    }
    true
}

fn parse_u64_digits(bytes: &[u8]) -> Option<u64> {
    let mut out = 0u64;
    for &b in bytes {
        out = out.checked_mul(10)?.checked_add(u64::from(b - b'0'))?;
    }
    Some(out)
}

fn parse_usize_digits(bytes: &[u8]) -> Option<usize> {
    let mut out = 0usize;
    for &b in bytes {
        out = out.checked_mul(10)?.checked_add(usize::from(b - b'0'))?;
    }
    Some(out)
}

/// Decode one nonempty token as (repeat count, value).
fn take_token(token: &[u8]) -> Result<(usize, u64), Problem> {
    if let [b'0', b'*', count @ ..] = token {
        if count.is_empty() || !all_ascii_digits(count) {
            return Err(Problem::BadRun);
        }
        let count = parse_usize_digits(count).ok_or(Problem::TooLong)?;
        if count < LEAST_RUN {
            return Err(Problem::BadRun);
        }
        return Ok((count, 0));
    }
    if !all_ascii_digits(token) {
        return Err(if token.contains(&b'*') { Problem::BadRun } else { Problem::NotANumber });
    }
    Ok((1, parse_u64_digits(token).ok_or(Problem::TooLarge)?))
}

/// Why a tape's text was refused, and where.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TextError {
    /// The byte the problem starts at.
    pub at: usize,
    pub problem: Problem,
}

/// What is wrong with a tape's text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Problem {
    /// A token that is not decimal digits or a run.
    NotANumber,
    /// A value above `u64::MAX`.
    TooLarge,
    /// A `*` token that is not `0*n` with `n >= 2`.
    BadRun,
    /// A space before the first value, after the last, or beside another.
    ExtraSpace,
    /// More than `Tape::MOST_CHOICES` values, a run counting its length.
    TooLong,
}

impl core::fmt::Display for TextError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let problem = match self.problem {
            Problem::NotANumber => "not a decimal number or a run `0*n`",
            Problem::TooLarge => "a value above u64::MAX (18446744073709551615)",
            Problem::BadRun => "a run is written `0*n`, with n of 2 or more",
            Problem::ExtraSpace => {
                "one space goes between values, and none before the first or after the last"
            }
            Problem::TooLong => {
                "more values than a case draws (Tape::MOST_CHOICES, 1048576), a run counting its length"
            }
        };
        write!(f, "the tape's text at byte {}: {problem}", self.at)
    }
}

impl core::error::Error for TextError {}
