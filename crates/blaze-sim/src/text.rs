//! A tape as text: what a failure prints and `BLAZE_SIM_TAPE` gives back. Values in decimal with
//! one space between, a run of two or more zeros as `0*n`, trailing zeros cut, so a shrunk tape
//! of a few choices that are not calm prints as a short line.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use crate::Root;
use crate::tape::Tape;

/// The fewest zeros written as a run `0*n`: a lone zero is shorter written `0` than `0*1`, so
/// `print` writes runs from two zeros on and `parse` takes no shorter run.
const LEAST_RUN: usize = 2;

/// What a run repeats, the part of a `0*n` token before its `*`: runs are of zeros only.
const RUN_OF: &str = "0";

/// [`Tape::MOST_CHOICES`] as a count of values.
#[expect(
    blaze::as_cast,
    reason = "u32 to usize widens: usize is at least 32 bits on every target blaze builds for, and std has no `From<u32>` for `usize`"
)]
const MOST: usize = Tape::MOST_CHOICES as usize;

/// A tape as text: its values in decimal, a space between, a run of `n >= 2` zeros as `0*n`,
/// trailing zeros cut. The empty tape is the empty string. The old form, a std `String`, kept
/// while its callers outside the crate move to [`write_tape`].
#[blaze::pure]
#[blaze::nonblocking]
pub fn print(values: &[u64]) -> String {
    print_runs(values, LEAST_RUN)
}

/// A tape as text ([`print`]'s form, the one home of it), written into `out`: allocates nothing
/// of its own, so a caller writes it into a buffer in its own allocator or straight to a report.
pub fn write_tape(out: &mut impl fmt::Write, values: &[u64]) -> fmt::Result {
    write_runs(out, values, LEAST_RUN)
}

/// Infallible [`write_tape`] into a [`blaze_own::String`].
pub(crate) fn write_tape_in<A: Allocator>(out: &mut blaze_own::String<A>, mut values: &[u64]) {
    while let Some((&0, rest)) = values.split_last() {
        values = rest;
    }
    let mut first = true;
    while let Some((&head, rest)) = values.split_first() {
        if !first {
            out.push(' ');
        }
        first = false;
        let zeros = values.iter().take_while(|&&v| v == 0).count();
        if zeros >= LEAST_RUN {
            out.push_str(RUN_OF);
            out.push('*');
            push_decimal_usize(out, zeros);
            values = values.get(zeros..).unwrap_or(&[]);
        } else {
            push_decimal_u64(out, head);
            values = rest;
        }
    }
}

fn push_decimal_usize<A: Allocator>(out: &mut blaze_own::String<A>, mut n: usize) {
    let mut buf = ['0'; 20];
    let mut len = 0usize;
    for slot in buf.iter_mut().rev() {
        *slot = digit_char_usize(n % 10);
        n /= 10;
        len += 1;
        if n == 0 {
            break;
        }
    }
    for &ch in buf.iter().skip(buf.len().saturating_sub(len)) {
        out.push(ch);
    }
}

fn push_decimal_u64<A: Allocator>(out: &mut blaze_own::String<A>, mut n: u64) {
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
        out.push(ch);
    }
}

const fn digit_char_usize(d: usize) -> char {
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
        _ => '9',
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
        _ => '9',
    }
}

/// `print`, writing a run of zeros as `0*n` from `least_run` zeros on. `print` is 2; a control
/// passes 1, the planted bug its test catches.
#[blaze::pure(trusted = "fmt::write of u64/usize into &mut String never blocks, suspends, or mutates ambient state")]
#[blaze::nonblocking(trusted = "fmt::write of u64/usize into &mut String never blocks")]
pub(crate) fn print_runs(values: &[u64], least_run: usize) -> String {
    let mut out = String::new();
    #[expect(clippy::let_underscore_must_use, reason = "writing to a `String` cannot fail")]
    let _ = write_runs(&mut out, values, least_run);
    out
}

/// `write_tape`, writing a run of zeros as `0*n` from `least_run` zeros on.
fn write_runs(out: &mut impl fmt::Write, values: &[u64], least_run: usize) -> fmt::Result {
    let mut kept = values.len();
    while kept > 0 && values[kept - 1] == 0 {
        kept -= 1;
    }
    let values = &values[..kept];
    let mut at = 0;
    // Each turn writes one token and moves past at least one value.
    while at < values.len() {
        if at > 0 {
            out.write_char(' ')?;
        }
        let mut zeros = 0;
        while at + zeros < values.len() && values[at + zeros] == 0 {
            zeros += 1;
        }
        if zeros >= least_run {
            write!(out, "{RUN_OF}*{zeros}")?;
            at += zeros;
        } else {
            write!(out, "{}", values[at])?;
            at += 1;
        }
    }
    Ok(())
}

/// The inverse, strict: one space between tokens, no leading or trailing space, `0*n` only with
/// `n >= 2`, no other run form. The old form, a std `Vec`, kept while its callers outside the
/// crate move to [`parse_in`].
#[blaze::pure]
#[blaze::nonblocking]
pub fn parse(text: &str) -> Result<Vec<u64>, TextError> {
    parse_in(text, Root::default()).map(|values| values.to_vec())
}

/// [`parse`], the values in a list in `alloc`.
#[blaze::pure]
#[blaze::nonblocking]
pub fn parse_in<A: Allocator>(text: &str, alloc: A) -> Result<blaze_own::Vec<u64, A>, TextError> {
    let mut values = blaze_own::Vec::new_in(alloc);
    if text.is_empty() {
        return Ok(values);
    }
    let bytes = text.as_bytes();
    let mut at = 0;
    loop {
        let mut end = at;
        while end < bytes.len() && bytes[end] != b' ' {
            end += 1;
        }
        let token = &text[at..end];
        if token.is_empty() {
            // The space that should not be there: the one at `at`, or for a trailing space, the
            // last byte.
            let space = if at < text.len() { at } else { at - 1 };
            return Err(TextError { at: space, problem: Problem::ExtraSpace });
        }
        take_token(token, &mut values).map_err(|problem| TextError { at, problem })?;
        if end == bytes.len() {
            break;
        }
        at = end + 1;
    }
    Ok(values)
}

fn all_ascii_digits(text: &str) -> bool {
    for &b in text.as_bytes() {
        if !b.is_ascii_digit() {
            return false;
        }
    }
    true
}

fn parse_u64_digits(text: &str) -> Option<u64> {
    let mut out = 0u64;
    for &b in text.as_bytes() {
        out = out.checked_mul(10)?.checked_add(u64::from(b - b'0'))?;
    }
    Some(out)
}

fn parse_usize_digits(text: &str) -> Option<usize> {
    let mut out = 0usize;
    for &b in text.as_bytes() {
        out = out.checked_mul(10)?.checked_add(usize::from(b - b'0'))?;
    }
    Some(out)
}

/// Appends what one token (not empty) stands for to `values`: a run's zeros or one value; or
/// why the token is refused.
fn take_token<A: Allocator>(token: &str, values: &mut blaze_own::Vec<u64, A>) -> Result<(), Problem> {
    let bytes = token.as_bytes();
    let mut star = None;
    for i in 0..bytes.len() {
        if bytes[i] == b'*' {
            star = Some(i);
            break;
        }
    }
    match star {
        Some(i) => take_run(&token[..i], &token[i + 1..], values),
        None => take_value(token, values),
    }
}

/// Appends the zeros of the run `{zero}*{count}`: `zero` is `0`, `count` decimal digits of at
/// least `LEAST_RUN`, and the tape stays within `MOST` values.
fn take_run<A: Allocator>(zero: &str, count: &str, values: &mut blaze_own::Vec<u64, A>) -> Result<(), Problem> {
    if zero != RUN_OF || count.is_empty() || !all_ascii_digits(count) {
        return Err(Problem::BadRun);
    }
    let Some(count) = parse_usize_digits(count) else {
        return Err(Problem::TooLong);
    };
    if count < LEAST_RUN {
        return Err(Problem::BadRun);
    }
    // `values` never holds more than `MOST`, so the difference does not wrap.
    if count > MOST - values.len() {
        return Err(Problem::TooLong);
    }
    values.resize(values.len() + count, 0);
    Ok(())
}

/// Appends the value `token` spells in decimal, while the tape holds fewer than `MOST` values.
fn take_value<A: Allocator>(token: &str, values: &mut blaze_own::Vec<u64, A>) -> Result<(), Problem> {
    if !all_ascii_digits(token) {
        return Err(Problem::NotANumber);
    }
    let Some(value) = parse_u64_digits(token) else {
        return Err(Problem::TooLarge);
    };
    if values.len() == MOST {
        return Err(Problem::TooLong);
    }
    values.push(value);
    Ok(())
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
