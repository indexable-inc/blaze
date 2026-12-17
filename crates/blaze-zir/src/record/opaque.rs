//! Parser events hidden under an opaque macro or attribute instruction. The outer
//! instruction owns the token span. The events keep only kinds and token counts.

use crate::syntax::wide;
use blaze_own::{Alloc, cap::Vec};
use parser::{Step, SyntaxKind};

pub(crate) const FLOAT_SPLIT: u64 = 1 << 16;
pub(crate) const ENDS_IN_DOT: u64 = 1 << 17;
pub(crate) const PARSE_ERROR: u64 = 1 << 18;

const RAW_RUN: u32 = 5 << 24;
const PAYLOAD: u32 = 0x00ff_ffff;

#[derive(Clone, Copy)]
pub(crate) enum OpaqueEvent {
    Enter(SyntaxKind),
    Token(SyntaxKind, u8),
    RawRun(u32),
    Exit,
    FloatSplit(bool),
    Error,
}

impl OpaqueEvent {
    /// Most tokens in an opaque input keep their raw kind and consume one word.
    /// Keep a count for those runs and the exact parser event for all other cases.
    pub(crate) fn push(
        events: &mut Vec<u32>, step: &Step<'_>, raw: Option<u32>,
    ) -> Result<(), blaze_own::AllocFailure> using alloc: Alloc<'_> {
        if matches!(*step, Step::Token { kind, n_input_tokens: 1 }
            if raw.is_some_and(|word| crate::body::valid_word(word) && parser::word_kind(word) == kind)) {
            if let Some(last) = events.last_mut().filter(|word| {
                (**word & !PAYLOAD) == RAW_RUN && (**word & PAYLOAD) < PAYLOAD
            }) {
                *last += 1;
            } else {
                events.try_push(RAW_RUN | 1).map_err(|r| r.why)?;
            }
        } else {
            events.try_push(Self::encode(step)).map_err(|r| r.why)?;
        }
        Ok(())
    }

    pub(crate) fn encode(step: &Step<'_>) -> u32 {
        match *step {
            Step::Enter { kind } => u32::from(u16::from(kind)),
            Step::Token { kind, n_input_tokens } => {
                (1 << 24) | (u32::from(n_input_tokens) << 16) | u32::from(u16::from(kind))
            }
            Step::Exit => 2 << 24,
            Step::FloatSplit { ends_in_dot } => (3 << 24) | u32::from(ends_in_dot),
            Step::Error { .. } => 4 << 24,
        }
    }

    pub(crate) fn decode(word: u32) -> Option<Self> {
        let [lo, hi, width, _] = word.to_le_bytes();
        let kind = u16::from_le_bytes([lo, hi]);
        match word >> 24 {
            0 if word == u32::from(kind) && kind < u16::from(SyntaxKind::__LAST) => {
                Some(Self::Enter(SyntaxKind::from(kind)))
            }
            1 if kind < u16::from(SyntaxKind::__LAST) && width != 0 => {
                Some(Self::Token(SyntaxKind::from(kind), width))
            }
            2 if word == 2 << 24 => Some(Self::Exit),
            3 if (word & PAYLOAD) <= 1 => Some(Self::FloatSplit(word & 1 != 0)),
            4 if word == 4 << 24 => Some(Self::Error),
            5 if word & PAYLOAD != 0 => Some(Self::RawRun(word & PAYLOAD)),
            _ => None,
        }
    }
}

/// Check a replay without allocating. The outer macro or attribute's own enter and
/// exit are implicit. Floats can implicitly end one or two of the inner nodes.
pub(crate) fn valid(events: &[u32], tokens: &[u32]) -> bool {
    let mut depth = 0usize;
    let mut at = 0usize;
    for &word in events {
        let Some(event) = OpaqueEvent::decode(word) else { return false };
        let (closes, consumes) = match event {
            OpaqueEvent::Enter(_) => {
                depth += 1;
                continue;
            }
            OpaqueEvent::Token(_, width) => (0, u32::from(width)),
            OpaqueEvent::RawRun(len) => (0, len),
            OpaqueEvent::Exit => (1, 0),
            OpaqueEvent::FloatSplit(ends_in_dot) => {
                if tokens
                    .get(at)
                    .map_or(true, |&word| !crate::body::valid_word(word) || parser::word_kind(word) != SyntaxKind::FLOAT_NUMBER)
                {
                    return false;
                }
                (if ends_in_dot { 1 } else { 2 }, 1)
            }
            OpaqueEvent::Error => continue,
        };
        let Some(next_depth) = depth.checked_sub(closes) else { return false };
        let Some(next) = at.checked_add(wide(consumes)).filter(|&next| next <= tokens.len())
        else {
            return false;
        };
        depth = next_depth;
        at = next;
    }
    depth == 0 && at == tokens.len()
}
