//! Terminal queries (cursor position, device attributes, colours, ...) are answered by the daemon
//! from its own emulator and stripped from the output stream. That way agents started with no
//! client attached don't hang waiting for a reply, and attached terminals never answer twice.
#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, DropWith, cap::Vec, replace_linear};

pub struct Filtered<'a> {
    /// Output with queries removed, to broadcast to clients.
    pub out: Vec<u8>,
    /// Replies to write back to the PTY.
    pub replies: Vec<u8>,
    alloc: Alloc<'a>,
}

impl Drop for Filtered<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.replies, Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.out, Vec::new()).drop_with(self.alloc);
    }
}

/// Feed `chunk` through the emulator, splitting at each recognised query so it is answered with the cursor exactly
/// where the app asked. blaze-vt answers each query itself (configured in harness-vt to give the replies the daemon
/// always gave); anything it would answer that is not stripped here is left to the attached client, as before.
pub fn filter<'a>(chunk: &[u8], term: &mut harness_vt::Term, alloc: Alloc<'a>) -> Result<Filtered<'a>, AllocFailure> {
    let mut filtered = Filtered { out: Vec::new(), replies: Vec::new(), alloc };
    with alloc = alloc { filtered.out.try_reserve_exact(chunk.len().min(64 * 1024)) }?;
    let mut start = 0;
    let mut i = 0;
    while let Some(&byte) = chunk.get(i) {
        if byte == 0x1b {
            let rest = chunk.get(i..).unwrap_or_default();
            if let Some(q) = query_len(rest).and_then(|len| rest.get(..len)) {
                let seg = chunk.get(start..i).unwrap_or_default();
                term.feed(seg);
                with alloc = alloc { filtered.out.try_extend_from_slice(seg) }?;
                term.query(q, |reply| {
                    // Clients send legacy keys. Suppress the kitty keyboard reply.
                    if q == b"\x1b[?u" {
                        Ok(())
                    } else {
                        with alloc = alloc { filtered.replies.try_extend_from_slice(reply) }
                    }
                })?;
                i += q.len();
                start = i;
                continue;
            }
        }
        i += 1;
    }
    let seg = chunk.get(start..).unwrap_or_default();
    term.feed(seg);
    with alloc = alloc { filtered.out.try_extend_from_slice(seg) }?;
    Ok(filtered)
}

const FIXED: &[&[u8]] = &[
    b"\x1b[6n", b"\x1b[?6n", b"\x1b[5n", b"\x1b[c", b"\x1b[0c", b"\x1b[>c", b"\x1b[>0c", b"\x1b[?u",
    b"\x1b[18t", b"\x1b[14t", b"\x1b[16t", b"\x1b[>q", b"\x1b[>0q",
    b"\x1b]10;?\x1b\\", b"\x1b]10;?\x07", b"\x1b]11;?\x1b\\", b"\x1b]11;?\x07", b"\x1b]12;?\x1b\\", b"\x1b]12;?\x07",
    // The appearance (dark or light), which picks the Ghostty theme's half the colours above come from.
    b"\x1b[?996n",
];

fn query_len(s: &[u8]) -> Option<usize> {
    if let Some(p) = FIXED.iter().find(|p| s.starts_with(p)) {
        return Some(p.len());
    }
    // OSC 4 palette queries: ESC ] 4 ; <index> ; ? [; <index> ; ?]... then BEL or ST.
    if let Some(mut rest) = s.strip_prefix(b"\x1b]4;") {
        loop {
            let digits = rest.iter().take_while(|b| b.is_ascii_digit()).count();
            if digits == 0 {
                return None;
            }
            rest = rest.get(digits..)?.strip_prefix(b";?")?;
            if let Some(after) = rest.strip_prefix(b";") {
                rest = after;
                continue;
            }
            let end = if rest.starts_with(b"\x07") {
                1
            } else if rest.starts_with(b"\x1b\\") {
                2
            } else {
                break;
            };
            return Some(s.len() - rest.len() + end);
        }
    }
    // DECRQM: ESC [ ? <digits> $ p
    if let Some(rest) = s.strip_prefix(b"\x1b[?") {
        let digits = rest.iter().take_while(|b| b.is_ascii_digit()).count();
        if digits > 0 && rest.get(digits..)?.starts_with(b"$p") {
            return Some(3 + digits + 2);
        }
    }
    None
}
