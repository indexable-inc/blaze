//! Git's protocol version 2 over smart HTTP (`gitprotocol-v2`): the capability advertisement,
//! `ls-refs` and `fetch` with `deepen`, each a request body to POST and a parser of its answer.
//! Bytes in, bytes out: the driver ([`crate::fetch`]) moves them.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::Vec;

use crate::{
    oid::Oid,
    pkt::{self, Lines, Pkt, PktWhy},
};

/// The client's name, sent as `agent=`.
pub const AGENT: &[u8] = b"agent=blaze\n";

fn record(payload: &[u8]) -> Result<&[u8], PktWhy> {
    let line = pkt::text(payload);
    if line.is_empty() || line.iter().any(|b| b.is_ascii_control()) {
        return Err(PktWhy::Unexpected);
    }
    if line.starts_with(b"ERR ") {
        return Err(PktWhy::Remote);
    }
    Ok(line)
}

/// What the server's v2 advertisement must offer: `ls-refs`, and `fetch` with `shallow`.
pub fn check_advertisement(body: &[u8]) -> Result<(), PktWhy> {
    let mut lines = Lines::new(body);
    // Smart HTTP may open with `# service=git-upload-pack` and a flush (git-http-backend does).
    let mut first = lines.expect_line()?;
    if matches!(first, Pkt::Data(line) if pkt::text(line) == b"# service=git-upload-pack") {
        if lines.expect_line()? != Pkt::Flush {
            return Err(PktWhy::Unexpected);
        }
        first = lines.expect_line()?;
    }
    if !matches!(first, Pkt::Data(line) if pkt::text(line) == b"version 2") {
        return Err(PktWhy::Unexpected);
    }
    let (mut ls_refs, mut shallow) = (false, false);
    loop {
        match lines.expect_line()? {
            Pkt::Flush => break,
            Pkt::Data(cap) => {
                let cap = record(cap)?;
                if cap.starts_with(b"object-format=") && cap != b"object-format=sha1" {
                    return Err(PktWhy::Unexpected);
                }
                if cap == b"ls-refs" || cap.starts_with(b"ls-refs=") {
                    ls_refs = true;
                }
                if let Some(features) = cap.strip_prefix(b"fetch=") {
                    shallow |= features.split(|&b| b == b' ').any(|f| f == b"shallow");
                }
            }
            Pkt::Delim | Pkt::End => return Err(PktWhy::Unexpected),
        }
    }
    match ls_refs && shallow && lines.offset() == body.len() {
        true => Ok(()),
        false => Err(PktWhy::Unexpected),
    }
}

/// The `ls-refs` request for refs whose names start with one of `prefixes`, peeled.
pub fn ls_refs<B: Allocator>(prefixes: &[&str], out: &mut Vec<u8, B>) -> Result<(), PktWhy> {
    pkt::append(out, |out| {
        pkt::data(b"command=ls-refs\n", out)?;
        pkt::data(AGENT, out)?;
        pkt::data(b"object-format=sha1\n", out)?;
        pkt::delim(out)?;
        pkt::data(b"peel\n", out)?;
        pkt::data(b"symrefs\n", out)?;
        for prefix in prefixes {
            if prefix.bytes().any(|b| b.is_ascii_control() || b == b' ') {
                return Err(PktWhy::Unexpected);
            }
            pkt::line(&[b"ref-prefix ", prefix.as_bytes(), b"\n"], out)?;
        }
        pkt::flush(out)
    })
}

/// Read the complete `ls-refs` answer once, preferring earlier names regardless of
/// the server's order. A truncated or ambiguous reply cannot select a commit.
pub fn find_ref<const N: usize>(body: &[u8], names: [&str; N]) -> Result<Option<Oid>, PktWhy> {
    let mut lines = Lines::new(body);
    let mut found = [None; N];
    loop {
        match lines.expect_line()? {
            Pkt::Flush => {
                if lines.offset() != body.len() {
                    return Err(PktWhy::Unexpected);
                }
                return Ok(found.into_iter().flatten().next());
            }
            Pkt::Data(line) => {
                let line = record(line)?;
                let mut parts = line.split(|&b| b == b' ');
                let oid = parts.next().and_then(Oid::parse_hex).ok_or(PktWhy::Unexpected)?;
                let refname = parts.next().filter(|name| !name.is_empty()).ok_or(PktWhy::Unexpected)?;
                let Some(index) = names.iter().position(|name| name.as_bytes() == refname) else {
                    continue;
                };
                if found[index].is_some() {
                    return Err(PktWhy::Unexpected);
                }
                let mut peeled = parts.filter_map(|attr| attr.strip_prefix(b"peeled:"));
                found[index] = Some(match peeled.next() {
                    Some(hex) => Oid::parse_hex(hex).ok_or(PktWhy::Unexpected)?,
                    None => oid,
                });
                if peeled.next().is_some() {
                    return Err(PktWhy::Unexpected);
                }
            }
            Pkt::Delim | Pkt::End => return Err(PktWhy::Unexpected),
        }
    }
}

/// The `fetch` request for `want` and its history to `depth` commits, all in one round
/// (`done`), so the answer is the pack and the shallow list, no negotiation.
pub fn fetch<B: Allocator>(want: Oid, depth: u32, out: &mut Vec<u8, B>) -> Result<(), PktWhy> {
    if depth == 0 {
        return Err(PktWhy::Unexpected);
    }
    pkt::append(out, |out| {
        pkt::data(b"command=fetch\n", out)?;
        pkt::data(AGENT, out)?;
        pkt::data(b"object-format=sha1\n", out)?;
        pkt::delim(out)?;
        pkt::line(&[b"want ", &want.hex(), b"\n"], out)?;
        let mut digits = [0u8; 10];
        pkt::line(&[b"deepen ", decimal(depth, &mut digits), b"\n"], out)?;
        pkt::data(b"ofs-delta\n", out)?;
        pkt::data(b"no-progress\n", out)?;
        pkt::data(b"done\n", out)?;
        pkt::flush(out)
    })
}

fn header<'a>(lines: &mut Lines<'a>) -> Result<&'a [u8], PktWhy> {
    match lines.expect_line()? {
        Pkt::Data(line) => record(line),
        Pkt::Flush | Pkt::Delim | Pkt::End => Err(PktWhy::Unexpected),
    }
}

/// The pack in a complete `fetch` answer. Optional sections occur once, in wire order.
pub fn fetched_pack<B: Allocator>(body: &[u8], most: u64, out: &mut Vec<u8, B>) -> Result<(), PktWhy> {
    let mut lines = Lines::new(body);
    let mut section = header(&mut lines)?;
    // Multi-round clients may receive a pack in the round that reports ready.
    if section == b"acknowledgments" {
        loop {
            let line = header(&mut lines)?;
            if line == b"ready" {
                break;
            }
            line.strip_prefix(b"ACK ").and_then(Oid::parse_hex).ok_or(PktWhy::Unexpected)?;
        }
        if lines.expect_line()? != Pkt::Delim {
            return Err(PktWhy::Unexpected);
        }
        section = header(&mut lines)?;
    }
    for name in [b"shallow-info".as_slice(), b"wanted-refs".as_slice()] {
        if section == name {
            loop {
                let line = match lines.expect_line()? {
                    Pkt::Delim => break,
                    Pkt::Data(payload) => record(payload)?,
                    Pkt::Flush | Pkt::End => return Err(PktWhy::Unexpected),
                };
                let hex = if name == b"shallow-info" {
                    line.strip_prefix(b"shallow ").or_else(|| line.strip_prefix(b"unshallow "))
                } else {
                    let mut parts = line.split(|&b| b == b' ');
                    let id = parts.next();
                    if parts.next().is_none_or(|reference| reference.is_empty()) || parts.next().is_some() {
                        return Err(PktWhy::Unexpected);
                    }
                    id
                };
                hex.and_then(Oid::parse_hex).ok_or(PktWhy::Unexpected)?;
            }
            section = header(&mut lines)?;
        }
    }
    if section != b"packfile" {
        return Err(PktWhy::Unexpected);
    }
    let start = out.len();
    pkt::sideband(&mut lines, most, out)?;
    if start == out.len() {
        return Err(PktWhy::Truncated);
    }
    Ok(())
}

fn decimal(mut value: u32, buf: &mut [u8; 10]) -> &[u8] {
    let mut at = buf.len();
    loop {
        at -= 1;
        buf[at] = b'0' + (value % 10).to_le_bytes()[0];
        value /= 10;
        if value == 0 {
            return &buf[at..];
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Lines, Oid, Pkt, PktWhy, Vec, check_advertisement, fetch, fetched_pack, ls_refs};

    #[test]
    fn control_lines_consume_four_bytes_and_reserved_lengths_fail() {
        let mut lines = Lines::new(b"00000001000200040003");
        assert_eq!(lines.expect_line(), Ok(Pkt::Flush));
        assert_eq!(lines.expect_line(), Ok(Pkt::Delim));
        assert_eq!(lines.expect_line(), Ok(Pkt::End));
        assert_eq!(lines.expect_line(), Ok(Pkt::Data(b"")));
        assert_eq!(lines.expect_line(), Err(PktWhy::Length));
        assert_eq!(lines.offset(), 16);
        assert_eq!(Lines::new(b"fff1").expect_line(), Err(PktWhy::Length));
    }

    #[test]
    fn incomplete_messages_preserve_the_output_prefix() {
        let mut out = Vec::new_in(blaze_own::testing::heap().alloc());
        out.extend_from_slice(b"prefix");
        assert_eq!(ls_refs(&["HEAD", "bad\nref"], &mut out), Err(PktWhy::Unexpected));
        assert_eq!(fetch(Oid([1; 20]), 0, &mut out), Err(PktWhy::Unexpected));
        let cases: [(&[u8], PktWhy); 7] = [
            (b"000dpackfile\n0006\x01x0002", PktWhy::Unexpected),
            (b"000dpackfile\n0006\x01x00000000", PktWhy::Unexpected),
            (b"000dpackfile\n0006\x01x0005\x03", PktWhy::Remote),
            (b"000dpackfile\n0006\x01x", PktWhy::Truncated),
            (b"000dpackfile\n0006\x01x0006\x01y0000", PktWhy::Length),
            (b"000dpackfile\n0005\x020000", PktWhy::Truncated),
            (b"0007bad0001000dpackfile\n0006\x01x0000", PktWhy::Unexpected),
        ];
        for (body, why) in cases {
            assert_eq!(fetched_pack(body, 7, &mut out), Err(why));
            assert_eq!(out.as_slice(), b"prefix");
        }
    }

    #[test]
    fn advertisement_ends_at_its_flush_and_must_support_sha1() {
        assert_eq!(check_advertisement(b"000eversion 2\n000cls-refs\n0012fetch=shallow\n0000"), Ok(()));
        assert_eq!(
            check_advertisement(b"000eversion 2\n000cls-refs\n0012fetch=shallow\n00000000"),
            Err(PktWhy::Unexpected)
        );
        assert_eq!(
            check_advertisement(b"000eversion 2\n000cls-refs\n0012fetch=shallow\n0019object-format=sha256\n0000"),
            Err(PktWhy::Unexpected)
        );
    }
}
