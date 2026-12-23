//! Count byte-pair tokens without constructing token IDs.
//!
//! Vocabulary and split rules from tiktoken-rs 0.12.1, assets/o200k_base.tiktoken
//! and src/tiktoken_ext/openai_public.rs (MIT, see LICENSE-tiktoken and LICENSE-tiktoken-rs).
//! Categories from regex-syntax 0.8.12 src/unicode_tables/general_category.rs
//! (see LICENSE-regex and LICENSE-UNICODE). This vocabulary uses Unicode 16.
#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![forbid(unsafe_code)]

mod categories;
mod split;

// Sort decoded tokens by bytes. A little-endian u32 offset per token plus an end
// offset points to records of little-endian u24 rank followed by the raw bytes.
const DATA: &[u8] = include_bytes!("o200k.bin");

fn offset(i: usize) -> usize {
    let p = i * 4;
    u32::from_le_bytes([DATA[p], DATA[p + 1], DATA[p + 2], DATA[p + 3]]) as usize
}

fn rank(bytes: &[u8]) -> Option<u32> {
    let mut low = 0;
    let mut high = offset(0) / 4 - 1;
    while low < high {
        let mid = (low + high) / 2;
        let p = offset(mid);
        match bytes.cmp(&DATA[p + 3..offset(mid + 1)]) {
            core::cmp::Ordering::Less => high = mid,
            core::cmp::Ordering::Greater => low = mid + 1,
            core::cmp::Ordering::Equal => return Some(u32::from_le_bytes([DATA[p], DATA[p + 1], DATA[p + 2], 0])),
        }
    }
    None
}

struct Merges<'a> {
    // Each live token starts at its byte index. Its end names the next token.
    links: blaze_own::Vec<(usize, usize), blaze_own::Alloc<'a>>,
    pending: blaze_own::Heap4<(u32, usize, usize), blaze_own::Alloc<'a>>,
}

impl Merges<'_> {
    fn offer(&mut self, bytes: &[u8], start: usize) {
        let next = self.links[start].1;
        if next < bytes.len() {
            let end = self.links[next].1;
            if let Some(r) = rank(&bytes[start..end]) {
                self.pending.push((r, start, end));
            }
        }
    }

    fn count(&mut self, bytes: &[u8]) -> usize {
        if bytes.len() == 1 || rank(bytes).is_some() {
            return 1;
        }
        self.links.clear();
        for i in 0..bytes.len() {
            self.links.push((i.saturating_sub(1), i + 1));
        }
        for i in 0..bytes.len() - 1 {
            self.offer(bytes, i);
        }
        let mut n = bytes.len();
        // Equal ranks merge leftmost first. A merge goes stale only if its
        // start was removed or its pair now spans more bytes.
        while let Some((_, start, end)) = self.pending.pop() {
            let (prev, next) = self.links[start];
            if next == bytes.len() || self.links[next].1 != end {
                continue;
            }
            self.links[start].1 = end;
            self.links[next].1 = bytes.len();
            if end < bytes.len() {
                self.links[end].0 = start;
            }
            n -= 1;
            if start > 0 {
                self.offer(bytes, prev);
            }
            self.offer(bytes, start);
        }
        n
    }
}

/// Count ordinary text, including special-token spellings as literal text.
/// Scratch is reused across pieces and bounded by the longest piece in bytes.
#[must_use]
pub fn o200k_count(mut text: &str, alloc: blaze_own::Alloc<'_>) -> usize {
    let mut merges = Merges {
        links: blaze_own::Vec::new_in(alloc),
        pending: blaze_own::Heap4::new_in(alloc),
    };
    let mut count = 0;
    while let Some((piece, rest)) = split::first(text) {
        count += merges.count(piece.as_bytes());
        text = rest;
    }
    count
}

#[cfg(test)]
mod tests {
    #[test]
    fn ordinary_counts() {
        let heap = blaze_own::testing::heap();
        assert!(super::o200k_count("<|endoftext|>", heap.alloc()) > 1);
        for (text, n) in [
            ("", 0),
            ("hello world", 2),
            ("antidisestablishmentarianism", 6),
            ("2 + 2 = 4", 7),
            ("お誕生日おめでとう", 8),
            ("1234567890", 4),
        ] {
            assert_eq!(super::o200k_count(text, heap.alloc()), n, "{text}");
        }
    }

    #[test]
    fn vocabulary() {
        assert_eq!(super::offset(199998), super::DATA.len());
        for i in 0..199998 {
            let p = super::offset(i);
            let token = &super::DATA[p + 3..super::offset(i + 1)];
            let r = u32::from_le_bytes([super::DATA[p], super::DATA[p + 1], super::DATA[p + 2], 0]);
            assert_eq!(super::rank(token), Some(r));
        }
    }
}
