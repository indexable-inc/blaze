use core::alloc::Allocator;

pub(crate) use blaze_cli_records::covered::{
    BLOCK_UNPLACED, BlockHomes, Expanded, InBlock, InBlocksError, NoRoot, Root, Shown, Up, WRITTEN_UNPLACED,
    WrittenBy, WrittenPath, block_key, body_key, each_covered, in_blocks, place, root_of, walk_up, written_by,
    written_label, written_path,
};
use crate::work::Record;

/// Files the finding `code` + `prefix` + `text` of `rule` at `range` into `made`, once: two
/// owners of the file (a library and its test unit), or a body reached twice (see blaze_cli_records::covered),
/// that agree on it say it once.
pub(super) fn find_once<A: Allocator + Copy>(made: &mut Record<A>, rule: u16, range: (u32, u32), code: &str, prefix: &str, text: &str) {
    let said = made.findings.iter().any(|&(r, start, end, from, to)| {
        let Some(words) = made.messages.get(from..to) else { return false };
        r == rule
            && (start, end) == range
            && words.strip_prefix(code.as_bytes())
                .and_then(|rest| rest.strip_prefix(b"\x1f"))
                .and_then(|rest| rest.strip_prefix(prefix.as_bytes())) == Some(text.as_bytes())
    });
    if !said {
        made.find(rule, range, &[code, "\x1f", prefix, text]);
    }
}
