//! Resolve exporter layout into the line encoder's function ranges.

pub use crate::dwarf_core::{
    DebugFunctionLines, DebugLineFile, DebugLineInfo, DebugLineProgram, DebugLineRow,
    DebugLineSequence, DecodedLineTable, DwarfError, ResolvedLine, decode_debug_line, encode_debug_line,
};
use crate::dwarf_core::{FunctionRange, encode_placed};
use blaze_own::{Alloc, cap::Vec};
use crate::{input::Platform, layout::Placed};

/// Resolve functions after final placement. Folded functions share bytes, so their address uses
/// the canonical function's lines if present, or the lowest-symbol alias with lines otherwise.
pub fn encode_debug_line_for_layout(
    info: &DebugLineInfo<'_>,
    placed: &[Placed],
    platform: Platform,
    image_base: u64,
) -> Result<Vec<u8>, DwarfError> using alloc: Alloc<'_> {
    let min_inst_len = if platform.is_x86_64() { 1 } else { 4 };
    let ranges = placed.iter().map(|item| FunctionRange {
        symbol: item.symbol, at: item.at, len: item.len, folded: item.folded,
    });
    encode_placed(info, ranges, min_inst_len, image_base)
}
