#![blaze::spelling_table = "syntactic witness-free core/ptr/slice callee spellings recognized before body resolution in poly_canon"]

//! Spelling table for `poly_canon::match_special_witness_free_plan`.
//!
//! Kept isolated under `#![blaze::spelling_table]` so token-level witness-free wrapper
//! recognition (before body resolution / `check_one`) has one explicit home.

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum WitnessCalleeSpelling {
    FromRawParts,
    SliceFromRawParts,
    SliceFromRawPartsMut,
    CopyPtr,
    WriteBytes,
}

pub(crate) fn classify_witness_callee(spelling: &str) -> Option<WitnessCalleeSpelling> {
    match spelling {
        "from_raw_parts" | "from_raw_parts_mut" => Some(WitnessCalleeSpelling::FromRawParts),
        "slice_from_raw_parts" => Some(WitnessCalleeSpelling::SliceFromRawParts),
        "slice_from_raw_parts_mut" => Some(WitnessCalleeSpelling::SliceFromRawPartsMut),
        "copy_nonoverlapping" | "copy" => Some(WitnessCalleeSpelling::CopyPtr),
        "write_bytes" => Some(WitnessCalleeSpelling::WriteBytes),
        _ => None,
    }
}
