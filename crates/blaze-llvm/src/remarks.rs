//! Strict YAML optimization remark parser for `blaze-opt` (`inline|always-inline` remarks).
//!
//! LLVM's `YAMLRemarkSerializer` emits one YAML document per remark:
//! ```yaml
//! --- !Passed
//! Pass:            inline
//! Name:            Inlined
//! Function:        __bz_root
//! Args:
//!   - String:          ''''
//!   - Callee:          __bz_o<64-hex>
//!   - String:          ''' inlined into '''
//!   - Caller:          __bz_root
//! ...
//! ```
//!
//! This parser fails CLOSED on any malformed, truncated, non-UTF-8, or oversized stream
//! (Rule 3, Rule 18): a dropped or unparseable inline remark would produce a stale code record.

#![blaze::sans_io]

use blaze_own::{AString, AVec, Alloc, String, Vec, planted::Planted};
use blaze_run::{CodeId, InstanceKey, parent::Read, tier::Inlined};

use crate::plant::OptPlant;

/// Maximum remark stream size accepted (16 MiB, rule 18).
pub const MOST_REMARKS_BYTES: usize = 16 << 20;

/// Maximum remark documents accepted in one compile job (rule 18).
pub const MOST_REMARKS: usize = 65_536;

/// Prefix of canonical offered callee symbols emitted by `lower.rs`.
pub const OFFERED_SYMBOL_PREFIX: &str = "__bz_o";

/// Domain-separated fact id for an inlined callee body (`Read::fact`).
pub fn body_fact_id(instance: InstanceKey) -> [u8; 32] {
    blaze_blake3::derive_key("blaze-llvm inlined body 1", &instance.0)
}

/// One offered callee entry needed to map `__bz_o<64-hex>` back to `(InstanceKey, CodeId)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OfferedEntry<'a> {
    pub instance: InstanceKey,
    pub code: CodeId,
    pub symbol: &'a str,
}

/// Parsed inlining facts extracted from the YAML remark stream.
#[derive(Debug, PartialEq, Eq)]
pub struct ParsedRemarks<'a> {
    /// Sorted, deduplicated inlined offered callees.
    pub inlined: AVec<'a, Inlined>,
    /// Matching read-list rows (`fact = body_fact_id(instance)`, `digest = code.0`), sorted by `fact`.
    pub reads: AVec<'a, Read>,
    /// Total remark documents validated in the stream.
    pub total_remarks: u32,
}

/// Why a YAML remark stream was refused (never skipped or approximated: Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RemarksError {
    NotUtf8,
    StreamTooLarge { len: usize, most: usize },
    TooManyRemarks { most: usize },
    UnknownTag { line: u32 },
    Malformed { line: u32, what: &'static str },
    Truncated { line: u32 },
    MissingField { line: u32, field: &'static str },
    UnknownOfferedCallee { line: u32 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum RemarkKind {
    Passed,
    Missed,
    Analysis,
    Failure,
}

/// Parses `bytes` as an LLVM YAML optimization remark stream and maps every inlined
/// offered callee (`Passed` from `inline` or `always-inline`) against `offered`.
pub fn parse_inlined_remarks<'a>(
    bytes: &[u8],
    offered: &[OfferedEntry<'_>],
    alloc: Alloc<'a>,
) -> Result<ParsedRemarks<'a>, RemarksError> {
    parse_inlined_remarks_planted(bytes, offered, blaze_own::planted::NoPlant, alloc)
}

/// Planted-bug seam of [`parse_inlined_remarks`] for stale-code controls (`OptPlant::DropInlinedRemark`).
pub fn parse_inlined_remarks_planted<'a, P: Planted<OptPlant>>(
    bytes: &[u8],
    offered: &[OfferedEntry<'_>],
    plant: P,
    alloc: Alloc<'a>,
) -> Result<ParsedRemarks<'a>, RemarksError> {
    if bytes.len() > MOST_REMARKS_BYTES {
        return Err(RemarksError::StreamTooLarge { len: bytes.len(), most: MOST_REMARKS_BYTES });
    }
    let text = core::str::from_utf8(bytes).map_err(|_| RemarksError::NotUtf8)?;

    let mut inlined: AVec<'a, Inlined> = Vec::new_in(alloc);
    let mut total_remarks: u32 = 0;

    let mut in_doc = false;
    let mut doc_start_line: u32 = 0;
    let mut doc_kind = RemarkKind::Analysis;
    let mut in_args = false;
    let mut pass_buf: AString<'a> = String::new_in(alloc);
    let mut has_pass = false;
    let mut has_name = false;
    let mut has_function = false;
    let mut callees: AVec<'a, (u32, AString<'a>)> = Vec::new_in(alloc);
    let mut scratch: AString<'a> = String::new_in(alloc);

    let mut line_no: u32 = 0;
    for raw_line in text.split('\n') {
        line_no = line_no.saturating_add(1);
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }

        if !in_doc {
            let Some(rest) = trimmed.strip_prefix("---") else {
                return Err(RemarksError::Malformed { line: line_no, what: "expected `--- !<Tag>` document header" });
            };
            let tag = rest.trim();
            doc_kind = parse_tag(tag, line_no)?;
            total_remarks = total_remarks.checked_add(1).ok_or(RemarksError::TooManyRemarks { most: MOST_REMARKS })?;
            if (total_remarks as usize) > MOST_REMARKS {
                return Err(RemarksError::TooManyRemarks { most: MOST_REMARKS });
            }
            in_doc = true;
            doc_start_line = line_no;
            in_args = false;
            pass_buf.clear();
            has_pass = false;
            has_name = false;
            has_function = false;
            callees.clear();
            continue;
        }

        if trimmed == "..." {
            finish_doc(
                doc_start_line,
                doc_kind,
                has_pass,
                pass_buf.as_str(),
                has_name,
                has_function,
                callees.as_slice(),
                offered,
                &mut inlined,
            )?;
            in_doc = false;
            in_args = false;
            continue;
        }

        if trimmed.starts_with("---") {
            // LLVM YAMLRemarkSerializer terminates every document with `...`; a new header
            // before `...` signals truncation or corruption.
            return Err(RemarksError::Truncated { line: line_no });
        }

        let indent = leading_spaces(line);
        if indent == 0 {
            in_args = false;
            let (key, val_raw) = split_kv(line, line_no)?;
            match key {
                "Pass" => {
                    scratch.clear();
                    unquote_yaml_scalar(val_raw, line_no, &mut scratch)?;
                    pass_buf.clear();
                    pass_buf.push_str(scratch.as_str());
                    has_pass = true;
                }
                "Name" => {
                    scratch.clear();
                    unquote_yaml_scalar(val_raw, line_no, &mut scratch)?;
                    has_name = true;
                }
                "Function" => {
                    scratch.clear();
                    unquote_yaml_scalar(val_raw, line_no, &mut scratch)?;
                    has_function = true;
                }
                "Args" => {
                    if !val_raw.is_empty() && val_raw != "[]" {
                        return Err(RemarksError::Malformed { line: line_no, what: "unexpected inline value for `Args:`" });
                    }
                    in_args = val_raw.is_empty();
                }
                "DebugLoc" | "Hotness" => {
                    // Valid optional LLVM remark metadata; validate scalar/flow-map balance.
                    validate_optional_value(val_raw, line_no)?;
                }
                _ => {
                    // Allow unknown top-level metadata keys only if well-formed scalar/flow value.
                    validate_optional_value(val_raw, line_no)?;
                }
            }
        } else if in_args {
            let after_indent = &line[indent..];
            if let Some(after_dash) = after_indent.strip_prefix('-') {
                let item = after_dash.trim_start();
                let (key, val_raw) = split_kv(item, line_no)?;
                scratch.clear();
                unquote_yaml_scalar(val_raw, line_no, &mut scratch)?;
                if key == "Callee" {
                    let sym = String::from_str_in(scratch.as_str(), alloc);
                    callees.push((line_no, sym));
                }
            } else {
                // Nested arg metadata such as `    DebugLoc: { File: ..., Line: ..., Column: ... }`.
                let (_key, val_raw) = split_kv(after_indent, line_no)?;
                validate_optional_value(val_raw, line_no)?;
            }
        } else {
            // Indented sub-key under top-level metadata such as multi-line `DebugLoc:`.
            let after_indent = &line[indent..];
            let (_key, val_raw) = split_kv(after_indent, line_no)?;
            validate_optional_value(val_raw, line_no)?;
        }
    }

    if in_doc {
        return Err(RemarksError::Truncated { line: line_no });
    }

    // Canonical order and deduplication (rule 25).
    inlined.sort_unstable();
    inlined.dedup();

    if plant.has(OptPlant::DropInlinedRemark) && !inlined.is_empty() {
        inlined.remove_shift(0);
    }

    let mut reads: AVec<'a, Read> = Vec::with_capacity_in(inlined.len(), alloc);
    for entry in inlined.iter() {
        reads.push(Read { fact: body_fact_id(entry.instance), digest: entry.code.0 });
    }
    reads.sort_unstable();
    reads.dedup();

    Ok(ParsedRemarks { inlined, reads, total_remarks })
}

#[allow(clippy::too_many_arguments)]
fn finish_doc<'a>(
    doc_line: u32,
    kind: RemarkKind,
    has_pass: bool,
    pass: &str,
    has_name: bool,
    has_function: bool,
    callees: &[(u32, AString<'a>)],
    offered: &[OfferedEntry<'_>],
    inlined: &mut AVec<'a, Inlined>,
) -> Result<(), RemarksError> {
    if !has_pass {
        return Err(RemarksError::MissingField { line: doc_line, field: "Pass" });
    }
    if !has_name {
        return Err(RemarksError::MissingField { line: doc_line, field: "Name" });
    }
    if !has_function {
        return Err(RemarksError::MissingField { line: doc_line, field: "Function" });
    }

    if kind != RemarkKind::Passed || (pass != "inline" && pass != "always-inline") {
        return Ok(());
    }

    for (line, callee) in callees {
        // Strip leading Mach-O underscore if LLVM emitted one in a remark.
        let sym = callee.as_str().strip_prefix('_').filter(|s| s.starts_with(OFFERED_SYMBOL_PREFIX)).unwrap_or(callee.as_str());
        if !sym.starts_with(OFFERED_SYMBOL_PREFIX) {
            continue;
        }
        let Some(found) = offered.iter().find(|entry| entry.symbol == sym) else {
            return Err(RemarksError::UnknownOfferedCallee { line: *line });
        };
        inlined.push(Inlined { instance: found.instance, code: found.code });
    }
    Ok(())
}

fn parse_tag(tag: &str, line: u32) -> Result<RemarkKind, RemarksError> {
    match tag {
        "!Passed" => Ok(RemarkKind::Passed),
        "!Missed" => Ok(RemarkKind::Missed),
        "!Analysis" | "!AnalysisFPCommute" | "!AnalysisAliasing" => Ok(RemarkKind::Analysis),
        "!Failure" => Ok(RemarkKind::Failure),
        _ => Err(RemarksError::UnknownTag { line }),
    }
}

fn leading_spaces(line: &str) -> usize {
    line.bytes().take_while(|&b| b == b' ').count()
}

fn split_kv(s: &str, line: u32) -> Result<(&str, &str), RemarksError> {
    let Some(colon) = s.find(':') else {
        return Err(RemarksError::Malformed { line, what: "expected `Key: Value`" });
    };
    let key = s[..colon].trim();
    if key.is_empty() {
        return Err(RemarksError::Malformed { line, what: "empty YAML key" });
    }
    let val = s[colon + 1..].trim();
    Ok((key, val))
}

fn validate_optional_value(val: &str, line: u32) -> Result<(), RemarksError> {
    if val.is_empty() {
        return Ok(());
    }
    if val.starts_with('{') {
        if !val.ends_with('}') {
            return Err(RemarksError::Malformed { line, what: "unterminated YAML flow map" });
        }
        return Ok(());
    }
    if val.starts_with('\'') || val.starts_with('"') {
        validate_quoted(val, line)?;
    }
    Ok(())
}

fn validate_quoted(val: &str, line: u32) -> Result<(), RemarksError> {
    let bytes = val.as_bytes();
    if bytes.len() < 2 {
        return Err(RemarksError::Malformed { line, what: "unterminated quoted scalar" });
    }
    match bytes[0] {
        b'\'' => {
            if *bytes.last().unwrap_or(&0) != b'\'' {
                return Err(RemarksError::Malformed { line, what: "unterminated single-quoted scalar" });
            }
            let mut i = 1;
            while i + 1 < bytes.len() {
                if bytes[i] == b'\'' {
                    if i + 2 < bytes.len() && bytes[i + 1] == b'\'' {
                        i += 2;
                        continue;
                    }
                    return Err(RemarksError::Malformed { line, what: "unescaped single quote inside scalar" });
                }
                i += 1;
            }
            Ok(())
        }
        b'"' => {
            if *bytes.last().unwrap_or(&0) != b'"' {
                return Err(RemarksError::Malformed { line, what: "unterminated double-quoted scalar" });
            }
            let mut i = 1;
            while i + 1 < bytes.len() {
                if bytes[i] == b'\\' {
                    if i + 2 >= bytes.len() {
                        return Err(RemarksError::Malformed { line, what: "dangling escape in double-quoted scalar" });
                    }
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    return Err(RemarksError::Malformed { line, what: "unescaped double quote inside scalar" });
                }
                i += 1;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn unquote_yaml_scalar(val: &str, line: u32, out: &mut AString<'_>) -> Result<(), RemarksError> {
    if val.is_empty() {
        return Ok(());
    }
    let bytes = val.as_bytes();
    if bytes[0] == b'\'' {
        validate_quoted(val, line)?;
        let inner = &val[1..val.len() - 1];
        let mut chars = inner.chars();
        while let Some(ch) = chars.next() {
            if ch == '\'' {
                // Validated as doubled `''`.
                let _ = chars.next();
                out.push('\'');
            } else {
                out.push(ch);
            }
        }
        return Ok(());
    }
    if bytes[0] == b'"' {
        validate_quoted(val, line)?;
        let inner = &val[1..val.len() - 1];
        let mut chars = inner.chars();
        while let Some(ch) = chars.next() {
            if ch == '\\' {
                match chars.next() {
                    Some('n') => out.push('\n'),
                    Some('r') => out.push('\r'),
                    Some('t') => out.push('\t'),
                    Some('\\') => out.push('\\'),
                    Some('"') => out.push('"'),
                    Some(other) => out.push(other),
                    None => return Err(RemarksError::Malformed { line, what: "dangling escape" }),
                }
            } else {
                out.push(ch);
            }
        }
        return Ok(());
    }
    out.push_str(val);
    Ok(())
}
