//! Comprehensive unit & fuzz-safety tests for `bfind-extract`.

use blaze_deflate::{Level, zlib};
use blaze_int::Int;
use blaze_own::{Heap, SharedAlloc, String as OwnString, Vec as OwnVec};

use crate::code::{CodeLang, SymbolKind, extract_code_symbols};
use crate::media::{
    MediaError, cosine_similarity, extract_image_metadata, extract_jpeg_metadata,
    extract_mp4_metadata, extract_png_metadata, extract_video_metadata, extract_webm_metadata,
    format_timestamp_ms, parse_subtitles, visual_descriptor_rgba,
};
use crate::pdf::{PdfLimits, PdfWarning, extract_pdf};

fn test_alloc() -> SharedAlloc<'static> {
    Heap::process().shared()
}

fn has_symbol(
    syms: &[crate::code::CodeSymbol<'_>],
    kind: SymbolKind,
    name: &str,
    line_no: u32,
) -> bool {
    syms.iter()
        .any(|s| s.kind == kind && s.name.as_str() == name && s.line_no == line_no)
}

// ============================================================================
// 1. Code symbol extractor tests
// ============================================================================

#[test]
fn code_lang_extension_detection() {
    assert_eq!(CodeLang::from_extension("rs"), Some(CodeLang::Rust));
    assert_eq!(CodeLang::from_extension(".RS"), Some(CodeLang::Rust));
    assert_eq!(CodeLang::from_extension(".tsx"), Some(CodeLang::JsTs));
    assert_eq!(CodeLang::from_extension("mjs"), Some(CodeLang::JsTs));
    assert_eq!(CodeLang::from_extension("py"), Some(CodeLang::Python));
    assert_eq!(CodeLang::from_extension(".go"), Some(CodeLang::Go));
    assert_eq!(CodeLang::from_extension("hpp"), Some(CodeLang::Cpp));
    assert_eq!(CodeLang::from_extension("zsh"), Some(CodeLang::Shell));
    assert_eq!(CodeLang::from_extension("pdf"), None);
}

#[test]
fn code_extract_rust_skips_comments_strings_and_handles_lifetimes() {
    let alloc = test_alloc();
    let src = br##"use blaze_own::{SharedAlloc, Vec};
// fn ignored_in_line_comment() {}
/*
   struct IgnoredInBlock {}
   /* enum IgnoredNested {} */
*/
pub const MAX_ITEMS: usize = 64;
pub const fn helper<'a>(ch: char) -> &'a str {
    let _q = '\'';
    let _s = "fn ignored_in_string() {}";
    let _r = r#"struct IgnoredInRaw {}"#;
    ""
}
pub struct Index<'a> { pub name: &'a str }
pub enum Mode { Fast, Slow }
pub trait Searcher { fn run(&self); }
pub type DocId = u32;
impl<'a> Index<'a> {
    pub async fn query(&self) {}
}
impl<'a> Searcher for Index<'a> {
    fn run(&self) {}
}
"##;
    let syms = extract_code_symbols(src, CodeLang::Rust, 64, alloc);
    assert!(has_symbol(&syms, SymbolKind::Import, "blaze_own", 1));
    assert!(has_symbol(&syms, SymbolKind::Const, "MAX_ITEMS", 7));
    assert!(has_symbol(&syms, SymbolKind::Fn, "helper", 8));
    assert!(has_symbol(&syms, SymbolKind::Struct, "Index", 14));
    assert!(has_symbol(&syms, SymbolKind::Enum, "Mode", 15));
    assert!(has_symbol(&syms, SymbolKind::Trait, "Searcher", 16));
    assert!(has_symbol(&syms, SymbolKind::Fn, "run", 16));
    assert!(has_symbol(&syms, SymbolKind::Type, "DocId", 17));
    assert!(has_symbol(&syms, SymbolKind::Impl, "Index", 18));
    assert!(has_symbol(&syms, SymbolKind::Fn, "query", 19));
    assert!(has_symbol(&syms, SymbolKind::Impl, "Searcher for Index", 21));

    // Must not extract anything from comments or strings.
    for sym in syms.iter() {
        assert!(!sym.name.as_str().contains("ignored"), "unexpected: {:?}", sym);
        assert!(!sym.name.as_str().contains("Ignored"), "unexpected: {:?}", sym);
    }
}

#[test]
fn code_extract_jsts_python_go_cpp_shell() {
    let alloc = test_alloc();

    let ts = br#"import { foo } from "./bar";
// function fakeComment() {}
export interface User { id: string }
export type UserId = string;
export enum Role { Admin, Guest }
export class Service {
  run() {}
}
export async function fetchUser(id: UserId) {
  const txt = `class FakeTemplate {}`;
  return txt;
}
export const computeHash = async (x: string): Promise<string> => x;
export const API_LIMIT = 100;
"#;
    let ts_syms = extract_code_symbols(ts, CodeLang::JsTs, 64, alloc);
    assert!(has_symbol(&ts_syms, SymbolKind::Import, "./bar", 1));
    assert!(has_symbol(&ts_syms, SymbolKind::Interface, "User", 3));
    assert!(has_symbol(&ts_syms, SymbolKind::Type, "UserId", 4));
    assert!(has_symbol(&ts_syms, SymbolKind::Enum, "Role", 5));
    assert!(has_symbol(&ts_syms, SymbolKind::Class, "Service", 6));
    assert!(has_symbol(&ts_syms, SymbolKind::Fn, "fetchUser", 9));
    assert!(has_symbol(&ts_syms, SymbolKind::Fn, "computeHash", 13));
    assert!(has_symbol(&ts_syms, SymbolKind::Const, "API_LIMIT", 14));
    assert!(!ts_syms.iter().any(|s| s.name.as_str().contains("Fake") || s.name.as_str().contains("fake")));

    let py = br#"import os
from pathlib import Path
# def fake_comment(): pass
"""
class FakeDocstring:
    pass
"""
MAX_RETRIES = 5
class Worker:
    async def process(self):
        return 1
def top_fn():
    pass
"#;
    let py_syms = extract_code_symbols(py, CodeLang::Python, 64, alloc);
    assert!(has_symbol(&py_syms, SymbolKind::Import, "os", 1));
    assert!(has_symbol(&py_syms, SymbolKind::Import, "pathlib", 2));
    assert!(has_symbol(&py_syms, SymbolKind::Const, "MAX_RETRIES", 8));
    assert!(has_symbol(&py_syms, SymbolKind::Class, "Worker", 9));
    assert!(has_symbol(&py_syms, SymbolKind::Fn, "process", 10));
    assert!(has_symbol(&py_syms, SymbolKind::Fn, "top_fn", 12));
    assert!(!py_syms.iter().any(|s| s.name.as_str().contains("Fake") || s.name.as_str().contains("fake")));

    let go = br#"package main
import (
    "fmt"
    "net/http"
)
const (
    DefaultPort = 8080
    MaxConns    = 128
)
type Server struct { port int }
type Handler interface { Serve() }
type Alias int
func (s *Server) Start() {}
func main() {}
"#;
    let go_syms = extract_code_symbols(go, CodeLang::Go, 64, alloc);
    assert!(has_symbol(&go_syms, SymbolKind::Import, "fmt", 3));
    assert!(has_symbol(&go_syms, SymbolKind::Import, "net/http", 4));
    assert!(has_symbol(&go_syms, SymbolKind::Const, "DefaultPort", 7));
    assert!(has_symbol(&go_syms, SymbolKind::Const, "MaxConns", 8));
    assert!(has_symbol(&go_syms, SymbolKind::Struct, "Server", 10));
    assert!(has_symbol(&go_syms, SymbolKind::Interface, "Handler", 11));
    assert!(has_symbol(&go_syms, SymbolKind::Type, "Alias", 12));
    assert!(has_symbol(&go_syms, SymbolKind::Fn, "Start", 13));
    assert!(has_symbol(&go_syms, SymbolKind::Fn, "main", 14));

    let cpp = br#"#include <vector>
#include "engine.h"
#define MAX_BUF 1024
struct Vec3 { float x, y, z; };
class Engine {
    int tick(int dt) const { return dt; }
};
enum class Stage { Init, Run };
using NodeId = unsigned int;
typedef unsigned long ByteCount;
int compute_sum(int a, int b) {
    if (a > 0) { return a + b; }
    return b;
}
"#;
    let cpp_syms = extract_code_symbols(cpp, CodeLang::Cpp, 64, alloc);
    assert!(has_symbol(&cpp_syms, SymbolKind::Import, "vector", 1));
    assert!(has_symbol(&cpp_syms, SymbolKind::Import, "engine.h", 2));
    assert!(has_symbol(&cpp_syms, SymbolKind::Const, "MAX_BUF", 3));
    assert!(has_symbol(&cpp_syms, SymbolKind::Struct, "Vec3", 4));
    assert!(has_symbol(&cpp_syms, SymbolKind::Class, "Engine", 5));
    assert!(has_symbol(&cpp_syms, SymbolKind::Fn, "tick", 6));
    assert!(has_symbol(&cpp_syms, SymbolKind::Enum, "Stage", 8));
    assert!(has_symbol(&cpp_syms, SymbolKind::Type, "NodeId", 9));
    assert!(has_symbol(&cpp_syms, SymbolKind::Type, "ByteCount", 10));
    assert!(has_symbol(&cpp_syms, SymbolKind::Fn, "compute_sum", 11));
    assert!(!cpp_syms.iter().any(|s| s.name.as_str() == "if"));

    let sh = br#"#!/usr/bin/env bash
# function ignored_comment() {}
source ./common.sh
. /etc/profile
export BUILD_ENV=release
readonly VERSION=2
declare -r SECRET_KEY=abc
function deploy_app {
    echo "function ignored_string"
}
build_all() {
    true
}
"#;
    let sh_syms = extract_code_symbols(sh, CodeLang::Shell, 64, alloc);
    assert!(has_symbol(&sh_syms, SymbolKind::Import, "./common.sh", 3));
    assert!(has_symbol(&sh_syms, SymbolKind::Import, "/etc/profile", 4));
    assert!(has_symbol(&sh_syms, SymbolKind::Const, "BUILD_ENV", 5));
    assert!(has_symbol(&sh_syms, SymbolKind::Const, "VERSION", 6));
    assert!(has_symbol(&sh_syms, SymbolKind::Const, "SECRET_KEY", 7));
    assert!(has_symbol(&sh_syms, SymbolKind::Fn, "deploy_app", 8));
    assert!(has_symbol(&sh_syms, SymbolKind::Fn, "build_all", 11));
}

#[test]
fn code_extract_bounds_impl_trait_name_before_allocating() {
    let alloc = test_alloc();
    let mut src = OwnVec::new_in(alloc);
    assert!(src.try_extend_from_slice(b"impl ").is_ok());
    assert!(src.try_extend_from_slice(&[b'T'; 300]).is_ok());
    assert!(src.try_extend_from_slice(b" for Target {}\nfn next() {}").is_ok());
    let syms = extract_code_symbols(src.as_slice(), CodeLang::Rust, usize::MAX, alloc);
    assert_eq!(syms.len(), 2);
    assert!(syms.iter().any(|sym| {
        sym.kind == SymbolKind::Impl && sym.name.as_str().as_bytes() == &[b'T'; 256]
    }));
    assert!(has_symbol(&syms, SymbolKind::Fn, "next", 2));
}

#[test]
fn code_extract_respects_max_symbols_cap() {
    let alloc = test_alloc();
    let src = b"fn a() {}\nfn b() {}\nfn c() {}\nfn d() {}\nfn e() {}\n";
    let syms = extract_code_symbols(src, CodeLang::Rust, 3, alloc);
    assert_eq!(syms.len(), 3);
    assert_eq!(syms.get(0).map(|s| s.name.as_str()), Some("a"));
    assert_eq!(syms.get(2).map(|s| s.name.as_str()), Some("c"));
}

// ============================================================================
// 2. PDF extractor tests (uncompressed + real FlateDecode via blaze-deflate)
// ============================================================================

#[test]
fn pdf_extract_uncompressed_metadata_pages_and_text_ops() {
    let alloc = test_alloc();
    let pdf = concat!(
        "%PDF-1.7\n",
        "1 0 obj << /Type /Catalog /Pages 2 0 R >> endobj\n",
        "2 0 obj << /Type /Pages /Kids [3 0 R 4 0 R] /Count 2 >> endobj\n",
        "3 0 obj << /Type /Page /Parent 2 0 R /Contents 5 0 R >> endobj\n",
        "4 0 obj << /Type /Page /Parent 2 0 R /Contents 6 0 R >> endobj\n",
        "5 0 obj << /Length 160 >>\nstream\n",
        "BT /F1 12 Tf\n",
        "(Hello \\(Blaze\\)\\041) Tj\n",
        "[(Fast) -220 (Search) -180 <504446>] TJ\n",
        "(Line via quote) '\n",
        "0 0 (Line via double) \"\n",
        "ET\n",
        "endstream endobj\n",
        "7 0 obj << /Title (Blaze Architecture \\(v2\\)) /Author <FEFF004100640061> /Subject (Compiler) /Keywords (rust, pdf) >> endobj\n",
        "%%EOF\n"
    )
    .as_bytes();

    let doc = extract_pdf(pdf, PdfLimits::standard(), alloc);
    assert!(doc.warnings.is_empty(), "unexpected warnings: {:?}", doc.warnings);
    assert_eq!(doc.title.as_deref(), Some("Blaze Architecture (v2)"));
    assert_eq!(doc.author.as_deref(), Some("Ada"));
    assert_eq!(doc.subject.as_deref(), Some("Compiler"));
    assert_eq!(doc.keywords.as_deref(), Some("rust, pdf"));
    assert_eq!(doc.page_count, 2);

    let text = doc.text.as_str();
    assert!(text.contains("Hello (Blaze)!"), "text was: {text:?}");
    assert!(text.contains("Fast Search PDF"), "text was: {text:?}");
    assert!(text.contains("Line via quote"), "text was: {text:?}");
    assert!(text.contains("Line via double"), "text was: {text:?}");
}

#[test]
fn pdf_nested_dictionary_and_incomplete_utf16_unit() {
    let pdf = b"%PDF-1.7\n<< /Title <FEFF0041FF> >>\n\
        << /Filter /DCTDecode /DecodeParms << /Predictor 1 >> >>\n\
        stream\nBT (image) Tj ET\nendstream\n\
        << >>\nstream\nBT (visible) Tj ET\nendstream\n";
    let doc = extract_pdf(pdf, PdfLimits::standard(), test_alloc());
    assert_eq!(doc.title.as_deref(), Some("A"));
    assert_eq!(doc.text.as_str(), "visible\n");
    assert!(doc.warnings.is_empty());
}

#[test]
fn pdf_malformed_surrogate_preserves_following_text() {
    let pdf = b"%PDF-1.7\n1 0 obj << /Title <FEFFD8000041D83DDE00> >> endobj\n%%EOF\n";
    let doc = extract_pdf(pdf, PdfLimits::standard(), test_alloc());
    assert_eq!(doc.title.as_deref(), Some("\u{FFFD}A\u{1F600}"));
}

#[test]
fn pdf_extract_flate_decode_compressed_stream_via_blaze_deflate() {
    let alloc = test_alloc();
    let content_stream = b"BT /F1 14 Tf (Compressed FlateDecode Works!) Tj T* [(Zero) -200 (Third-Party) -200 (Deps)] TJ ET";
    let mut compressed = OwnVec::<u8, _>::new_in(alloc);
    zlib(content_stream, Level::Default, alloc, &mut compressed).expect("zlib compress");

    let mut pdf = OwnVec::<u8, _>::new_in(alloc);
    let _ = pdf.try_extend_from_slice(
        b"%PDF-1.5\n1 0 obj << /Title (Flate Test) /Author (Blaze) >> endobj\n2 0 obj << /Type /Pages /Count 1 >> endobj\n3 0 obj << /Type /Page >> endobj\n4 0 obj << /Filter /FlateDecode >>\nstream\n",
    );
    let _ = pdf.try_extend_from_slice(compressed.as_slice());
    let _ = pdf.try_extend_from_slice(b"\nendstream\nendobj\n%%EOF\n");

    let doc = extract_pdf(pdf.as_slice(), PdfLimits::standard(), alloc);
    assert!(doc.warnings.is_empty(), "warnings: {:?}", doc.warnings);
    assert_eq!(doc.title.as_deref(), Some("Flate Test"));
    assert_eq!(doc.author.as_deref(), Some("Blaze"));
    assert_eq!(doc.page_count, 1);
    assert!(
        doc.text.as_str().contains("Compressed FlateDecode Works!"),
        "text was: {:?}",
        doc.text
    );
    assert!(
        doc.text.as_str().contains("Zero Third-Party Deps"),
        "text was: {:?}",
        doc.text
    );
}

#[test]
fn pdf_bounds_and_invalid_inputs() {
    let alloc = test_alloc();
    let not_pdf = extract_pdf(b"hello world", PdfLimits::standard(), alloc);
    assert!(not_pdf.warnings.iter().any(|&w| w == PdfWarning::NotAPdf));
    assert_eq!(not_pdf.page_count, 0);

    // Output truncation bound
    let pdf = b"%PDF-1.4\n1 0 obj << >>\nstream\nBT (ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789) Tj ET\nendstream\n";
    let capped = extract_pdf(pdf, PdfLimits::new(10, 16, 1024, 1032), alloc);
    assert!(capped.text.len() <= 10);
    assert!(capped.warnings.iter().any(|&w| w == PdfWarning::OutputTruncated));

    // Corrupt FlateDecode stream emits DeflateError without panicking
    let corrupt_flate =
        b"%PDF-1.4\n1 0 obj << /Filter /FlateDecode >>\nstream\n\x78\x9c\xff\xff\xff\xff\nendstream\n";
    let bad = extract_pdf(corrupt_flate, PdfLimits::standard(), alloc);
    assert!(bad.warnings.iter().any(|&w| w == PdfWarning::DeflateError));
}

// ============================================================================
// 3. MP4 / WebM / PNG / JPEG / Subtitle / Visual Descriptor tests
// ============================================================================

#[test]
fn mp4_depth_limit_counts_parents_without_siblings() {
    let alloc = test_alloc();
    let mut nested = OwnVec::new_in(alloc);
    for _ in 0..16 {
        assert!(nested.try_extend_from_slice(b"\0\0\0\0moov").is_ok());
    }
    assert!(extract_mp4_metadata(nested.as_slice(), alloc).is_ok());
    assert!(nested.try_extend_from_slice(b"\0\0\0\0moov").is_ok());
    assert!(matches!(
        extract_mp4_metadata(nested.as_slice(), alloc),
        Err(MediaError::BoxLimitExceeded)
    ));
}

fn push_bmff_box(dst: &mut OwnVec<u8, SharedAlloc<'static>>, fourcc: &[u8; 4], payload: &[u8]) {
    let total = (8usize + payload.len()).narrow_or_stop::<u32>();
    let _ = dst.try_extend_from_slice(&total.to_be_bytes());
    let _ = dst.try_extend_from_slice(fourcc);
    let _ = dst.try_extend_from_slice(payload);
}

fn make_ilst_atom(
    fourcc: &[u8; 4],
    text: &str,
    alloc: SharedAlloc<'static>,
) -> OwnVec<u8, SharedAlloc<'static>> {
    let mut data_payload = OwnVec::new_in(alloc);
    // type indicator 1 (UTF-8) + 4 zero locale bytes
    let _ = data_payload.try_extend_from_slice(&1u32.to_be_bytes());
    let _ = data_payload.try_extend_from_slice(&0u32.to_be_bytes());
    let _ = data_payload.try_extend_from_slice(text.as_bytes());

    let mut data_box = OwnVec::new_in(alloc);
    push_bmff_box(&mut data_box, b"data", data_payload.as_slice());

    let mut item_box = OwnVec::new_in(alloc);
    push_bmff_box(&mut item_box, fourcc, data_box.as_slice());
    item_box
}

#[test]
fn mp4_extract_mvhd_tkhd_stsd_and_ilst_metadata() {
    let alloc = test_alloc();

    // Build mvhd v0: timescale=1000, duration=95_500 -> 95.5 secs
    let mut mvhd_payload = OwnVec::new_in(alloc);
    let _ = mvhd_payload.try_extend_from_slice(&[0u8; 12]); // ver+flags+ctime+mtime
    let _ = mvhd_payload.try_extend_from_slice(&1000u32.to_be_bytes());
    let _ = mvhd_payload.try_extend_from_slice(&95_500u32.to_be_bytes());

    // Build tkhd v0: width=1920<<16, height=1080<<16 at offset 76
    let mut tkhd_payload = OwnVec::new_in(alloc);
    let _ = tkhd_payload.try_extend_from_slice(&[0u8; 76]);
    let _ = tkhd_payload.try_extend_from_slice(&(1920u32 << 16).to_be_bytes());
    let _ = tkhd_payload.try_extend_from_slice(&(1080u32 << 16).to_be_bytes());

    // Build stsd with avc1 and mp4a sample entries
    let mut avc1_entry = OwnVec::new_in(alloc);
    push_bmff_box(&mut avc1_entry, b"avc1", &[0u8; 32]);
    let mut mp4a_entry = OwnVec::new_in(alloc);
    push_bmff_box(&mut mp4a_entry, b"mp4a", &[0u8; 16]);

    let mut stsd_payload = OwnVec::new_in(alloc);
    let _ = stsd_payload.try_extend_from_slice(&0u32.to_be_bytes()); // ver+flags
    let _ = stsd_payload.try_extend_from_slice(&2u32.to_be_bytes()); // entry_count
    let _ = stsd_payload.try_extend_from_slice(avc1_entry.as_slice());
    let _ = stsd_payload.try_extend_from_slice(mp4a_entry.as_slice());

    let mut stbl_inner = OwnVec::new_in(alloc);
    push_bmff_box(&mut stbl_inner, b"stsd", stsd_payload.as_slice());
    let mut minf_inner = OwnVec::new_in(alloc);
    push_bmff_box(&mut minf_inner, b"stbl", stbl_inner.as_slice());
    let mut mdia_inner = OwnVec::new_in(alloc);
    push_bmff_box(&mut mdia_inner, b"minf", minf_inner.as_slice());
    let mut trak_inner = OwnVec::new_in(alloc);
    push_bmff_box(&mut trak_inner, b"tkhd", tkhd_payload.as_slice());
    push_bmff_box(&mut trak_inner, b"mdia", mdia_inner.as_slice());

    // Build udta -> meta (FullBox) -> ilst -> ©nam, ©ART, ©cmt, desc, ©alb
    let mut ilst_inner = OwnVec::new_in(alloc);
    let _ = ilst_inner.try_extend_from_slice(make_ilst_atom(&[0xA9, b'n', b'a', b'm'], "Demo Clip", alloc).as_slice());
    let _ = ilst_inner.try_extend_from_slice(make_ilst_atom(&[0xA9, b'A', b'R', b'T'], "Blaze Team", alloc).as_slice());
    let _ = ilst_inner.try_extend_from_slice(make_ilst_atom(&[0xA9, b'c', b'm', b't'], "Recorded in 4K", alloc).as_slice());
    let _ = ilst_inner.try_extend_from_slice(make_ilst_atom(b"desc", "Fast multimodal search", alloc).as_slice());
    let _ = ilst_inner.try_extend_from_slice(make_ilst_atom(&[0xA9, b'a', b'l', b'b'], "Demos 2026", alloc).as_slice());

    let mut meta_payload = OwnVec::new_in(alloc);
    let _ = meta_payload.try_extend_from_slice(&0u32.to_be_bytes()); // FullBox ver+flags
    push_bmff_box(&mut meta_payload, b"ilst", ilst_inner.as_slice());

    let mut udta_inner = OwnVec::new_in(alloc);
    push_bmff_box(&mut udta_inner, b"meta", meta_payload.as_slice());

    let mut moov_inner = OwnVec::new_in(alloc);
    push_bmff_box(&mut moov_inner, b"mvhd", mvhd_payload.as_slice());
    push_bmff_box(&mut moov_inner, b"trak", trak_inner.as_slice());
    push_bmff_box(&mut moov_inner, b"udta", udta_inner.as_slice());

    let mut mp4 = OwnVec::new_in(alloc);
    push_bmff_box(&mut mp4, b"ftyp", b"isom\0\0\x02\0isommp41");
    push_bmff_box(&mut mp4, b"moov", moov_inner.as_slice());

    let meta = extract_video_metadata(mp4.as_slice(), alloc).expect("valid mp4");
    let dur = meta.duration_secs.expect("duration");
    assert!((dur - 95.5).abs() < 1e-6, "dur={dur}");
    assert_eq!(meta.width, Some(1920));
    assert_eq!(meta.height, Some(1080));
    assert_eq!(meta.video_codec, Some("avc1"));
    assert_eq!(meta.audio_codec, Some("mp4a"));
    assert_eq!(meta.title.as_deref(), Some("Demo Clip"));
    assert_eq!(meta.artist.as_deref(), Some("Blaze Team"));
    assert_eq!(meta.comment.as_deref(), Some("Recorded in 4K"));
    assert_eq!(meta.description.as_deref(), Some("Fast multimodal search"));
    assert_eq!(meta.album.as_deref(), Some("Demos 2026"));
}

#[test]
fn mp4_extract_mvhd_v1_64bit_and_hvc1_opus() {
    let alloc = test_alloc();
    let mut mvhd_v1 = OwnVec::new_in(alloc);
    let _ = mvhd_v1.try_push(1u8); // version 1
    let _ = mvhd_v1.try_extend_from_slice(&[0u8; 19]); // flags(3) + ctime(8) + mtime(8)
    let _ = mvhd_v1.try_extend_from_slice(&90_000u32.to_be_bytes());
    let _ = mvhd_v1.try_extend_from_slice(&450_000u64.to_be_bytes()); // 5.0 secs

    let mut hvc1_payload = OwnVec::new_in(alloc);
    let _ = hvc1_payload.try_extend_from_slice(&[0u8; 24]);
    let _ = hvc1_payload.try_extend_from_slice(&3840u16.to_be_bytes());
    let _ = hvc1_payload.try_extend_from_slice(&2160u16.to_be_bytes());

    let mut stsd_payload = OwnVec::new_in(alloc);
    let _ = stsd_payload.try_extend_from_slice(&0u32.to_be_bytes());
    let _ = stsd_payload.try_extend_from_slice(&2u32.to_be_bytes());
    push_bmff_box(&mut stsd_payload, b"hvc1", hvc1_payload.as_slice());
    push_bmff_box(&mut stsd_payload, b"Opus", &[0u8; 16]);

    let mut stbl = OwnVec::new_in(alloc);
    push_bmff_box(&mut stbl, b"stsd", stsd_payload.as_slice());
    let mut moov = OwnVec::new_in(alloc);
    push_bmff_box(&mut moov, b"mvhd", mvhd_v1.as_slice());
    push_bmff_box(&mut moov, b"stbl", stbl.as_slice());

    let mut mp4 = OwnVec::new_in(alloc);
    push_bmff_box(&mut mp4, b"ftyp", b"qt  \0\0\0\0");
    push_bmff_box(&mut mp4, b"moov", moov.as_slice());

    let meta = extract_mp4_metadata(mp4.as_slice(), alloc).expect("valid v1 mp4");
    assert!((meta.duration_secs.unwrap() - 5.0).abs() < 1e-6);
    assert_eq!(meta.width, Some(3840));
    assert_eq!(meta.height, Some(2160));
    assert_eq!(meta.video_codec, Some("hvc1"));
    assert_eq!(meta.audio_codec, Some("opus"));
}

#[test]
fn webm_extract_duration_codecs_title_and_dimensions() {
    let alloc = test_alloc();
    // Minimal synthetic EBML / WebM structure (1-byte VINT sizes <= 126)
    let mut video_inner = OwnVec::new_in(alloc);
    // PixelWidth (0xB0) = 1280 (0x0500)
    let _ = video_inner.try_extend_from_slice(&[0xB0, 0x82, 0x05, 0x00]);
    // PixelHeight (0xBA) = 720 (0x02D0)
    let _ = video_inner.try_extend_from_slice(&[0xBA, 0x82, 0x02, 0xD0]);

    let mut track1 = OwnVec::new_in(alloc);
    let _ = track1.try_extend_from_slice(&[0x86, 0x85]);
    let _ = track1.try_extend_from_slice(b"V_VP9");
    let _ = track1.try_push(0xE0);
    let _ = track1.try_push(0x80 | video_inner.len().narrow_or_stop::<u8>());
    let _ = track1.try_extend_from_slice(video_inner.as_slice());

    let mut track2 = OwnVec::new_in(alloc);
    let _ = track2.try_extend_from_slice(&[0x86, 0x86]);
    let _ = track2.try_extend_from_slice(b"A_OPUS");

    let mut tracks_inner = OwnVec::new_in(alloc);
    let _ = tracks_inner.try_push(0xAE);
    let _ = tracks_inner.try_push(0x80 | track1.len().narrow_or_stop::<u8>());
    let _ = tracks_inner.try_extend_from_slice(track1.as_slice());
    let _ = tracks_inner.try_push(0xAE);
    let _ = tracks_inner.try_push(0x80 | track2.len().narrow_or_stop::<u8>());
    let _ = tracks_inner.try_extend_from_slice(track2.as_slice());

    let mut info_inner = OwnVec::new_in(alloc);
    // TimestampScale (0x2AD7B1) = 1_000_000 (0x0F4240)
    let _ = info_inner.try_extend_from_slice(&[0x2A, 0xD7, 0xB1, 0x83, 0x0F, 0x42, 0x40]);
    // Duration (0x4489) = 12500.0f32 -> 12.5 secs
    let _ = info_inner.try_extend_from_slice(&[0x44, 0x89, 0x84]);
    let _ = info_inner.try_extend_from_slice(&12_500.0f32.to_be_bytes());
    // Title (0x7BA9) = "WebM Clip"
    let _ = info_inner.try_extend_from_slice(&[0x7B, 0xA9, 0x89]);
    let _ = info_inner.try_extend_from_slice(b"WebM Clip");

    let mut seg_inner = OwnVec::new_in(alloc);
    let _ = seg_inner.try_extend_from_slice(&[0x15, 0x49, 0xA9, 0x66]);
    let _ = seg_inner.try_push(0x80 | info_inner.len().narrow_or_stop::<u8>());
    let _ = seg_inner.try_extend_from_slice(info_inner.as_slice());
    let _ = seg_inner.try_extend_from_slice(&[0x16, 0x54, 0xAE, 0x6B]);
    let _ = seg_inner.try_push(0x80 | tracks_inner.len().narrow_or_stop::<u8>());
    let _ = seg_inner.try_extend_from_slice(tracks_inner.as_slice());

    let mut webm = OwnVec::new_in(alloc);
    // EBML header (empty payload)
    let _ = webm.try_extend_from_slice(&[0x1A, 0x45, 0xDF, 0xA3, 0x80]);
    // Segment (0x18538067) with unknown size sentinel 0xFF
    let _ = webm.try_extend_from_slice(&[0x18, 0x53, 0x80, 0x67, 0xFF]);
    let _ = webm.try_extend_from_slice(seg_inner.as_slice());

    let meta = extract_video_metadata(webm.as_slice(), alloc).expect("valid webm");
    assert!((meta.duration_secs.unwrap() - 12.5).abs() < 1e-4);
    assert_eq!(meta.width, Some(1280));
    assert_eq!(meta.height, Some(720));
    assert_eq!(meta.video_codec, Some("vp09"));
    assert_eq!(meta.audio_codec, Some("opus"));
    assert_eq!(meta.title.as_deref(), Some("WebM Clip"));
}

fn push_png_chunk(dst: &mut OwnVec<u8, SharedAlloc<'static>>, kind: &[u8; 4], payload: &[u8]) {
    let _ = dst.try_extend_from_slice(&payload.len().narrow_or_stop::<u32>().to_be_bytes());
    let _ = dst.try_extend_from_slice(kind);
    let _ = dst.try_extend_from_slice(payload);
    let _ = dst.try_extend_from_slice(&0u32.to_be_bytes()); // dummy CRC
}

#[test]
fn png_corrupt_ztxt_reports_decompression_failure() {
    let alloc = test_alloc();
    let mut png = OwnVec::new_in(alloc);
    assert!(png.try_extend_from_slice(b"\x89PNG\r\n\x1a\n").is_ok());
    push_png_chunk(&mut png, b"IHDR", b"\0\0\0\x01\0\0\0\x01\x08\x06\0\0\0");
    push_png_chunk(&mut png, b"zTXt", b"Author\0\0\x78\x9c\xff\xff");
    push_png_chunk(&mut png, b"IEND", b"");
    assert!(matches!(
        extract_png_metadata(png.as_slice(), alloc),
        Err(MediaError::DecompressFailed)
    ));
}

#[test]
fn png_extract_ihdr_text_itxt_and_ztxt() {
    let alloc = test_alloc();
    let mut png = OwnVec::new_in(alloc);
    let _ = png.try_extend_from_slice(&[137, 80, 78, 71, 13, 10, 26, 10]);

    let mut ihdr = OwnVec::new_in(alloc);
    let _ = ihdr.try_extend_from_slice(&640u32.to_be_bytes());
    let _ = ihdr.try_extend_from_slice(&480u32.to_be_bytes());
    let _ = ihdr.try_extend_from_slice(&[8, 6, 0, 0, 0]);
    push_png_chunk(&mut png, b"IHDR", ihdr.as_slice());

    push_png_chunk(&mut png, b"tEXt", b"Author\0Blaze Renderer");
    push_png_chunk(&mut png, b"iTXt", b"Title\0\0\0en\0\0Sunset Diagram");

    // Stored blocks exceed the output budget without hitting the ratio limit.
    let mut oversized = OwnVec::new_in(alloc);
    assert!(oversized.try_extend_from_slice(b"Comment\0\x01\0en\0\0").is_ok());
    zlib(&[b'x'; 64 * 1024 + 1], Level::Store, alloc, &mut oversized)
        .expect("encode oversized iTXt");
    push_png_chunk(&mut png, b"iTXt", oversized.as_slice());

    // Compressed zTXt chunk using blaze-deflate
    let mut ztxt_payload = OwnVec::new_in(alloc);
    let _ = ztxt_payload.try_extend_from_slice(b"Description\0\0");
    zlib(
        b"Compressed PNG metadata via blaze-deflate!",
        Level::Default,
        alloc,
        &mut ztxt_payload,
    )
    .expect("zlib compress");
    push_png_chunk(&mut png, b"zTXt", ztxt_payload.as_slice());

    push_png_chunk(&mut png, b"IEND", b"");

    let img = extract_image_metadata(png.as_slice(), alloc).expect("valid png");
    assert_eq!(img.width, 640);
    assert_eq!(img.height, 480);
    assert_eq!(img.text_entries.len(), 3);
    assert_eq!(img.text_entries.get(0).map(|e| (e.keyword.as_str(), e.text.as_str())), Some(("Author", "Blaze Renderer")));
    assert_eq!(img.text_entries.get(1).map(|e| (e.keyword.as_str(), e.text.as_str())), Some(("Title", "Sunset Diagram")));
    assert_eq!(
        img.text_entries.get(2).map(|e| (e.keyword.as_str(), e.text.as_str())),
        Some(("Description", "Compressed PNG metadata via blaze-deflate!"))
    );
}

fn push_jpeg_seg(dst: &mut OwnVec<u8, SharedAlloc<'static>>, marker: u8, payload: &[u8]) {
    let seg_len = (payload.len() + 2).narrow_or_stop::<u16>();
    let _ = dst.try_extend_from_slice(&[0xFF, marker]);
    let _ = dst.try_extend_from_slice(&seg_len.to_be_bytes());
    let _ = dst.try_extend_from_slice(payload);
}

#[test]
fn jpeg_extract_sof0_sof2_com_and_xmp() {
    let alloc = test_alloc();
    let mut jpg = OwnVec::new_in(alloc);
    let _ = jpg.try_extend_from_slice(&[0xFF, 0xD8]); // SOI

    // COM
    push_jpeg_seg(&mut jpg, 0xFE, b"Shot on Fuji X-T5");

    // APP1 XMP
    let mut app1 = OwnVec::new_in(alloc);
    let _ = app1.try_extend_from_slice(b"http://ns.adobe.com/xap/1.0/\0");
    let _ = app1.try_extend_from_slice(
        br#"<x:xmpmeta><rdf:RDF><rdf:Description><dc:title><rdf:Alt><rdf:li xml:lang="x-default">Golden Gate &amp; Fog</rdf:li></rdf:Alt></dc:title><dc:description><rdf:Alt><rdf:li>San Francisco sunrise</rdf:li></rdf:Alt></dc:description></rdf:Description></rdf:RDF></x:xmpmeta>"#,
    );
    push_jpeg_seg(&mut jpg, 0xE1, app1.as_slice());

    // SOF0: precision=8, height=1080, width=1920
    let mut sof0 = OwnVec::new_in(alloc);
    let _ = sof0.try_push(8u8);
    let _ = sof0.try_extend_from_slice(&1080u16.to_be_bytes());
    let _ = sof0.try_extend_from_slice(&1920u16.to_be_bytes());
    let _ = sof0.try_push(3u8);
    push_jpeg_seg(&mut jpg, 0xC0, sof0.as_slice());

    let _ = jpg.try_extend_from_slice(&[0xFF, 0xDA, 0x00, 0x02, 0xFF, 0xD9]); // SOS + EOI

    let img = extract_image_metadata(jpg.as_slice(), alloc).expect("valid jpeg");
    assert_eq!(img.width, 1920);
    assert_eq!(img.height, 1080);
    assert!(img.text_entries.iter().any(|e| e.keyword.as_str() == "comment" && e.text.as_str() == "Shot on Fuji X-T5"));
    assert!(img.text_entries.iter().any(|e| e.keyword.as_str() == "dc:title" && e.text.as_str() == "Golden Gate & Fog"));
    assert!(img.text_entries.iter().any(|e| e.keyword.as_str() == "dc:description" && e.text.as_str() == "San Francisco sunrise"));

    // Progressive SOF2 JPEG
    let mut prog = OwnVec::new_in(alloc);
    let _ = prog.try_extend_from_slice(&[0xFF, 0xD8]);
    let mut sof2 = OwnVec::new_in(alloc);
    let _ = sof2.try_push(8u8);
    let _ = sof2.try_extend_from_slice(&720u16.to_be_bytes());
    let _ = sof2.try_extend_from_slice(&1280u16.to_be_bytes());
    push_jpeg_seg(&mut prog, 0xC2, sof2.as_slice());
    let _ = prog.try_extend_from_slice(&[0xFF, 0xD9]);
    let p_img = extract_jpeg_metadata(prog.as_slice(), alloc).expect("valid progressive jpeg");
    assert_eq!((p_img.width, p_img.height), (1280, 720));
}

#[test]
fn subtitles_parse_srt_and_webvtt() {
    let alloc = test_alloc();
    let srt = b"\xEF\xBB\xBF1\r\n00:01:23,400 --> 00:01:26,789\r\n<i>Hello world</i>\r\nfrom SRT!\r\n\r\n2\r\n00:02:00,000 --> 00:02:03,500\r\nSecond cue\r\n";
    let cues = parse_subtitles(srt, 64, alloc);
    assert_eq!(cues.len(), 2);
    let c0 = cues.get(0).unwrap();
    assert_eq!(c0.start_ms, 83_400);
    assert_eq!(c0.end_ms, 86_789);
    assert_eq!(c0.text.as_str(), "Hello world from SRT!");

    let mut ts = OwnString::new_in(alloc);
    format_timestamp_ms(c0.start_ms, &mut ts);
    assert_eq!(ts.as_str(), "01:23.4");

    let vtt = b"WEBVTT\n\nNOTE ignore this comment\nstill ignored\n\nintro\n01:23.450 --> 01:27.000 align:start\n<c.cyan>Welcome</c> to blaze!\n\n01:02:03.500 --> 01:02:06.000\nOne hour mark\n";
    let vcues = parse_subtitles(vtt, 64, alloc);
    assert_eq!(vcues.len(), 2);
    assert_eq!(vcues.get(0).unwrap().start_ms, 83_450);
    assert_eq!(vcues.get(0).unwrap().text.as_str(), "Welcome to blaze!");
    assert_eq!(vcues.get(1).unwrap().start_ms, 3_723_500);

    let mut ts_hr = OwnString::new_in(alloc);
    format_timestamp_ms(vcues.get(1).unwrap().start_ms, &mut ts_hr);
    assert_eq!(ts_hr.as_str(), "1:02:03.5");
}

#[test]
fn visual_descriptor_similarity_invariants() {
    let alloc = test_alloc();
    let w = 32u32;
    let h = 32u32;

    // Frame A: warm red-to-yellow left-to-right gradient with strong vertical edges.
    let mut frame_a = OwnVec::<u8, _>::new_in(alloc);
    // Frame A slightly perturbed (+4 brightness noise)
    let mut frame_a_noisy = OwnVec::<u8, _>::new_in(alloc);
    // Frame B: color-inverted + horizontally flipped
    let mut frame_b_inv = OwnVec::<u8, _>::new_in(alloc);

    for y in 0..h {
        for x in 0..w {
            let r = if x < w / 2 { 240u8 } else { 30u8 };
            let g = ((y * 7) % 255).narrow_or_stop::<u8>();
            let b = 20u8;
            let _ = frame_a.try_extend_from_slice(&[r, g, b, 255]);
            let _ = frame_a_noisy.try_extend_from_slice(&[
                r.saturating_sub(4),
                g.saturating_add(4),
                b.saturating_add(3),
                255,
            ]);
            let _ = frame_b_inv.try_extend_from_slice(&[255 - r, 255 - g, 255 - b, 255]);
        }
    }

    let desc_a = visual_descriptor_rgba(w, h, frame_a.as_slice()).expect("desc_a");
    let desc_a_dup = visual_descriptor_rgba(w, h, frame_a.as_slice()).expect("desc_a_dup");
    let desc_noisy = visual_descriptor_rgba(w, h, frame_a_noisy.as_slice()).expect("desc_noisy");
    let desc_inv = visual_descriptor_rgba(w, h, frame_b_inv.as_slice()).expect("desc_inv");

    // Unit L2 norm check.
    let norm_sq: f32 = desc_a.iter().fold(0.0, |acc, &v| acc + v * v);
    assert!((norm_sq - 1.0).abs() < 1e-4, "norm_sq={norm_sq}");

    let sim_same = cosine_similarity(&desc_a, &desc_a_dup);
    let sim_noisy = cosine_similarity(&desc_a, &desc_noisy);
    let sim_inv = cosine_similarity(&desc_a, &desc_inv);

    assert!(sim_same > 0.9999, "identical cosine={sim_same}");
    assert!(sim_noisy > 0.95, "noisy cosine={sim_noisy}");
    assert!(
        sim_inv < 0.55,
        "inverted frame should have low cosine similarity, got {sim_inv}"
    );
    assert!(sim_same > sim_noisy && sim_noisy > sim_inv);

    // Invalid dimensions / truncated buffer return None cleanly.
    assert!(visual_descriptor_rgba(0, 10, &[]).is_none());
    assert!(visual_descriptor_rgba(10, 10, &[0u8; 16]).is_none());
}

// ============================================================================
// 4. Malformed / truncated byte fuzz-safety tests
// ============================================================================

#[test]
fn malformed_and_truncated_bytes_never_panic() {
    let alloc = test_alloc();
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut buf = OwnVec::<u8, _>::new_in(alloc);

    // Test 64 deterministic pseudo-random blobs + prefix-injected headers.
    let prefixes: [&[u8]; 6] = [
        b"%PDF-1.7\n<< /Filter /FlateDecode >>\nstream\n",
        b"\x00\x00\x00\x10ftypisom\x00\x00\x00\x00moov",
        b"\x1A\x45\xDF\xA3\x80\x18\x53\x80\x67\xFF",
        b"\x89PNG\r\n\x1a\n\x00\x00\x00\x0DIHDR",
        b"\xFF\xD8\xFF\xE1\x00\x40http://ns.adobe.com/xap/1.0/\0",
        b"WEBVTT\n\n00:00.000 --> ",
    ];

    for round in 0..64usize {
        buf.clear();
        if let Some(prefix) = prefixes.get(round % prefixes.len()) {
            let _ = buf.try_extend_from_slice(prefix);
        }
        let extra = (round * 19) % 256;
        for _ in 0..extra {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let _ = buf.try_push((state & 0xFF).truncate_to::<u8>());
        }

        let slice = buf.as_slice();
        let _ = extract_code_symbols(slice, CodeLang::Rust, 32, alloc);
        let _ = extract_code_symbols(slice, CodeLang::JsTs, 32, alloc);
        let _ = extract_code_symbols(slice, CodeLang::Python, 32, alloc);
        let _ = extract_code_symbols(slice, CodeLang::Go, 32, alloc);
        let _ = extract_code_symbols(slice, CodeLang::Cpp, 32, alloc);
        let _ = extract_code_symbols(slice, CodeLang::Shell, 32, alloc);
        let _ = extract_pdf(slice, PdfLimits::new(1024, 8, 2048, 1032), alloc);
        let _ = extract_mp4_metadata(slice, alloc);
        let _ = extract_webm_metadata(slice, alloc);
        let _ = extract_png_metadata(slice, alloc);
        let _ = extract_jpeg_metadata(slice, alloc);
        let _ = parse_subtitles(slice, 16, alloc);
        let _ = visual_descriptor_rgba(4, 4, slice);
    }

    // Explicit 8-byte EBML VINT (`0x01` size prefix) must never overflow shift.
    let ebml_vint8 = b"\x1A\x45\xDF\xA3\x01\x00\x00\x00\x00\x00\x00\x00";
    let _ = extract_webm_metadata(ebml_vint8, alloc);

    // Truncated prefixes of valid headers must never panic.
    let valid_samples: [&[u8]; 5] = [
        b"%PDF-1.7\n1 0 obj << /Title (Hello) /Type /Page >> stream\nBT (Hi) Tj ET\nendstream",
        b"\x00\x00\x00\x10ftypisom\x00\x00\x02\x00\x00\x00\x00\x18moov\x00\x00\x00\x10mvhd\x00\x00\x00\x00",
        b"\x1A\x45\xDF\xA3\x80\x18\x53\x80\x67\xFF\x15\x49\xA9\x66\x88\x44\x89\x84\x44\x7A\x00\x00",
        b"\x89PNG\r\n\x1a\n\x00\x00\x00\x0DIHDR\x00\x00\x00\x10\x00\x00\x00\x10\x08\x06\x00\x00\x00\x00\x00\x00\x00",
        b"\xFF\xD8\xFF\xC0\x00\x0B\x08\x00\x10\x00\x20\x03\xFF\xFE\x00\x05abc\xFF\xD9",
    ];
    for sample in valid_samples {
        for cut in 0..=sample.len() {
            if let Some(prefix) = sample.get(..cut) {
                let _ = extract_pdf(prefix, PdfLimits::new(256, 4, 512, 1032), alloc);
                let _ = extract_mp4_metadata(prefix, alloc);
                let _ = extract_webm_metadata(prefix, alloc);
                let _ = extract_png_metadata(prefix, alloc);
                let _ = extract_jpeg_metadata(prefix, alloc);
            }
        }
    }

    // Empty slices return clean typed errors / empty vectors.
    assert_eq!(extract_mp4_metadata(b"", alloc).unwrap_err(), MediaError::TooShort);
    assert_eq!(extract_webm_metadata(b"", alloc).unwrap_err(), MediaError::InvalidSignature);
    assert_eq!(extract_png_metadata(b"", alloc).unwrap_err(), MediaError::InvalidSignature);
    assert_eq!(extract_jpeg_metadata(b"", alloc).unwrap_err(), MediaError::InvalidSignature);
    assert!(parse_subtitles(b"", 16, alloc).is_empty());
}

#[test]
fn pdf_nested_decode_parms_dict_preserves_flate_filter() {
    let alloc = test_alloc();
    // Minimal RFC 1950 zlib stream containing a single stored (uncompressed) DEFLATE block:
    // payload = "BT (NestedFlateNeedle) Tj ET" (len = 28)
    let raw = b"BT (NestedFlateNeedle) Tj ET";
    let mut zlib = OwnVec::new_in(alloc);
    let _ = zlib.try_extend_from_slice(&[0x78, 0x01, 0x01]); // zlib hdr + final stored block
    let len = raw.len() as u16;
    let nlen = !len;
    let _ = zlib.try_extend_from_slice(&len.to_le_bytes());
    let _ = zlib.try_extend_from_slice(&nlen.to_le_bytes());
    let _ = zlib.try_extend_from_slice(raw);
    // Adler-32 checksum over raw
    let mut s1: u32 = 1;
    let mut s2: u32 = 0;
    for &b in raw {
        s1 = (s1 + (b as u32)) % 65521;
        s2 = (s2 + s1) % 65521;
    }
    let adler = (s2 << 16) | s1;
    let _ = zlib.try_extend_from_slice(&adler.to_be_bytes());

    let mut pdf = OwnVec::new_in(alloc);
    let _ = pdf.try_extend_from_slice(
        b"%PDF-1.7\n1 0 obj\n<< /Length 64 /Filter /FlateDecode /DecodeParms << /Predictor 1 /Colors 1 >> >>\nstream\n",
    );
    let _ = pdf.try_extend_from_slice(zlib.as_slice());
    let _ = pdf.try_extend_from_slice(b"\nendstream\nendobj\n");

    let doc = extract_pdf(pdf.as_slice(), PdfLimits::standard(), alloc);
    assert!(
        doc.text.as_str().contains("NestedFlateNeedle"),
        "expected FlateDecode stream with nested DecodeParms dict to inflate, got: {:?}",
        doc.text.as_str()
    );
}
