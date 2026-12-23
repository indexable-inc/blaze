//! Comprehensive unit & fuzz-safety tests for `bfind-extract`.

use blaze_deflate::{Level, zlib};
use blaze_int::Int;
use blaze_own::cap::BrandedVec;
use blaze_own::{BrandedAlloc, Heap, LinearGuard, SharedAlloc, Vec as OwnVec};

use crate::code::{CodeLang, SymbolKind, extract_code_symbols};
use crate::media::{
    MediaError, cosine_similarity, extract_image_metadata,
    extract_mp4_metadata, extract_video_metadata, extract_webm_metadata,
    format_timestamp_ms, parse_subtitles, visual_descriptor_rgba,
};
use crate::pdf::{PdfLimits, PdfWarning, extract_pdf};

#[track_caller]
fn must_ok<T, E: core::fmt::Debug>(r: Result<T, E>, msg: &str) -> T {
    match r {
        Ok(v) => v,
        Err(e) => panic!("{msg}: {e:?}"),
    }
}

#[track_caller]
fn must_some<T>(o: Option<T>, msg: &str) -> T {
    match o {
        Some(v) => v,
        None => panic!("{msg}"),
    }
}

#[track_caller]
fn must_err<T: core::fmt::Debug, E>(r: Result<T, E>, msg: &str) -> E {
    match r {
        Err(e) => e,
        Ok(v) => panic!("{msg}: got Ok({v:?})"),
    }
}

fn test_alloc() -> SharedAlloc<'static> {
    Heap::process().shared()
}

type FixtureAlloc<'id> = BrandedAlloc<'id, SharedAlloc<'static>>;

fn fixture<'cx, 'id>(
    cx: &'cx FixtureAlloc<'id>,
) -> LinearGuard<BrandedVec<'id, u8>, impl FnOnce(BrandedVec<'id, u8>) + 'cx> {
    LinearGuard::new(BrandedVec::new(), move |bytes| bytes.free(cx))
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
    BrandedAlloc::scope(alloc, |cx| {
        let mut src = fixture(cx);
        src.extend_from_slice(cx, b"impl ");
        src.extend_from_slice(cx, &[b'T'; 300]);
        src.extend_from_slice(cx, b" for Target {}\nfn next() {}");
        let syms = extract_code_symbols(src.as_slice(), CodeLang::Rust, usize::MAX, alloc);
        assert_eq!(syms.len(), 2);
        assert!(syms.iter().any(|sym| {
            sym.kind == SymbolKind::Impl && sym.name.as_str().as_bytes() == &[b'T'; 256]
        }));
        assert!(has_symbol(&syms, SymbolKind::Fn, "next", 2));
    });
}

#[test]
fn code_extract_limits_override_unbounded_caller_config() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        let mut src = fixture(cx);
        for _ in 0..=crate::DEFAULT_MAX_SYMBOLS {
            src.extend_from_slice(cx, b"fn item() {}\n");
        }
        let syms = crate::extract_code_symbols_with_config(
            src.as_slice(),
            CodeLang::Rust,
            crate::CodeExtractConfig::new(usize::MAX, usize::MAX),
            alloc,
        );
        assert_eq!(syms.len(), crate::DEFAULT_MAX_SYMBOLS);
    });
}

#[test]
fn code_extract_skips_invalid_and_incomplete_import_names() {
    let src = b"import \"\xff\"\nimport \"a\0b\"\nfunc good() {}\nimport \"incomplete";
    let syms = extract_code_symbols(src, CodeLang::Go, 8, test_alloc());
    assert_eq!(syms.len(), 1);
    assert!(has_symbol(&syms, SymbolKind::Fn, "good", 3));
    let cut = crate::extract_code_symbols_with_config(
        "import \"東京\"".as_bytes(),
        CodeLang::Go,
        crate::CodeExtractConfig::new(8, b"import \"".len() + 1),
        test_alloc(),
    );
    assert!(cut.is_empty());
}

#[test]
fn code_extract_resumes_after_nested_comments_and_unbalanced_receivers() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        let mut src = fixture(cx);
        for _ in 0..4096 {
            src.extend_from_slice(cx, b"/*");
        }
        src.extend_from_slice(cx, b" fn hidden() {} ");
        for _ in 0..4096 {
            src.extend_from_slice(cx, b"*/");
        }
        src.extend_from_slice(cx, b"\nfn visible() {}");
        let syms = extract_code_symbols(src.as_slice(), CodeLang::Rust, 8, alloc);
        assert_eq!(syms.len(), 1);
        assert!(has_symbol(&syms, SymbolKind::Fn, "visible", 2));

        src.clear();
        src.extend_from_slice(cx, b"func ");
        src.extend_from_slice(cx, &[b'('; 65]);
        src.extend_from_slice(cx, b"hidden() {}\nfunc good() {}");
        let methods = extract_code_symbols(src.as_slice(), CodeLang::Go, 8, alloc);
        assert_eq!(methods.len(), 1);
        assert!(has_symbol(&methods, SymbolKind::Fn, "good", 2));
    });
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
fn pdf_rejects_oversized_lengths_and_unclosed_text_operands() {
    let inputs: &[&[u8]] = &[
        b"%PDF-1.7\n<< /Length 18446744073709551616 >>\nstream\nBT (lost) Tj ET\nendstream\n",
        b"%PDF-1.7\n<< >>\nstream\nBT (unclosed Tj ET\nendstream\n",
        b"%PDF-1.7\n<< >>\nstream\nBT <4142 Tj ET\nendstream\n",
        b"%PDF-1.7\n<< >>\nstream\nBT [(unclosed) TJ ET\nendstream\n",
    ];
    for &input in inputs {
        let doc = extract_pdf(input, PdfLimits::standard(), test_alloc());
        assert!(doc.warnings.as_slice().contains(&PdfWarning::MalformedStream));
        assert!(doc.text.as_str().is_empty());
    }
}

#[test]
fn pdf_comments_separate_length_and_array_operands() {
    let pdf = b"%PDF-1.7\n<< /Length % bytes\n25 >>\nstream\nBT [(one)% [\r(two)] TJ ET\nendstream\n";
    let doc = extract_pdf(pdf, PdfLimits::standard(), test_alloc());
    assert!(doc.warnings.is_empty());
    assert_eq!(doc.text.as_str(), "onetwo\n");
}

#[test]
fn pdf_stream_byte_limit_applies_to_plain_and_flate_content() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        let content = b"BT (visible) Tj ET";
        let limits = PdfLimits { max_stream_decoded_bytes: 2, ..PdfLimits::standard() };
        let mut pdf = fixture(cx);
        pdf.extend_from_slice(cx, b"%PDF-1.7\n<< >>\nstream\n");
        pdf.extend_from_slice(cx, content);
        pdf.extend_from_slice(cx, b"\nendstream\n<< /Filter /FlateDecode >>\nstream\n");
        let mut compressed = OwnVec::<u8, _>::new_in(alloc);
        must_ok(zlib(content, Level::Store, alloc, &mut compressed), "zlib compress");
        pdf.extend_from_slice(cx, compressed.as_slice());
        pdf.extend_from_slice(cx, b"\nendstream\n");
        let doc = extract_pdf(pdf.as_slice(), limits, alloc);
        assert!(doc.text.as_str().is_empty());
        assert!(doc.warnings.as_slice().contains(&PdfWarning::ContentLimitReached));
        assert!(doc.warnings.as_slice().contains(&PdfWarning::DeflateError));
    });
}

#[test]
fn pdf_bounds_balanced_literal_depth() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        let mut pdf = fixture(cx);
        pdf.extend_from_slice(cx, b"%PDF-1.7\n<< >>\nstream\nBT ");
        pdf.extend_from_slice(cx, &[b'('; 65]);
        pdf.extend_from_slice(cx, &[b')'; 65]);
        pdf.extend_from_slice(cx, b" Tj ET\nendstream\n");
        let doc = extract_pdf(pdf.as_slice(), PdfLimits::standard(), alloc);
        assert!(doc.warnings.as_slice().contains(&PdfWarning::MalformedStream));
    });
}

#[test]
fn pdf_skipped_streams_consume_budget_and_xrefs_are_not_text() {
    let input = b"%PDF-1.7\n<< /Type /XRef >>\nstream\nBT (index) Tj ET\nendstream\n\
        << /Type /ObjStm >>\nstream\nBT (objects) Tj ET\nendstream\n\
        << >>\nstream\nBT (visible) Tj ET\nendstream\n";
    let limits = PdfLimits::standard();
    let capped = extract_pdf(input, PdfLimits { max_streams: 1, ..limits }, test_alloc());
    assert!(capped.text.as_str().is_empty());
    assert!(capped.warnings.as_slice().contains(&PdfWarning::StreamLimitReached));
    let full = extract_pdf(input, limits, test_alloc());
    assert_eq!(full.text.as_str(), "visible\n");
}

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
fn pdf_text_arrays_reuse_buffers_without_reusing_text_or_spacing() {
    let pdf = b"%PDF-1.7\n<< >>\nstream\n\
        BT [<FEFFD83DDE00> -200 -200 (one)] TJ [-200 (two)] TJ ET\nendstream\n";
    let doc = extract_pdf(pdf, PdfLimits::standard(), test_alloc());
    assert_eq!(doc.text.as_str(), "\u{1F600} onetwo\n");
    assert!(doc.warnings.is_empty());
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
    BrandedAlloc::scope(alloc, |cx| {
        let content_stream = b"BT /F1 14 Tf (Compressed FlateDecode Works!) Tj T* [(Zero) -200 (Third-Party) -200 (Deps)] TJ ET";
        let mut compressed = OwnVec::<u8, _>::new_in(alloc);
        must_ok(zlib(content_stream, Level::Default, alloc, &mut compressed), "zlib compress");

        let mut pdf = fixture(cx);
        pdf.extend_from_slice(cx, b"%PDF-1.5\n1 0 obj << /Title (Flate Test) /Author (Blaze) >> endobj\n2 0 obj << /Type /Pages /Count 1 >> endobj\n3 0 obj << /Type /Page >> endobj\n4 0 obj << /Filter /FlateDecode >>\nstream\n");
        pdf.extend_from_slice(cx, compressed.as_slice());
        pdf.extend_from_slice(cx, b"\nendstream\nendobj\n%%EOF\n");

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
    });
}

#[test]
fn pdf_warnings_survive_allocator_refusal_in_order() {
    let failing = blaze_own::testing::FailAt::at(test_alloc(), 0);
    let erased = blaze_own::Erased::new(&failing);
    let invalid = extract_pdf(b"invalid", PdfLimits::standard(), erased.shared());
    assert_eq!(invalid.warnings.as_slice(), &[PdfWarning::NotAPdf]);
    assert_eq!(failing.seen(), 0);

    let pdf = b"%PDF-1.7\n<< /Title (A) >>\nstream\n";
    let doc = extract_pdf(pdf, PdfLimits::standard(), erased.shared());
    assert!(matches!(
        doc.warnings.as_slice(),
        [PdfWarning::AllocationFailed(_), PdfWarning::MalformedStream]
    ));
    assert_eq!(failing.seen(), 1);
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
fn mp4_checks_extended_size_and_parent_extent() {
    let alloc = test_alloc();
    let malformed: &[&[u8]] = &[
        b"\0\0\0\x07moov",
        b"\0\0\0\x01moov\0\0\0",
        b"\0\0\0\x01moov\0\0\0\0\0\0\0\x0f",
        b"\0\0\0\x01moov\xff\xff\xff\xff\xff\xff\xff\xff",
        // The child extends into a sibling of its parent.
        b"\0\0\0\x10moov\0\0\0\x10trak\0\0\0\x08free",
    ];
    for &input in malformed {
        assert!(matches!(extract_mp4_metadata(input, alloc), Err(MediaError::MalformedHeader)));
    }
    assert!(extract_mp4_metadata(b"\0\0\0\x01moov\0\0\0\0\0\0\0\x10", alloc).is_ok());
}

#[test]
fn media_prefix_checks_declared_length_against_file_extent() {
    let alloc = test_alloc();
    let video = b"\0\0\0\x20mdat";
    assert!(crate::media::extract_video_prefix(video, 32, alloc).is_ok());
    assert!(matches!(
        crate::media::extract_video_prefix(video, 31, alloc),
        Err(MediaError::MalformedHeader)
    ));
    // A two-byte size VINT may cross the read boundary, but must fit in the file.
    let webm = b"\x1a\x45\xdf\xa3\x40";
    assert!(crate::media::extract_video_prefix(webm, 6, alloc).is_ok());
    for invalid in [b"\x1a\x45\xdf\xa3\x00", b"\x1a\x45\xdf\xa3\x20"] {
        assert!(matches!(
            crate::media::extract_video_prefix(invalid, 6, alloc),
            Err(MediaError::MalformedHeader)
        ));
    }
    BrandedAlloc::scope(alloc, |cx| {
        let mut png = fixture(cx);
        png.extend_from_slice(cx, b"\x89PNG\r\n\x1a\n");
        push_png_chunk(cx, &mut png, b"IHDR", b"\0\0\0\x01\0\0\0\x01\x08\x06\0\0\0");
        png.extend_from_slice(cx, b"\0\0\0\x10IDAT");
        let extent = png.len().widen_to::<u64>() + 16 + 4;
        assert!(crate::media::extract_image_prefix(png.as_slice(), extent, alloc).is_ok());
        assert!(matches!(
            crate::media::extract_image_prefix(png.as_slice(), extent - 1, alloc),
            Err(MediaError::MalformedHeader)
        ));
        png.extend_from_slice(cx, &[0; 20]);
        png.extend_from_slice(cx, b"\0\0\0\x01IEND");
        assert!(matches!(
            crate::media::extract_image_prefix(png.as_slice(), extent + 13, alloc),
            Err(MediaError::MalformedHeader)
        ));
    });
}

#[test]
fn webm_rejects_nonfinite_duration() {
    let webm = b"\x1a\x45\xdf\xa3\x80\x18\x53\x80\x67\xff\
        \x15\x49\xa9\x66\x87\x44\x89\x84\x7f\x80\0\0";
    assert!(matches!(extract_webm_metadata(webm, test_alloc()), Err(MediaError::MalformedHeader)));
}

#[test]
fn mp4_depth_limit_counts_parents_without_siblings() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        let mut nested = fixture(cx);
        for _ in 0..16 {
            nested.extend_from_slice(cx, b"\0\0\0\0moov");
        }
        assert!(extract_mp4_metadata(nested.as_slice(), alloc).is_ok());
        nested.extend_from_slice(cx, b"\0\0\0\0moov");
        assert!(matches!(
            extract_mp4_metadata(nested.as_slice(), alloc),
            Err(MediaError::BoxLimitExceeded)
        ));
    });
}

fn push_bmff_box<'id>(cx: &FixtureAlloc<'id>, dst: &mut BrandedVec<'id, u8>, fourcc: &[u8; 4], payload: &[u8]) {
    let total = (8usize + payload.len()).narrow_or_stop::<u32>();
    dst.extend_from_slice(cx, &total.to_be_bytes());
    dst.extend_from_slice(cx, fourcc);
    dst.extend_from_slice(cx, payload);
}

fn push_ilst_atom<'id>(
    cx: &FixtureAlloc<'id>,
    dst: &mut BrandedVec<'id, u8>,
    fourcc: &[u8; 4],
    text: &str,
) {
    let mut data_payload = fixture(cx);
    // type indicator 1 (UTF-8) + 4 zero locale bytes
    data_payload.extend_from_slice(cx, &1u32.to_be_bytes());
    data_payload.extend_from_slice(cx, &0u32.to_be_bytes());
    data_payload.extend_from_slice(cx, text.as_bytes());

    let mut data_box = fixture(cx);
    push_bmff_box(cx, &mut data_box, b"data", data_payload.as_slice());

    push_bmff_box(cx, dst, fourcc, data_box.as_slice());
}

#[test]
fn mp4_extract_mvhd_tkhd_stsd_and_ilst_metadata() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        // Build mvhd v0: timescale=1000, duration=95_500 -> 95.5 secs
        let mut mvhd_payload = fixture(cx);
        mvhd_payload.extend_from_slice(cx, &[0u8; 12]); // ver+flags+ctime+mtime
        mvhd_payload.extend_from_slice(cx, &1000u32.to_be_bytes());
        mvhd_payload.extend_from_slice(cx, &95_500u32.to_be_bytes());

        // Build tkhd v0: width=1920<<16, height=1080<<16 at offset 76
        let mut tkhd_payload = fixture(cx);
        tkhd_payload.extend_from_slice(cx, &[0u8; 76]);
        tkhd_payload.extend_from_slice(cx, &(1920u32 << 16).to_be_bytes());
        tkhd_payload.extend_from_slice(cx, &(1080u32 << 16).to_be_bytes());

        // Build stsd with avc1 and mp4a sample entries
        let mut avc1_entry = fixture(cx);
        push_bmff_box(cx, &mut avc1_entry, b"avc1", &[0u8; 32]);
        let mut mp4a_entry = fixture(cx);
        push_bmff_box(cx, &mut mp4a_entry, b"mp4a", &[0u8; 16]);

        let mut stsd_payload = fixture(cx);
        stsd_payload.extend_from_slice(cx, &0u32.to_be_bytes()); // ver+flags
        stsd_payload.extend_from_slice(cx, &2u32.to_be_bytes()); // entry_count
        stsd_payload.extend_from_slice(cx, avc1_entry.as_slice());
        stsd_payload.extend_from_slice(cx, mp4a_entry.as_slice());

        let mut stbl_inner = fixture(cx);
        push_bmff_box(cx, &mut stbl_inner, b"stsd", stsd_payload.as_slice());
        let mut minf_inner = fixture(cx);
        push_bmff_box(cx, &mut minf_inner, b"stbl", stbl_inner.as_slice());
        let mut mdia_inner = fixture(cx);
        push_bmff_box(cx, &mut mdia_inner, b"minf", minf_inner.as_slice());
        let mut trak_inner = fixture(cx);
        push_bmff_box(cx, &mut trak_inner, b"tkhd", tkhd_payload.as_slice());
        push_bmff_box(cx, &mut trak_inner, b"mdia", mdia_inner.as_slice());

        // Build udta -> meta (FullBox) -> ilst -> ©nam, ©ART, ©cmt, desc, ©alb
        let mut ilst_inner = fixture(cx);
        push_ilst_atom(cx, &mut ilst_inner, &[0xA9, b'n', b'a', b'm'], "Demo Clip");
        push_ilst_atom(cx, &mut ilst_inner, &[0xA9, b'A', b'R', b'T'], "Blaze Team");
        push_ilst_atom(cx, &mut ilst_inner, &[0xA9, b'c', b'm', b't'], "Recorded in 4K");
        push_ilst_atom(cx, &mut ilst_inner, b"desc", "Fast multimodal search");
        push_ilst_atom(cx, &mut ilst_inner, &[0xA9, b'a', b'l', b'b'], "Demos 2026");

        let mut meta_payload = fixture(cx);
        meta_payload.extend_from_slice(cx, &0u32.to_be_bytes()); // FullBox ver+flags
        push_bmff_box(cx, &mut meta_payload, b"ilst", ilst_inner.as_slice());

        let mut udta_inner = fixture(cx);
        push_bmff_box(cx, &mut udta_inner, b"meta", meta_payload.as_slice());

        let mut moov_inner = fixture(cx);
        push_bmff_box(cx, &mut moov_inner, b"mvhd", mvhd_payload.as_slice());
        push_bmff_box(cx, &mut moov_inner, b"trak", trak_inner.as_slice());
        push_bmff_box(cx, &mut moov_inner, b"udta", udta_inner.as_slice());

        let mut mp4 = fixture(cx);
        push_bmff_box(cx, &mut mp4, b"ftyp", b"isom\0\0\x02\0isommp41");
        push_bmff_box(cx, &mut mp4, b"moov", moov_inner.as_slice());

        let meta = must_ok(extract_video_metadata(mp4.as_slice(), alloc), "valid mp4");
        let dur = must_some(meta.duration_secs, "mp4 duration");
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
    });
}

#[test]
fn mp4_extract_mvhd_v1_64bit_and_hvc1_opus() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        let mut mvhd_v1 = fixture(cx);
        mvhd_v1.push(cx, 1u8); // version 1
        mvhd_v1.extend_from_slice(cx, &[0u8; 19]); // flags(3) + ctime(8) + mtime(8)
        mvhd_v1.extend_from_slice(cx, &90_000u32.to_be_bytes());
        mvhd_v1.extend_from_slice(cx, &450_000u64.to_be_bytes()); // 5.0 secs

        let mut hvc1_payload = fixture(cx);
        hvc1_payload.extend_from_slice(cx, &[0u8; 24]);
        hvc1_payload.extend_from_slice(cx, &3840u16.to_be_bytes());
        hvc1_payload.extend_from_slice(cx, &2160u16.to_be_bytes());

        let mut stsd_payload = fixture(cx);
        stsd_payload.extend_from_slice(cx, &0u32.to_be_bytes());
        stsd_payload.extend_from_slice(cx, &2u32.to_be_bytes());
        push_bmff_box(cx, &mut stsd_payload, b"hvc1", hvc1_payload.as_slice());
        push_bmff_box(cx, &mut stsd_payload, b"Opus", &[0u8; 16]);

        let mut stbl = fixture(cx);
        push_bmff_box(cx, &mut stbl, b"stsd", stsd_payload.as_slice());
        let mut moov = fixture(cx);
        push_bmff_box(cx, &mut moov, b"mvhd", mvhd_v1.as_slice());
        push_bmff_box(cx, &mut moov, b"stbl", stbl.as_slice());

        let mut mp4 = fixture(cx);
        push_bmff_box(cx, &mut mp4, b"ftyp", b"qt  \0\0\0\0");
        push_bmff_box(cx, &mut mp4, b"moov", moov.as_slice());

        let meta = must_ok(extract_mp4_metadata(mp4.as_slice(), alloc), "valid v1 mp4");
        assert!((must_some(meta.duration_secs, "v1 mp4 duration") - 5.0).abs() < 1e-6);
        assert_eq!(meta.width, Some(3840));
        assert_eq!(meta.height, Some(2160));
        assert_eq!(meta.video_codec, Some("hvc1"));
        assert_eq!(meta.audio_codec, Some("opus"));
    });
}

#[test]
fn webm_extract_duration_codecs_title_and_dimensions() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        // Minimal synthetic EBML / WebM structure (1-byte VINT sizes <= 126)
        let mut video_inner = fixture(cx);
        // PixelWidth (0xB0) = 1280 (0x0500)
        video_inner.extend_from_slice(cx, &[0xB0, 0x82, 0x05, 0x00]);
        // PixelHeight (0xBA) = 720 (0x02D0)
        video_inner.extend_from_slice(cx, &[0xBA, 0x82, 0x02, 0xD0]);

        let mut track1 = fixture(cx);
        track1.extend_from_slice(cx, &[0x86, 0x85]);
        track1.extend_from_slice(cx, b"V_VP9");
        track1.push(cx, 0xE0);
        track1.push(cx, 0x80 | video_inner.len().narrow_or_stop::<u8>());
        track1.extend_from_slice(cx, video_inner.as_slice());

        let mut track2 = fixture(cx);
        track2.extend_from_slice(cx, &[0x86, 0x86]);
        track2.extend_from_slice(cx, b"A_OPUS");

        let mut tracks_inner = fixture(cx);
        tracks_inner.push(cx, 0xAE);
        tracks_inner.push(cx, 0x80 | track1.len().narrow_or_stop::<u8>());
        tracks_inner.extend_from_slice(cx, track1.as_slice());
        tracks_inner.push(cx, 0xAE);
        tracks_inner.push(cx, 0x80 | track2.len().narrow_or_stop::<u8>());
        tracks_inner.extend_from_slice(cx, track2.as_slice());

        let mut info_inner = fixture(cx);
        // TimestampScale (0x2AD7B1) = 1_000_000 (0x0F4240)
        info_inner.extend_from_slice(cx, &[0x2A, 0xD7, 0xB1, 0x83, 0x0F, 0x42, 0x40]);
        // Duration (0x4489) = 12500.0f32 -> 12.5 secs
        info_inner.extend_from_slice(cx, &[0x44, 0x89, 0x84]);
        info_inner.extend_from_slice(cx, &12_500.0f32.to_be_bytes());
        // Title (0x7BA9) = "WebM Clip"
        info_inner.extend_from_slice(cx, &[0x7B, 0xA9, 0x89]);
        info_inner.extend_from_slice(cx, b"WebM Clip");

        let mut seg_inner = fixture(cx);
        seg_inner.extend_from_slice(cx, &[0x15, 0x49, 0xA9, 0x66]);
        seg_inner.push(cx, 0x80 | info_inner.len().narrow_or_stop::<u8>());
        seg_inner.extend_from_slice(cx, info_inner.as_slice());
        seg_inner.extend_from_slice(cx, &[0x16, 0x54, 0xAE, 0x6B]);
        seg_inner.push(cx, 0x80 | tracks_inner.len().narrow_or_stop::<u8>());
        seg_inner.extend_from_slice(cx, tracks_inner.as_slice());

        let mut webm = fixture(cx);
        // EBML header (empty payload)
        webm.extend_from_slice(cx, &[0x1A, 0x45, 0xDF, 0xA3, 0x80]);
        // Segment (0x18538067) with unknown size sentinel 0xFF
        webm.extend_from_slice(cx, &[0x18, 0x53, 0x80, 0x67, 0xFF]);
        webm.extend_from_slice(cx, seg_inner.as_slice());

        let meta = must_ok(extract_video_metadata(webm.as_slice(), alloc), "valid webm");
        assert!((must_some(meta.duration_secs, "webm duration") - 12.5).abs() < 1e-4);
        assert_eq!(meta.width, Some(1280));
        assert_eq!(meta.height, Some(720));
        assert_eq!(meta.video_codec, Some("vp09"));
        assert_eq!(meta.audio_codec, Some("opus"));
        assert_eq!(meta.title.as_deref(), Some("WebM Clip"));
    });
}

fn push_png_chunk<'id>(cx: &FixtureAlloc<'id>, dst: &mut BrandedVec<'id, u8>, kind: &[u8; 4], payload: &[u8]) {
    dst.extend_from_slice(cx, &payload.len().narrow_or_stop::<u32>().to_be_bytes());
    dst.extend_from_slice(cx, kind);
    dst.extend_from_slice(cx, payload);
    dst.extend_from_slice(cx, &0u32.to_be_bytes()); // dummy CRC
}

#[test]
fn image_rejects_broken_segments_after_valid_dimensions() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        let mut png = fixture(cx);
        png.extend_from_slice(cx, b"\x89PNG\r\n\x1a\n");
        push_png_chunk(cx, &mut png, b"IHDR", b"\0\0\0\x01\0\0\0\x01\x08\x06\0\0\0");
        png.extend_from_slice(cx, b"\xff\xff\xff\xfftEXt\0\0\0\0");
        assert!(matches!(
            extract_image_metadata(png.as_slice(), alloc),
            Err(MediaError::MalformedHeader)
        ));
        let mut jpeg = fixture(cx);
        jpeg.extend_from_slice(cx, b"\xff\xd8");
        push_jpeg_seg(cx, &mut jpeg, 0xc0, b"\x08\0\x01\0\x01\x01\x01\x11\0");
        jpeg.extend_from_slice(cx, b"\xff\xfe\0\0\xff\xd9");
        assert!(matches!(
            extract_image_metadata(jpeg.as_slice(), alloc),
            Err(MediaError::MalformedHeader)
        ));
    });
    for input in [b"GIF89a\xff\xff\xff\xff".as_slice(), b"RIFF\xff\xff\xff\xffWEBP"] {
        assert!(matches!(extract_image_metadata(input, alloc), Err(MediaError::InvalidSignature)));
    }
    assert!(visual_descriptor_rgba(u32::MAX, u32::MAX, &[]).is_none());
}

#[test]
fn png_corrupt_ztxt_reports_decompression_failure() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        let mut png = fixture(cx);
        png.extend_from_slice(cx, b"\x89PNG\r\n\x1a\n");
        push_png_chunk(cx, &mut png, b"IHDR", b"\0\0\0\x01\0\0\0\x01\x08\x06\0\0\0");
        push_png_chunk(cx, &mut png, b"zTXt", b"Author\0\0\x78\x9c\xff\xff");
        push_png_chunk(cx, &mut png, b"IEND", b"");
        assert!(matches!(
            extract_image_metadata(png.as_slice(), alloc),
            Err(MediaError::DecompressFailed)
        ));
    });
}

#[test]
fn png_extract_ihdr_text_itxt_and_ztxt() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        let mut png = fixture(cx);
        png.extend_from_slice(cx, &[137, 80, 78, 71, 13, 10, 26, 10]);

        let mut ihdr = fixture(cx);
        ihdr.extend_from_slice(cx, &640u32.to_be_bytes());
        ihdr.extend_from_slice(cx, &480u32.to_be_bytes());
        ihdr.extend_from_slice(cx, &[8, 6, 0, 0, 0]);
        push_png_chunk(cx, &mut png, b"IHDR", ihdr.as_slice());

        push_png_chunk(cx, &mut png, b"tEXt", b"Author\0Blaze Renderer");
        push_png_chunk(cx, &mut png, b"iTXt", b"Title\0\0\0en\0\0Sunset Diagram");

        // Stored blocks exceed the output budget without hitting the ratio limit.
        let mut oversized = OwnVec::new_in(alloc);
        assert!(oversized.try_extend_from_slice(b"Comment\0\x01\0en\0\0").is_ok());
        must_ok(
            zlib(&[b'x'; 64 * 1024 + 1], Level::Store, alloc, &mut oversized),
            "encode oversized iTXt",
        );
        push_png_chunk(cx, &mut png, b"iTXt", oversized.as_slice());

        // Compressed zTXt chunk using blaze-deflate
        let mut ztxt_payload = OwnVec::new_in(alloc);
        must_ok(ztxt_payload.try_extend_from_slice(b"Description\0\0"), "build zTXt fixture");
        must_ok(
            zlib(
                b"Compressed PNG metadata via blaze-deflate!",
                Level::Default,
                alloc,
                &mut ztxt_payload,
            ),
            "zlib compress",
        );
        push_png_chunk(cx, &mut png, b"zTXt", ztxt_payload.as_slice());

        push_png_chunk(cx, &mut png, b"IEND", b"");

        let img = must_ok(extract_image_metadata(png.as_slice(), alloc), "valid png");
        assert_eq!(img.width, 640);
        assert_eq!(img.height, 480);
        assert_eq!(img.text_entries.len(), 3);
        assert_eq!(img.text_entries.get(0).map(|e| (e.keyword.as_str(), e.text.as_str())), Some(("Author", "Blaze Renderer")));
        assert_eq!(img.text_entries.get(1).map(|e| (e.keyword.as_str(), e.text.as_str())), Some(("Title", "Sunset Diagram")));
        assert_eq!(
            img.text_entries.get(2).map(|e| (e.keyword.as_str(), e.text.as_str())),
            Some(("Description", "Compressed PNG metadata via blaze-deflate!"))
        );
    });
}

fn push_jpeg_seg<'id>(cx: &FixtureAlloc<'id>, dst: &mut BrandedVec<'id, u8>, marker: u8, payload: &[u8]) {
    let seg_len = (payload.len() + 2).narrow_or_stop::<u16>();
    dst.extend_from_slice(cx, &[0xFF, marker]);
    dst.extend_from_slice(cx, &seg_len.to_be_bytes());
    dst.extend_from_slice(cx, payload);
}

#[test]
fn jpeg_extract_sof0_sof2_com_and_xmp() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        let mut jpg = fixture(cx);
        jpg.extend_from_slice(cx, &[0xFF, 0xD8]); // SOI

        // COM
        push_jpeg_seg(cx, &mut jpg, 0xFE, b"Shot on Fuji X-T5");

        // APP1 XMP
        let mut app1 = fixture(cx);
        app1.extend_from_slice(cx, b"http://ns.adobe.com/xap/1.0/\0");
        app1.extend_from_slice(cx, br#"<x:xmpmeta><rdf:RDF><rdf:Description><dc:title><rdf:Alt><rdf:li xml:lang="x-default">Golden Gate &amp; Fog</rdf:li></rdf:Alt></dc:title><dc:description><rdf:Alt><rdf:li>San Francisco sunrise</rdf:li></rdf:Alt></dc:description></rdf:Description></rdf:RDF></x:xmpmeta>"#);
        push_jpeg_seg(cx, &mut jpg, 0xE1, app1.as_slice());

        // SOF0: precision=8, height=1080, width=1920
        let mut sof0 = fixture(cx);
        sof0.push(cx, 8u8);
        sof0.extend_from_slice(cx, &1080u16.to_be_bytes());
        sof0.extend_from_slice(cx, &1920u16.to_be_bytes());
        sof0.push(cx, 3u8);
        push_jpeg_seg(cx, &mut jpg, 0xC0, sof0.as_slice());

        jpg.extend_from_slice(cx, &[0xFF, 0xDA, 0x00, 0x02, 0xFF, 0xD9]); // SOS + EOI

        let img = must_ok(extract_image_metadata(jpg.as_slice(), alloc), "valid jpeg");
        assert_eq!(img.width, 1920);
        assert_eq!(img.height, 1080);
        assert!(img.text_entries.iter().any(|e| e.keyword.as_str() == "comment" && e.text.as_str() == "Shot on Fuji X-T5"));
        assert!(img.text_entries.iter().any(|e| e.keyword.as_str() == "dc:title" && e.text.as_str() == "Golden Gate & Fog"));
        assert!(img.text_entries.iter().any(|e| e.keyword.as_str() == "dc:description" && e.text.as_str() == "San Francisco sunrise"));

        // Progressive SOF2 JPEG
        let mut prog = fixture(cx);
        prog.extend_from_slice(cx, &[0xFF, 0xD8]);
        let mut sof2 = fixture(cx);
        sof2.push(cx, 8u8);
        sof2.extend_from_slice(cx, &720u16.to_be_bytes());
        sof2.extend_from_slice(cx, &1280u16.to_be_bytes());
        push_jpeg_seg(cx, &mut prog, 0xC2, sof2.as_slice());
        prog.extend_from_slice(cx, &[0xFF, 0xD9]);
        let p_img = must_ok(extract_image_metadata(prog.as_slice(), alloc), "valid progressive jpeg");
        assert_eq!((p_img.width, p_img.height), (1280, 720));
    });
}

#[test]
fn subtitles_discard_invalid_times_and_oversized_lines_then_resume() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        let mut input = fixture(cx);
        input.extend_from_slice(cx, b"00:00.000 --> 18446744073709551616:00:00.000\nhuge\n\n\
            00:00.000 --> 00:60.000\nseconds\n\n00:00.000 --> 01:60:00.000\nminutes\n\n\
            00:02.000 --> 00:01.000\ninverted\n\n00:01.000 --> 00:01.000\nequal\n\n\
            00:00.000 --> 00:01.000\nembedded\0nul\n\n00:00.000 --> 00:01.000\n");
        input.extend_from_slice(cx, &[b'x'; 64 * 1024 + 1]);
        input.extend_from_slice(cx, b"\n\n00:01.000 --> 00:02.000 align:");
        input.extend_from_slice(cx, &[b'x'; 64 * 1024]);
        input.extend_from_slice(cx, b"\ninvalid\n\n00:01.000 --> 00:02.000\nok\n");
        let cues = parse_subtitles(input.as_slice(), usize::MAX, alloc);
        assert_eq!(cues.len(), 1);
        assert_eq!(cues.get(0).map(|cue| cue.text.as_str()), Some("ok"));
    });
    let ass = b"[Events]\nDialogue: 0,99:88:77.12,0:00:00.00,Default,,0,0,0,,Bad\n";
    assert!(parse_subtitles(ass, 1, alloc).is_empty());
}

#[test]
fn subtitles_parse_srt_and_webvtt() {
    let alloc = test_alloc();
    let srt = b"\xEF\xBB\xBF1\r\n00:01:23,400 --> 00:01:26,789\r\n<i>Hello world</i>\r\nfrom SRT!\r\n\r\n2\r\n00:02:00,000 --> 00:02:03,500\r\nSecond cue\r\n";
    let cues = parse_subtitles(srt, 64, alloc);
    assert_eq!(cues.len(), 2);
    let c0 = must_some(cues.get(0), "first SRT cue");
    assert_eq!(c0.start_ms, 83_400);
    assert_eq!(c0.end_ms, 86_789);
    assert_eq!(c0.text.as_str(), "Hello world from SRT!");

    let ts = must_ok(format_timestamp_ms(c0.start_ms), "bounded timestamp");
    assert_eq!(ts.as_str(), "01:23.4");

    let vtt = b"WEBVTT\n\nNOTE ignore this comment\nstill ignored\n\nintro\n01:23.450 --> 01:27.000 align:start\n<c.cyan>Welcome</c> to blaze!\n\n01:02:03.500 --> 01:02:06.000\nOne hour mark\n";
    let vcues = parse_subtitles(vtt, 64, alloc);
    assert_eq!(vcues.len(), 2);
    let first = must_some(vcues.get(0), "first WebVTT cue");
    let second = must_some(vcues.get(1), "second WebVTT cue");
    assert_eq!(first.start_ms, 83_450);
    assert_eq!(first.text.as_str(), "Welcome to blaze!");
    assert_eq!(second.start_ms, 3_723_500);

    let ts_hr = must_ok(format_timestamp_ms(second.start_ms), "bounded timestamp");
    assert_eq!(ts_hr.as_str(), "1:02:03.5");
}

#[test]
fn visual_descriptor_similarity_invariants() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        let w = 32u32;
        let h = 32u32;

        // Frame A: warm red-to-yellow left-to-right gradient with strong vertical edges.
        let mut frame_a = fixture(cx);
        // Frame A slightly perturbed (+4 brightness noise)
        let mut frame_a_noisy = fixture(cx);
        // Frame B: color-inverted + horizontally flipped
        let mut frame_b_inv = fixture(cx);

        for y in 0..h {
            for x in 0..w {
                let r = if x < w / 2 { 240u8 } else { 30u8 };
                let g = ((y * 7) % 255).narrow_or_stop::<u8>();
                let b = 20u8;
                frame_a.extend_from_slice(cx, &[r, g, b, 255]);
                frame_a_noisy.extend_from_slice(cx, &[
                    r.saturating_sub(4),
                    g.saturating_add(4),
                    b.saturating_add(3),
                    255,
                ]);
                frame_b_inv.extend_from_slice(cx, &[255 - r, 255 - g, 255 - b, 255]);
            }
        }

        let desc_a = must_some(visual_descriptor_rgba(w, h, frame_a.as_slice()), "desc_a");
        let desc_a_dup = must_some(visual_descriptor_rgba(w, h, frame_a.as_slice()), "desc_a_dup");
        let desc_noisy = must_some(
            visual_descriptor_rgba(w, h, frame_a_noisy.as_slice()),
            "desc_noisy",
        );
        let desc_inv = must_some(visual_descriptor_rgba(w, h, frame_b_inv.as_slice()), "desc_inv");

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
    });
}

// ============================================================================
// 4. Malformed / truncated byte fuzz-safety tests
// ============================================================================

// Malformed bytes may be rejected or yield partial metadata. A heap
// allocation failure in these small fixtures is always unexpected.
fn check_media_result<T>(result: Result<T, MediaError>) {
    let error = result.err();
    assert!(!matches!(error, Some(MediaError::AllocationFailed(_))), "{error:?}");
}

fn check_malformed_media(input: &[u8], limits: PdfLimits, alloc: SharedAlloc<'_>) {
    let doc = extract_pdf(input, limits, alloc);
    assert!(doc.text.len() <= limits.max_output_bytes);
    assert!(!doc.warnings.iter().any(|w| matches!(w, PdfWarning::AllocationFailed(_))));
    check_media_result(extract_mp4_metadata(input, alloc));
    check_media_result(extract_webm_metadata(input, alloc));
    check_media_result(extract_image_metadata(input, alloc));
}

#[test]
fn malformed_and_truncated_bytes_never_panic() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut buf = fixture(cx);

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
                buf.extend_from_slice(cx, prefix);
            }
            let extra = (round * 19) % 256;
            for _ in 0..extra {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                buf.push(cx, (state & 0xFF).truncate_to::<u8>());
            }

            let slice = buf.as_slice();
            for lang in [
                CodeLang::Rust, CodeLang::JsTs, CodeLang::Python,
                CodeLang::Go, CodeLang::Cpp, CodeLang::Shell,
            ] {
                assert!(extract_code_symbols(slice, lang, 32, alloc).len() <= 32);
            }
            check_malformed_media(slice, PdfLimits::new(1024, 8, 2048, 1032), alloc);
            assert!(parse_subtitles(slice, 16, alloc).len() <= 16);
            assert_eq!(visual_descriptor_rgba(4, 4, slice).is_some(), slice.len() >= 64);
        }

        // Explicit 8-byte EBML VINT (`0x01` size prefix) must never overflow shift.
        let ebml_vint8 = b"\x1A\x45\xDF\xA3\x01\x00\x00\x00\x00\x00\x00\x00";
        check_media_result(extract_webm_metadata(ebml_vint8, alloc));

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
                    check_malformed_media(prefix, PdfLimits::new(256, 4, 512, 1032), alloc);
                }
            }
        }

        // Empty slices return clean typed errors / empty vectors.
        assert_eq!(must_err(extract_mp4_metadata(b"", alloc), "empty mp4"), MediaError::TooShort);
        assert_eq!(
            must_err(extract_webm_metadata(b"", alloc), "empty webm"),
            MediaError::InvalidSignature,
        );
        assert!(matches!(extract_image_metadata(b"", alloc), Err(MediaError::InvalidSignature)));
        assert!(parse_subtitles(b"", 16, alloc).is_empty());
    });
}

#[test]
fn pdf_nested_decode_parms_dict_preserves_flate_filter() {
    let alloc = test_alloc();
    BrandedAlloc::scope(alloc, |cx| {
        // Minimal RFC 1950 zlib stream containing a single stored (uncompressed) DEFLATE block:
        // payload = "BT (NestedFlateNeedle) Tj ET" (len = 28)
        let raw = b"BT (NestedFlateNeedle) Tj ET";
        let mut zlib = fixture(cx);
        zlib.extend_from_slice(cx, &[0x78, 0x01, 0x01]); // zlib hdr + final stored block
        let len = raw.len().narrow_or_stop::<u16>();
        let nlen = !len;
        zlib.extend_from_slice(cx, &len.to_le_bytes());
        zlib.extend_from_slice(cx, &nlen.to_le_bytes());
        zlib.extend_from_slice(cx, raw);
        // Adler-32 checksum over raw
        let mut s1: u32 = 1;
        let mut s2: u32 = 0;
        for &b in raw {
            s1 = (s1 + b.widen_to::<u32>()) % 65521;
            s2 = (s2 + s1) % 65521;
        }
        let adler = (s2 << 16) | s1;
        zlib.extend_from_slice(cx, &adler.to_be_bytes());

        let mut pdf = fixture(cx);
        pdf.extend_from_slice(cx, b"%PDF-1.7\n1 0 obj\n<< /Length 64 /Filter /FlateDecode /DecodeParms << /Predictor 1 /Colors 1 >> >>\nstream\n");
        pdf.extend_from_slice(cx, zlib.as_slice());
        pdf.extend_from_slice(cx, b"\nendstream\nendobj\n");

        let doc = extract_pdf(pdf.as_slice(), PdfLimits::standard(), alloc);
        assert!(
            doc.text.as_str().contains("NestedFlateNeedle"),
            "expected FlateDecode stream with nested DecodeParms dict to inflate, got: {:?}",
            doc.text.as_str()
        );
    });
}
