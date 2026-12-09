//! Unit tests, zero-stored-allocator layout proofs, leak-checked `Counting::assert_empty()`
//! runs, and `blaze-sim` property tests for `blaze-c-front`.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::mem::size_of;

use blaze_c::{
    CAbi, CDialect, CSafetyMode, CTarget, Define, DefineValue, Endian, FileNo, FrontEffect, FrontState,
    HeaderId, Place, RelPath, Request, Root, Scalar, SearchList,
};
use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{
    Alloc, BrandedAlloc, DropWith, Erased, LinearGuard, UnmanagedString, UnmanagedVec, Vec,
    with_brand,
};
use blaze_sim::{Broke, Config, Tape, broke, check};

use crate::ast::{Ast, AstError, BinaryOp, BuiltinTyKind, MOST_DEPTH, NodeId, NodeKind, UnaryOp};
use crate::lex::{
    Keyword, Lang, Lexer, RawToken, TokenFlags, TokenKind, parse_char_literal, parse_int_literal,
};
use crate::pp::{
    FIXED_DATE, FIXED_TIME, FIXED_TIMESTAMP, Interner, MacroTable, PackEvent, PpError, PpInput,
    PpToken, Preprocessor, Sym,
};
use crate::source::{SourceMap, Span};
use crate::{AroFrontEnd, FrontParseError, ParseError};

fn arm64_macos_target() -> CTarget<'static> {
    CTarget {
        triple: "aarch64-apple-darwin",
        abi: CAbi {
            endian: Endian::Little,
            char_signed: true,
            pointer: Scalar { size: 8, align: 8 },
            bool_: Scalar { size: 1, align: 1 },
            short: Scalar { size: 2, align: 2 },
            int: Scalar { size: 4, align: 4 },
            long: Scalar { size: 8, align: 8 },
            long_long: Scalar { size: 8, align: 8 },
            int128: Some(Scalar { size: 16, align: 16 }),
            float: Scalar { size: 4, align: 4 },
            double: Scalar { size: 8, align: 8 },
            long_double: Scalar { size: 8, align: 8 },
            max_align: 8,
        },
    }
}

fn x86_64_linux_target() -> CTarget<'static> {
    CTarget {
        triple: "x86_64-unknown-linux-gnu",
        abi: CAbi {
            endian: Endian::Little,
            char_signed: true,
            pointer: Scalar { size: 8, align: 8 },
            bool_: Scalar { size: 1, align: 1 },
            short: Scalar { size: 2, align: 2 },
            int: Scalar { size: 4, align: 4 },
            long: Scalar { size: 8, align: 8 },
            long_long: Scalar { size: 8, align: 8 },
            int128: Some(Scalar { size: 16, align: 16 }),
            float: Scalar { size: 4, align: 4 },
            double: Scalar { size: 8, align: 8 },
            long_double: Scalar { size: 16, align: 16 },
            max_align: 16,
        },
    }
}

fn big_endian_32_target() -> CTarget<'static> {
    CTarget {
        triple: "powerpc-unknown-linux-gnu",
        abi: CAbi {
            endian: Endian::Big,
            char_signed: false,
            pointer: Scalar { size: 4, align: 4 },
            bool_: Scalar { size: 1, align: 1 },
            short: Scalar { size: 2, align: 2 },
            int: Scalar { size: 4, align: 4 },
            long: Scalar { size: 4, align: 4 },
            long_long: Scalar { size: 8, align: 8 },
            int128: None,
            float: Scalar { size: 4, align: 4 },
            double: Scalar { size: 8, align: 8 },
            long_double: Scalar { size: 8, align: 8 },
            max_align: 8,
        },
    }
}

/// Joins preprocessed tokens into a single space-separated string for crisp assertions.
fn render_tokens<'id, A: Allocator>(
    pp: &Preprocessor<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let mut out = UnmanagedString::new();
    for (i, &tok) in pp.tokens().iter().enumerate() {
        if i > 0 {
            out.push(alloc, ' ');
        }
        out.push_str(alloc, pp.token_text(tok));
    }
    out
}

fn push_i64_decimal<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    v: i64,
) {
    if v < 0 {
        out.push(alloc, '-');
        let mag = v.unsigned_abs();
        push_u64_decimal(out, alloc, mag);
    } else {
        push_u64_decimal(out, alloc, v as u64);
    }
}

fn push_u64_decimal<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    mut v: u64,
) {
    if v == 0 {
        out.push(alloc, '0');
        return;
    }
    let mut buf = [0u8; 24];
    let mut i = buf.len();
    while v > 0 {
        i -= 1;
        buf[i] = b'0' + (v % 10) as u8;
        v /= 10;
    }
    let s = core::str::from_utf8(&buf[i..]).expect("ASCII");
    out.push_str(alloc, s);
}

fn make_request<'r>(
    alloc: Alloc<'r>,
    headers: &[&'r str],
    includes: &[&'r str],
    defines: &[Define<'r>],
) -> Request<'r> {
    let mut hvec = Vec::new_in(alloc);
    for &h in headers {
        hvec.push(RelPath::new(h).expect("valid relpath"));
    }
    let mut ivec = Vec::new_in(alloc);
    for &d in includes {
        ivec.push(RelPath::new(d).expect("valid relpath"));
    }
    let mut dvec = Vec::new_in(alloc);
    for &def in defines {
        dvec.push(def);
    }
    Request {
        module: "test_mod",
        headers: hvec,
        include: ivec,
        defines: dvec,
        allow: Vec::new_in(alloc),
        block: Vec::new_in(alloc),
        link: None,
        inline_bodies: true,
        macro_fns: Vec::new_in(alloc),
        macro_params: Vec::new_in(alloc),
    }
}

#[test]
fn zero_stored_allocators_layout_and_counting_drop_with() {
    #[cfg(target_pointer_width = "64")]
    {
        assert_eq!(size_of::<Span>(), 12);
        assert_eq!(size_of::<RawToken>(), 12);
        assert_eq!(size_of::<PpToken>(), 20);
        assert_eq!(size_of::<NodeId>(), 4);
        assert_eq!(size_of::<Sym>(), 4);
        assert_eq!(size_of::<SourceMap<'_>>(), 16);
        assert_eq!(size_of::<Interner<'_>>(), 48);
        assert_eq!(size_of::<MacroTable<'_>>(), 64);
        assert_eq!(size_of::<Ast<'_>>(), 128);
        assert_eq!(size_of::<Lexer<'_>>(), 24);
        assert_eq!(size_of::<crate::source::SourceFile<'_>>(), 112);
        // Zero stored allocator handles anywhere inside Preprocessor or AroFrontEnd.
        assert_eq!(size_of::<Preprocessor<'_>>(), 568);
        assert_eq!(size_of::<AroFrontEnd<'_>>(), 696);
    }

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut front = AroFrontEnd::new();
        front
            .preprocess_buffer(
                &alloc,
                arm64_macos_target(),
                CDialect::Gnu23,
                Lang::C,
                RelPath::new("smoke.h").expect("path"),
                b"#define X 42\nint y = X;\n",
            )
            .expect("preprocess");
        let rendered = render_tokens(front.preprocessor(), &alloc);
        assert_eq!(rendered.as_str(), "int y = 42 ;");
        rendered.drop_with(&alloc);
        front.drop_with(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn phase_1_2_line_splicing_and_item_relative_spans() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut sm = SourceMap::new();
        // UTF-8 BOM (3 bytes) + CRLF + backslash-space-CRLF splice inside identifier.
        let raw = b"\xEF\xBB\xBFint a;\r\nfo\\  \r\no = 1;\rbar";
        let id = sm
            .add_file(&alloc, Root::Package, RelPath::new("dir/splice.h").expect("path"), raw)
            .expect("add file");
        let sf = sm.get(id).expect("exists");
        assert_eq!(sf.spliced_bytes(), b"int a;\nfoo = 1;\nbar");
        assert_eq!(sf.header(), HeaderId(0));

        // Verify exact raw byte mapping for `int`, `foo`, and `bar`.
        let mut lex = Lexer::new(sf.spliced_bytes(), CDialect::Gnu23, Lang::C);
        let t_int = lex.next_token();
        let s_int = sf.span_of(t_int.start, t_int.end());
        assert_eq!(s_int, Span::new(id, 3, 3)); // skips 3-byte BOM
        assert_eq!(sf.line_col(s_int.at), (1, 4));

        // Advance to `foo` (after `a`, `;`, `\n`).
        let _ = lex.next_token();
        let _ = lex.next_token();
        let _ = lex.next_token();
        let t_foo = lex.next_token();
        assert_eq!(t_foo.bytes(sf.spliced_bytes()), b"foo");
        let s_foo = sf.span_of(t_foo.start, t_foo.end());
        // Raw bytes for `fo\  \r\no` start right after `\xEF\xBB\xBFint a;\r\n` (3 + 8 = 11), len = 8
        assert_eq!(&raw[s_foo.at as usize..s_foo.end() as usize], b"fo\\  \r\no");
        assert_eq!(sf.line_col(s_foo.at), (2, 1));
        assert_eq!(sf.logical_line(t_foo.start), 2);
        // The `o` byte at `t_foo.start + 2` lives on physical line 3!
        assert_eq!(sf.logical_line(t_foo.start + 2), 3);

        // Item-relative span helper (Rule 71).
        assert_eq!(s_foo.relative_to(s_int.at), (8, 8));

        sm.drop_with(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn lexer_c11_c23_gnu_and_cxx_gating() {
    let src = b"0b1010'0101u 0xDEAD'BEEFuLL 3.141'592f u8\"hi\" u\"u16\" U\"u32\" L\"w\" u8'a' \\u03B1 __extension__ __attribute__ __asm__ _Static_assert _Generic typeof typeof_unqual ## ... -> <<= >>= %:%: <: :> :: ->* .* <=>";

    // In C mode: `::` -> Colon, Colon; `->*` -> Arrow, Star; `.*` -> Dot, Star; `<=>` -> LtEq, Gt.
    let mut lex_c = Lexer::new(src, CDialect::Gnu23, Lang::C);
    let mut c_kinds = [TokenKind::Eof; 64];
    let mut c_count = 0usize;
    loop {
        let rt = lex_c.next_token();
        if rt.kind == TokenKind::Eof {
            break;
        }
        if c_count == 0 {
            assert!(rt.flags.contains(TokenFlags::HAS_DIGIT_SEP));
            assert_eq!(parse_int_literal(rt.bytes(src)), Some((0b1010_0101, true)));
        }
        if c_count == 1 {
            assert_eq!(parse_int_literal(rt.bytes(src)), Some((0xDEAD_BEEF, true)));
        }
        if c_count == 8 {
            assert_eq!(rt.kind, TokenKind::Ident);
            assert!(rt.flags.contains(TokenFlags::HAS_UCN));
        }
        c_kinds[c_count] = rt.kind;
        c_count += 1;
    }

    assert_eq!(c_kinds[3], TokenKind::U8StrLit);
    assert_eq!(c_kinds[4], TokenKind::U16StrLit);
    assert_eq!(c_kinds[5], TokenKind::U32StrLit);
    assert_eq!(c_kinds[6], TokenKind::WideStrLit);
    assert_eq!(c_kinds[7], TokenKind::U8CharLit);
    // Digraphs `%:%:` -> HashHash, `<:` -> LBracket, `:>` -> RBracket.
    assert!(c_kinds[..c_count].contains(&TokenKind::HashHash));
    assert!(c_kinds[..c_count].contains(&TokenKind::Ellipsis));
    assert!(c_kinds[..c_count].contains(&TokenKind::Arrow));
    assert!(c_kinds[..c_count].contains(&TokenKind::LtLtEq));
    assert!(c_kinds[..c_count].contains(&TokenKind::GtGtEq));
    assert!(!c_kinds[..c_count].contains(&TokenKind::ColonColon));
    assert!(!c_kinds[..c_count].contains(&TokenKind::ArrowStar));
    assert!(!c_kinds[..c_count].contains(&TokenKind::DotStar));
    assert!(!c_kinds[..c_count].contains(&TokenKind::Spaceship));

    // In C++ mode: `::`, `->*`, `.*`, `<=>` ARE emitted!
    let mut lex_cxx = Lexer::new(src, CDialect::Gnu23, Lang::Cxx);
    let mut cxx_kinds = [TokenKind::Eof; 64];
    let mut cxx_count = 0usize;
    loop {
        let rt = lex_cxx.next_token();
        if rt.kind == TokenKind::Eof {
            break;
        }
        cxx_kinds[cxx_count] = rt.kind;
        cxx_count += 1;
    }
    assert!(cxx_kinds[..cxx_count].contains(&TokenKind::ColonColon));
    assert!(cxx_kinds[..cxx_count].contains(&TokenKind::ArrowStar));
    assert!(cxx_kinds[..cxx_count].contains(&TokenKind::DotStar));
    assert!(cxx_kinds[..cxx_count].contains(&TokenKind::Spaceship));

    // Keyword gating between C11, C23, and C++.
    assert_eq!(Keyword::from_bytes(b"__extension__", CDialect::Gnu11, Lang::C), Some(Keyword::Extension));
    assert_eq!(Keyword::from_bytes(b"__attribute__", CDialect::Gnu11, Lang::C), Some(Keyword::Attribute));
    assert_eq!(Keyword::from_bytes(b"__asm__", CDialect::Gnu11, Lang::C), Some(Keyword::Asm));
    assert_eq!(Keyword::from_bytes(b"_Static_assert", CDialect::Gnu11, Lang::C), Some(Keyword::StaticAssert));
    assert_eq!(Keyword::from_bytes(b"_Generic", CDialect::Gnu11, Lang::C), Some(Keyword::Generic));
    assert_eq!(Keyword::from_bytes(b"typeof", CDialect::Gnu11, Lang::C), Some(Keyword::Typeof));
    assert_eq!(Keyword::from_bytes(b"typeof_unqual", CDialect::Gnu23, Lang::C), Some(Keyword::TypeofUnqual));
    assert_eq!(Keyword::from_bytes(b"nullptr", CDialect::Gnu11, Lang::C), None);
    assert_eq!(Keyword::from_bytes(b"nullptr", CDialect::Gnu23, Lang::C), Some(Keyword::Nullptr));
    assert_eq!(Keyword::from_bytes(b"class", CDialect::Gnu23, Lang::C), None);
    assert_eq!(Keyword::from_bytes(b"class", CDialect::Gnu23, Lang::Cxx), Some(Keyword::Class));
    assert_eq!(Keyword::from_bytes(b"namespace", CDialect::Gnu23, Lang::Cxx), Some(Keyword::Namespace));

    // Character literal escapes.
    assert_eq!(parse_char_literal(b"'A'"), Some(65));
    assert_eq!(parse_char_literal(b"'\\n'"), Some(10));
    assert_eq!(parse_char_literal(b"'\\x41'"), Some(65));
    assert_eq!(parse_char_literal(b"'\\101'"), Some(65));
    assert_eq!(parse_char_literal(b"u8'Z'"), Some(90));
}

#[test]
fn pcre2_suffix_token_pasting_and_rescan() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut pp = Preprocessor::new();
        let src = br#"
#define PCRE2_CODE_UNIT_WIDTH 8
#define PCRE2_JOIN(a, b) a##b
#define PCRE2_GLUE(a, b) PCRE2_JOIN(a, b)
#define PCRE2_SUFFIX(a) PCRE2_GLUE(a, PCRE2_CODE_UNIT_WIDTH)
#define pcre2_compile PCRE2_SUFFIX(pcre2_compile_)
int pcre2_compile(void);
int PCRE2_JOIN(pcre2_compile_, PCRE2_CODE_UNIT_WIDTH)(void);
"#;
        pp.preprocess_buffer(
            &alloc,
            arm64_macos_target(),
            CDialect::Gnu11,
            Lang::C,
            RelPath::new("pcre2.h").expect("path"),
            src,
        )
        .expect("preprocess");
        let text = render_tokens(&pp, &alloc);
        assert_eq!(
            text.as_str(),
            "int pcre2_compile_8 ( void ) ; int pcre2_compile_PCRE2_CODE_UNIT_WIDTH ( void ) ;"
        );
        text.drop_with(&alloc);
        pp.drop_with(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn blue_paint_direct_mutual_and_deferred_recursion() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut pp = Preprocessor::new();
        let src = br#"
#define SELF SELF
#define FN(x) FN(x)
#define A B + 1
#define B A + 2
#define EMPTY()
#define DEFER(id) id EMPTY()
#define EXPAND(...) __VA_ARGS__
#define HI() 77
SELF FN(9) A DEFER(HI)() EXPAND(DEFER(HI)())
"#;
        pp.preprocess_buffer(
            &alloc,
            arm64_macos_target(),
            CDialect::Gnu11,
            Lang::C,
            RelPath::new("rec.h").expect("path"),
            src,
        )
        .expect("preprocess");
        let text = render_tokens(&pp, &alloc);
        // `SELF` -> SELF, `FN(9)` -> FN ( 9 ), `A` -> A + 2 + 1, `DEFER(HI)()` -> HI ( ), `EXPAND(DEFER(HI)())` -> 77
        assert_eq!(text.as_str(), "SELF FN ( 9 ) A + 2 + 1 HI ( ) 77");
        text.drop_with(&alloc);
        pp.drop_with(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn stringification_variadic_and_va_opt() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut pp = Preprocessor::new();
        let src = br#"
#define STR(x) #x
#define XSTR(x) STR(x)
#define VAL 123
#define LOG(fmt, ...) printf(fmt __VA_OPT__(,) __VA_ARGS__)
#define GLOG(fmt, args...) printf(fmt, ## args)
#define NOTHING
STR(VAL)
XSTR(VAL)
STR(a   +   "hi\n")
LOG("a")
LOG("b", 1, 2)
LOG("c", NOTHING)
GLOG("d")
GLOG("e", 9)
"#;
        pp.preprocess_buffer(
            &alloc,
            arm64_macos_target(),
            CDialect::Gnu23,
            Lang::C,
            RelPath::new("va.h").expect("path"),
            src,
        )
        .expect("preprocess");
        let text = render_tokens(&pp, &alloc);
        assert_eq!(
            text.as_str(),
            "\"VAL\" \"123\" \"a + \\\"hi\\\\n\\\"\" printf ( \"a\" ) printf ( \"b\" , 1 , 2 ) printf ( \"c\" ) printf ( \"d\" ) printf ( \"e\" , 9 )"
        );
        text.drop_with(&alloc);
        pp.drop_with(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn if_signed_unsigned_promotion_short_circuit_and_builtins() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut pp = Preprocessor::new();
        let src = br#"
#define FLAG 1
#if -1 < 0
SIGNED_OK
#endif
#if -1 < 0U
UNSIGNED_BUG
#else
UNSIGNED_PROMOTED_OK
#endif
#if 0 ? (1 / 0) : 7
TERNARY_OK
#endif
#if 0 && (1 / 0)
AND_BUG
#elif 1 || (1 / 0)
SHORT_CIRCUIT_OK
#endif
#if defined(FLAG) && !defined NOPE && __has_builtin(__builtin_expect) && __has_attribute(packed) && __has_feature(c_static_assert)
BUILTINS_OK
#endif
#if 'A' == 65 && ((-1) >> 1) == -1 && ((0U - 1U) >> 63) == 1
SHIFT_CHAR_OK
#endif
#ifdef NOPE
BAD1
#elifdef FLAG
ELIFDEF_OK
#endif
#ifdef FLAG
  #if true && !false
  C23_BOOL_OK
  #endif
#endif
"#;
        pp.preprocess_buffer(
            &alloc,
            arm64_macos_target(),
            CDialect::Gnu23,
            Lang::C,
            RelPath::new("cond.h").expect("path"),
            src,
        )
        .expect("preprocess");
        let text = render_tokens(&pp, &alloc);
        assert_eq!(
            text.as_str(),
            "SIGNED_OK UNSIGNED_PROMOTED_OK TERNARY_OK SHORT_CIRCUIT_OK BUILTINS_OK SHIFT_CHAR_OK ELIFDEF_OK C23_BOOL_OK"
        );
        text.drop_with(&alloc);
        pp.drop_with(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn if_divide_by_zero_is_typed_error() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut pp = Preprocessor::new();
        let err = pp
            .preprocess_buffer(
                &alloc,
                arm64_macos_target(),
                CDialect::Gnu11,
                Lang::C,
                RelPath::new("div0.h").expect("path"),
                b"#if 1 / 0\n#endif\n",
            )
            .expect_err("must refuse divide by zero");
        assert!(matches!(err, PpError::DivideByZero { .. }));
        pp.drop_with(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn error_warning_line_and_computed_include_directives() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let req_alloc = erased.handle();

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);

        // 1. `#error` produces typed `PpError::ErrorDirective`.
        let mut pp_err = Preprocessor::new();
        let err = pp_err
            .preprocess_buffer(
                &alloc,
                arm64_macos_target(),
                CDialect::Gnu11,
                Lang::C,
                RelPath::new("err.h").expect("path"),
                b"#error unsupported target\n",
            )
            .expect_err("must return ErrorDirective");
        match err {
            PpError::ErrorDirective { message, .. } => {
                assert_eq!(pp_err.interner().get_str(message), Some("unsupported target"));
            }
            other => panic!("expected ErrorDirective, got {other:?}"),
        }
        pp_err.drop_with(&alloc);

        // 2. `#warning` records warning + `#line` adjusts `__LINE__`.
        let mut pp_warn = Preprocessor::new();
        pp_warn
            .preprocess_buffer(
                &alloc,
                arm64_macos_target(),
                CDialect::Gnu11,
                Lang::C,
                RelPath::new("warn.h").expect("path"),
                b"#warning heads up\n#line 500\n__LINE__\n",
            )
            .expect("warn + line");
        assert_eq!(pp_warn.warnings().len(), 1);
        assert_eq!(pp_warn.interner().get_str(pp_warn.warnings()[0].message), Some("heads up"));
        let rendered = render_tokens(&pp_warn, &alloc);
        assert_eq!(rendered.as_str(), "500");
        rendered.drop_with(&alloc);
        pp_warn.drop_with(&alloc);

        // 3. Computed `#include MACRO` + `#undef` invalidating include guard memoization!
        let req = make_request(req_alloc, &["root.h"], &["inc"], &[]);
        let vfs: &[(Root, &str, &[u8])] = &[
            (
                Root::Package,
                "root.h",
                b"#define HDR <dyn.h>\n#include HDR\n#include HDR\n#undef DYN_H\n#include HDR\n",
            ),
            (
                Root::Package,
                "inc/dyn.h",
                b"#ifndef DYN_H\n#define DYN_H\nDYN_TOK\n#endif\n",
            ),
        ];
        let mut pp = Preprocessor::new();
        let mut st = pp
            .step(
                &alloc,
                PpInput::Begin {
                    request: &req,
                    target: arm64_macos_target(),
                    dialect: CDialect::Gnu11,
                    lang: Lang::C,
                },
            )
            .expect("begin");
        let mut fno = 0u32;
        let mut dyn_reads = 0u32;
        while st == FrontState::Reading {
            let pending = pp.pending_read().expect("pending");
            if pending.name().as_str() == "dyn.h" {
                dyn_reads += 1;
            }
            let mut found = None;
            for k in 0..pending.len() {
                let d = pending.dir(k).expect("dir");
                let mut cand: UnmanagedString<'_> = UnmanagedString::new();
                if let Some(p) = d.path {
                    cand.push_str(&alloc, p.as_str());
                    cand.push(&alloc, '/');
                }
                cand.push_str(&alloc, pending.name().as_str());
                if let Some(&(r, _, bytes)) =
                    vfs.iter().find(|&&(vr, vp, _)| vr == d.root && vp == cand.as_str())
                {
                    found = Some((r, cand, bytes));
                    break;
                }
                cand.free(&alloc);
            }
            st = match found {
                Some((r, pstr, bytes)) => {
                    let place = Place { root: r, path: RelPath::new(pstr.as_str()).expect("rel") };
                    let res = pp.step(&alloc, PpInput::File { file: FileNo(fno), place, text: bytes });
                    fno += 1;
                    pstr.free(&alloc);
                    res.expect("file")
                }
                None => pp.step(&alloc, PpInput::Missing).expect("missing"),
            };
        }
        assert_eq!(st, FrontState::Done);
        // 1st include reads dyn.h; 2nd is skipped by DYN_H guard; after `#undef DYN_H`, 3rd reads again!
        assert_eq!(dyn_reads, 2);
        let text = render_tokens(&pp, &alloc);
        assert_eq!(text.as_str(), "DYN_TOK DYN_TOK");
        text.drop_with(&alloc);
        pp.drop_with(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn pragma_pack_push_pop_stack_and_labels() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut pp = Preprocessor::new();
        let src = br#"
a
#pragma pack(push, 1)
b
#pragma pack(push, tag, 2)
c
#pragma pack(4)
d
#pragma pack(pop, tag)
e
#pragma pack(pop)
f
"#;
        pp.preprocess_buffer(
            &alloc,
            arm64_macos_target(),
            CDialect::Gnu11,
            Lang::C,
            RelPath::new("pack.h").expect("path"),
            src,
        )
        .expect("preprocess");
        assert_eq!(pp.current_pack(), None);
        assert_eq!(
            pp.pack_events(),
            &[
                PackEvent { token_index: 1, pack: Some(1) },
                PackEvent { token_index: 2, pack: Some(2) },
                PackEvent { token_index: 3, pack: Some(4) },
                PackEvent { token_index: 4, pack: Some(1) },
                PackEvent { token_index: 5, pack: None },
            ]
        );
        pp.drop_with(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn sans_io_includes_search_order_pragma_once_guards_and_has_include() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let req_alloc = erased.handle();

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let defines = [Define {
            name: "USER_DEF",
            value: Some(DefineValue { negative: false, text: "99" }),
        }];
        let req = make_request(
            req_alloc,
            &["pkg/root.h"],
            &["inc1", "inc2"],
            &defines,
        );

        // In-memory virtual filesystem: `(Root, path, contents)`.
        let vfs: &[(Root, &str, &[u8])] = &[
            (
                Root::Package,
                "pkg/root.h",
                br#"
#include "local.h"
#include "local.h"
#include <guarded.h>
#include <guarded.h>
#include <layered.h>
#if __has_include("local.h") && !__has_include(<missing_hdr.h>)
HAS_INC_OK
#endif
USER_DEF
"#,
            ),
            (Root::Package, "pkg/local.h", b"#pragma once\nFROM_LOCAL\n"),
            (Root::Package, "inc1/local.h", b"WRONG_SHADOW\n"),
            (
                Root::Package,
                "inc1/guarded.h",
                b"#ifndef GUARDED_H\n#define GUARDED_H\nFROM_GUARDED\n#endif\n",
            ),
            (
                Root::Package,
                "inc1/layered.h",
                b"LAYER1\n#include_next <layered.h>\n",
            ),
            (Root::Package, "inc2/layered.h", b"LAYER2\n#include_next <layered.h>\n"),
            (Root::Shelf, "layered.h", b"LAYER_SHELF\n"),
        ];

        let mut pp = Preprocessor::new();
        let mut state = pp
            .step(
                &alloc,
                PpInput::Begin {
                    request: &req,
                    target: arm64_macos_target(),
                    dialect: CDialect::Gnu11,
                    lang: Lang::C,
                },
            )
            .expect("begin");

        let mut file_no = 0u32;
        let mut reads_issued = 0u32;
        let mut local_reads = 0u32;
        let mut guarded_reads = 0u32;

        while state == FrontState::Reading {
            // Verify `next_front_effect` constructs a real `blaze_c::FrontEffect::Read`.
            let mut search_list = SearchList::new(req_alloc);
            let effect = pp
                .next_front_effect(&mut search_list)
                .expect("reading must yield effect")
                .expect("valid effect");
            let FrontEffect::Read { name, search } = effect;
            reads_issued += 1;
            if name.as_str() == "local.h" {
                local_reads += 1;
            }
            if name.as_str() == "guarded.h" {
                guarded_reads += 1;
            }

            // Probe search dirs in exact order, matching `blaze_c::import::Import`.
            let mut found: Option<(Root, UnmanagedString<'_>, &'static [u8])> = None;
            for k in 0..search.len() {
                let dir = search.get(k).expect("in range");
                let mut candidate = UnmanagedString::new();
                if let Some(p) = dir.path {
                    candidate.push_str(&alloc, p.as_str());
                    candidate.push(&alloc, '/');
                }
                candidate.push_str(&alloc, name.as_str());
                if let Some(&(r, _, bytes)) =
                    vfs.iter().find(|&&(vr, vp, _)| vr == dir.root && vp == candidate.as_str())
                {
                    found = Some((r, candidate, bytes));
                    break;
                }
                candidate.free(&alloc);
            }

            drop(search_list);

            state = match found {
                Some((root, path_str, bytes)) => {
                    let place = Place {
                        root,
                        path: RelPath::new(path_str.as_str()).expect("valid"),
                    };
                    let fno = FileNo(file_no);
                    file_no += 1;
                    let res = pp.step(&alloc, PpInput::File { file: fno, place, text: bytes });
                    path_str.free(&alloc);
                    res.expect("step file")
                }
                None => pp.step(&alloc, PpInput::Missing).expect("step missing"),
            };
        }

        assert_eq!(state, FrontState::Done);
        // `#pragma once` prevented a 2nd read of `local.h`!
        assert_eq!(local_reads, 1);
        // Classic include guard prevented a 2nd read of `guarded.h`!
        assert_eq!(guarded_reads, 1);
        assert!(reads_issued >= 6);

        let text = render_tokens(&pp, &alloc);
        assert_eq!(
            text.as_str(),
            "FROM_LOCAL FROM_GUARDED LAYER1 LAYER2 LAYER_SHELF HAS_INC_OK 99"
        );
        text.drop_with(&alloc);
        pp.drop_with(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn deterministic_target_predefined_macros_zero_clock() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let snippet = br#"
__BYTE_ORDER__ __SIZEOF_POINTER__ __STDC_VERSION__ __DATE__ __TIME__ __TIMESTAMP__ __COUNTER__ __COUNTER__ __FILE__ __LINE__
#ifdef __aarch64__
ARM64
#endif
#ifdef __APPLE__
APPLE
#endif
#ifdef __x86_64__
X64
#endif
#ifdef __linux__
LINUX
#endif
#ifdef __BIG_ENDIAN__
BE
#endif
#ifdef __CHAR_UNSIGNED__
UCHAR
#endif
"#;
        // 1. aarch64-apple-darwin
        let mut pp_mac = Preprocessor::new();
        pp_mac
            .preprocess_buffer(
                &alloc,
                arm64_macos_target(),
                CDialect::Gnu17,
                Lang::C,
                RelPath::new("m.h").expect("path"),
                snippet,
            )
            .expect("mac");
        let t_mac = render_tokens(&pp_mac, &alloc);
        let mut expected_mac: UnmanagedString<'_> = UnmanagedString::new();
        expected_mac.push_str(&alloc, "1234 8 201710L ");
        expected_mac.push_str(&alloc, FIXED_DATE);
        expected_mac.push(&alloc, ' ');
        expected_mac.push_str(&alloc, FIXED_TIME);
        expected_mac.push(&alloc, ' ');
        expected_mac.push_str(&alloc, FIXED_TIMESTAMP);
        expected_mac.push_str(&alloc, " 0 1 \"m.h\" 2 ARM64 APPLE");
        assert_eq!(t_mac.as_str(), expected_mac.as_str());
        expected_mac.free(&alloc);
        t_mac.free(&alloc);
        pp_mac.free(&alloc);

        // 2. x86_64-unknown-linux-gnu
        let mut pp_lin = Preprocessor::new();
        pp_lin
            .preprocess_buffer(
                &alloc,
                x86_64_linux_target(),
                CDialect::Gnu23,
                Lang::C,
                RelPath::new("l.h").expect("path"),
                snippet,
            )
            .expect("linux");
        let t_lin = render_tokens(&pp_lin, &alloc);
        assert!(t_lin.as_str().contains("202311L"));
        assert!(t_lin.as_str().contains("X64 LINUX"));
        assert!(!t_lin.as_str().contains("APPLE"));
        t_lin.free(&alloc);
        pp_lin.free(&alloc);

        // 3. big-endian 32-bit unsigned-char target
        let mut pp_be = Preprocessor::new();
        pp_be
            .preprocess_buffer(
                &alloc,
                big_endian_32_target(),
                CDialect::Gnu11,
                Lang::C,
                RelPath::new("be.h").expect("path"),
                snippet,
            )
            .expect("be");
        let t_be = render_tokens(&pp_be, &alloc);
        assert!(t_be.as_str().starts_with("4321 4 201112L"));
        assert!(t_be.as_str().contains("LINUX BE UCHAR"));
        t_be.free(&alloc);
        pp_be.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn ast_soa_arena_and_iterative_depth_bound() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut ast = Ast::new();
        let span = Span::new(HeaderId(0), 0, 4);

        let lit_a = ast.push_int_lit(&alloc, 0x1234_5678_9ABC_DEF0, true, span).expect("lit");
        let lit_b = ast.push_int_lit(&alloc, 7, false, span).expect("lit");
        assert_eq!(ast.int_lit_value(lit_a), Some((0x1234_5678_9ABC_DEF0, true)));
        assert_eq!(ast.int_lit_value(lit_b), Some((7, false)));

        let add = ast.push_binary(&alloc, BinaryOp::Add, lit_a, lit_b, span).expect("add");
        let neg = ast.push_unary(&alloc, UnaryOp::Neg, add, span).expect("neg");
        let cond = ast.push_ternary(&alloc, lit_b, neg, lit_a, span).expect("ternary");
        ast.push_root(&alloc, cond).expect("root");

        let mut count = 0usize;
        let visited = ast
            .walk_preorder(&alloc, cond, |row, _depth| {
                if count == 0 {
                    assert_eq!(row.kind, NodeKind::ExprTernary);
                }
                count += 1;
            })
            .expect("walk");
        assert_eq!(visited, 7);
        assert_eq!(ast.max_depth(&alloc, cond).expect("depth"), 3);

        // Record + field with bitfield.
        let ty_int = ast.push_builtin_ty(&alloc, BuiltinTyKind::Int, 0, 0, span).expect("ty");
        let ty_ptr = ast.push_pointer_ty(&alloc, ty_int, 1, span).expect("ptr");
        let f0 = ast.push_field_decl(&alloc, Sym(1), ty_ptr, NodeId::NONE, span).expect("f0");
        let f1 = ast.push_field_decl(&alloc, Sym(2), ty_int, lit_b, span).expect("f1");
        let flist = ast.push_list(&alloc, &[f0, f1]).expect("list");
        let rec = ast.push_record_decl(&alloc, false, Sym(0), flist, span).expect("rec");
        assert_eq!(ast.walk_preorder(&alloc, rec, |_, _| {}).expect("walk rec"), 7);

        // Deep chain exceeding MOST_DEPTH must fail cleanly with DepthExceeded (no stack overflow!).
        let mut cur = lit_b;
        for _ in 0..(MOST_DEPTH + 10) {
            cur = ast.push_unary(&alloc, UnaryOp::BitNot, cur, span).expect("push");
        }
        let err = ast.max_depth(&alloc, cur).expect_err("must hit depth bound");
        assert_eq!(err, AstError::DepthExceeded { max_depth: MOST_DEPTH });

        ast.drop_with(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn parser_array_parameters_loops_and_initializers() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut front = AroFrontEnd::new();
        front
            .preprocess_buffer(
                &alloc,
                arm64_macos_target(),
                CDialect::Gnu23,
                Lang::C,
                RelPath::new("sum.c").expect("path"),
                br#"
int sum(const int a[], int n) {
    int total = 0, offsets[4] = { 1, 2, 3, 4 };
    for (int i = 0; i < n; ++i) {
        if (i == 2) continue;
        total += a[i];
    }
    while (n > 0) --n;
    do { ; break; } while (n);
    return total + offsets[1];
}
"#,
            )
            .expect("preprocess");
        let root = front.parse_preprocessed(&alloc).expect("parse");
        let ast = front.ast();
        assert_eq!(ast.get(root).expect("root").kind, NodeKind::TranslationUnit);
        assert_eq!(ast.list(ast.node_range(root).expect("declarations")), ast.roots());
        assert_eq!(ast.roots().len(), 1);
        let function = ast.fn_decl(ast.roots()[0]).expect("function");
        let interner = front.preprocessor().interner();
        assert_eq!(interner.get_bytes(function.name), b"sum");
        assert_eq!(function.safety, None);
        let params = ast.list(function.params);
        assert_eq!(params.len(), 2);
        let parameter = ast.get(params[0]).expect("array parameter");
        assert_eq!(parameter.kind, NodeKind::ParamDecl);
        let pointer = ast.get(NodeId(parameter.rhs)).expect("decayed pointer");
        assert_eq!(pointer.kind, NodeKind::TyPointer);
        let int = ast.get(NodeId(pointer.lhs)).expect("pointed-to type");
        assert_eq!(int.flags, BuiltinTyKind::Int as u16 | (crate::ast::DeclFlags::CONST << 8));

        let mut seen = [false; NodeKind::ExprVaArg as usize + 1];
        let mut saw_offsets = false;
        let mut saw_add_assign = false;
        ast.walk_preorder(&alloc, root, |row, _| {
            seen[row.kind as usize] = true;
            match row.kind {
                NodeKind::VarDecl => {
                    let decl = ast.var_decl(row.id).expect("variable");
                    if interner.get_bytes(decl.name) == b"offsets" {
                        let array = ast.get(decl.ty).expect("array type");
                        assert_eq!(array.kind, NodeKind::TyArray);
                        assert_eq!(ast.int_lit_value(NodeId(array.rhs)), Some((4, false)));
                        let list = ast.list(ast.node_range(decl.init).expect("initializer list"));
                        assert_eq!(list.len(), 4);
                        assert_eq!(ast.int_lit_value(list[3]), Some((4, false)));
                        saw_offsets = true;
                    }
                }
                NodeKind::StmtFor => {
                    let parts = ast.for_stmt(row.id).expect("for parts");
                    let init = ast.var_decl(parts.init).expect("loop initializer");
                    assert_eq!(interner.get_bytes(init.name), b"i");
                    assert_eq!(ast.int_lit_value(init.init), Some((0, false)));
                    assert_eq!(ast.get(parts.cond).expect("condition").flags, BinaryOp::Lt as u16);
                    assert_eq!(ast.get(parts.step).expect("step").flags, UnaryOp::PreInc as u16);
                    assert_eq!(ast.get(parts.body).expect("body").kind, NodeKind::StmtCompound);
                }
                NodeKind::StmtIf => {
                    let arms = ast.if_arms(row.id).expect("if arms");
                    assert_eq!(ast.get(arms.then_stmt).expect("then arm").kind, NodeKind::StmtContinue);
                    assert_eq!(arms.else_stmt, NodeId::NONE);
                }
                NodeKind::ExprBinary if row.flags == BinaryOp::AddAssign as u16 => {
                    saw_add_assign = true;
                }
                _ => {}
            }
        })
        .expect("walk");
        assert!(saw_offsets);
        assert!(saw_add_assign);
        for kind in [
            NodeKind::StmtFor, NodeKind::StmtIf, NodeKind::StmtWhile, NodeKind::StmtDoWhile,
            NodeKind::StmtReturn, NodeKind::StmtContinue, NodeKind::StmtBreak, NodeKind::StmtEmpty,
            NodeKind::ExprIndex,
        ] {
            assert!(seen[kind as usize], "preorder missed {kind:?}");
        }
        front.drop_with(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn parser_typedef_scope_members_casts_and_safety() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut front = AroFrontEnd::new();
        let root = front
            .preprocess_and_parse(
                &alloc,
                arm64_macos_target(),
                CDialect::Gnu23,
                Lang::C,
                RelPath::new("layout.c").expect("path"),
                br#"
typedef unsigned long Count;
typedef struct Entry { int value; } Entry;
Count transform(Count);
__attribute__((blaze_safety("raw"))) static Count read_entry(struct Entry *p) {
    Entry entry;
    Count n = (Count)(p + 1)->value + entry.value;
    {
        int Count = 2;
        n += (Count) + 1;
    }
    __asm__("");
    return transform(n) + sizeof(Count) + sizeof(*p) + (Count)'a' + (true ? 1 : 0);
}
"#,
            )
            .expect("preprocess and parse");
        let ast = front.ast();
        let interner = front.preprocessor().interner();
        assert_eq!(ast.roots().len(), 5);
        assert_eq!(ast.get(ast.roots()[0]).expect("typedef").kind, NodeKind::TypedefDecl);
        let record = ast.get(ast.roots()[1]).expect("record");
        assert_eq!(record.kind, NodeKind::RecordDecl);
        assert_eq!(interner.get_bytes(Sym(record.lhs)), b"Entry");
        assert_eq!(ast.list(ast.node_range(record.id).expect("fields")).len(), 1);
        let alias = ast.get(ast.roots()[2]).expect("record typedef");
        assert_eq!(alias.kind, NodeKind::TypedefDecl);
        let alias_type = ast.get(NodeId(alias.rhs)).expect("record typedef type");
        assert_eq!(alias_type.kind, NodeKind::TyRecord);
        assert_eq!(NodeId(alias_type.rhs), record.id);

        let proto = ast.fn_decl(ast.roots()[3]).expect("prototype");
        assert_eq!(proto.body, NodeId::NONE);
        assert_eq!(ast.get(ast.list(proto.params)[0]).expect("unnamed parameter").lhs, Sym::NONE.0);
        let function = ast.fn_decl(ast.roots()[4]).expect("definition");
        assert_eq!(function.safety, Some(CSafetyMode::RawC));
        assert_eq!(ast.get(ast.roots()[4]).expect("definition row").flags, 2);
        let mut casts = 0;
        let mut members = [false; 2];
        let mut seen = [false; 6];
        ast.walk_preorder(&alloc, root, |row, _| match row.kind {
            NodeKind::ExprCast => {
                casts += 1;
                let ty = ast.get(NodeId(row.lhs)).expect("cast type");
                assert_eq!(ty.kind, NodeKind::TyNamed);
                assert_eq!(interner.get_bytes(Sym(ty.lhs)), b"Count");
            }
            NodeKind::ExprMember => {
                assert_eq!(interner.get_bytes(Sym(row.rhs)), b"value");
                members[row.flags as usize] = true;
                if row.flags == 1 {
                    let base = ast.get(NodeId(row.lhs)).expect("arrow base");
                    assert_eq!(base.kind, NodeKind::ExprBinary);
                    assert_eq!(base.flags, BinaryOp::Add as u16);
                }
            }
            NodeKind::ExprSizeofType => seen[0] = true,
            NodeKind::ExprSizeofExpr => seen[1] = true,
            NodeKind::ExprCall => {
                let callee = ast.get(NodeId(row.lhs)).expect("callee");
                assert_eq!(callee.kind, NodeKind::ExprIdent);
                assert_eq!(interner.get_bytes(Sym(callee.lhs)), b"transform");
                assert_eq!(ast.list(ast.node_range(row.id).expect("arguments")).len(), 1);
                seen[2] = true;
            }
            NodeKind::StmtAsm => seen[3] = true,
            NodeKind::ExprCharLit if row.lhs == u32::from(b'a') => seen[4] = true,
            NodeKind::ExprBoolLit if row.lhs == 1 => seen[5] = true,
            _ => {}
        })
        .expect("walk");
        assert_eq!(casts, 2);
        assert_eq!(members, [true; 2]);
        assert_eq!(seen, [true; 6]);
        front.drop_with(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn parser_preserves_dialect_macro_and_integer_literal_semantics() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut front = AroFrontEnd::new();
        let root = front
            .preprocess_and_parse(
                &alloc,
                arm64_macos_target(),
                CDialect::C11,
                Lang::C,
                RelPath::new("literals.c").expect("path"),
                br#"
#define NULL ((void *)0)
int true;
int nullptr;
void *pointer = NULL;
unsigned long high = 0x8000000000000000;
unsigned long high_with_suffix = 0x8000000000000000L;
long promoted = 0x100000000;
unsigned int narrow = 0x80000000;
"#,
            )
            .expect("preprocess and parse C11");
        let ast = front.ast();
        assert_eq!(ast.list(ast.node_range(root).expect("declarations")).len(), 7);
        for (&decl, expected) in ast.roots()[..2].iter().zip([b"true".as_slice(), b"nullptr"]) {
            let name = ast.var_decl(decl).expect("C11 variable").name;
            assert_eq!(front.preprocessor().interner().get_bytes(name), expected);
        }
        let pointer = ast.var_decl(ast.roots()[2]).expect("pointer declaration");
        let cast = ast.get(pointer.init).expect("expanded NULL");
        assert_eq!(cast.kind, NodeKind::ExprCast);
        assert_eq!(ast.int_lit_value(NodeId(cast.rhs)), Some((0, false)));
        for (&decl, (bits, unsigned, wide)) in ast.roots()[3..].iter().zip([
            (0x8000000000000000, true, true),
            (0x8000000000000000, true, true),
            (0x100000000, false, true),
            (0x80000000, true, false),
        ]) {
            let init = ast.var_decl(decl).expect("integer declaration").init;
            assert_eq!(ast.int_lit_value(init), Some((bits, unsigned)));
            assert_eq!(ast.get(init).expect("literal").flags & 2 != 0, wide);
        }
        front.drop_with(&alloc);
    });
    counting.assert_empty();
    assert_eq!(parse_int_literal(b"18446744073709551616U"), None);
    assert_eq!(parse_int_literal(b"0x10000000000000000"), None);
    assert_eq!(parse_int_literal(b"0x'1234"), None);
    assert_eq!(parse_int_literal(b"1'U"), None);
    assert_eq!(parse_int_literal(b"1wB"), None);
}

#[test]
fn parser_marks_packed_definitions_after_pack_is_restored() {
    let counting = Counting::new(TestHeap);
    for source in [
        b"#pragma pack(push, 1)\nstruct Pair { char a; int b; };\n#pragma pack(pop)\n".as_slice(),
        b"void f(void) {\n#pragma pack(push, 1)\nstruct Pair { char a; int b; };\n#pragma pack(pop)\n}\n",
    ] {
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut front = AroFrontEnd::new();
            front.preprocess_and_parse(
                &alloc,
                arm64_macos_target(),
                CDialect::Gnu23,
                Lang::C,
                RelPath::new("pack.c").expect("path"),
                source,
            ).expect("parse packed record");
            let ast = front.ast();
            assert_eq!(front.preprocessor().current_pack(), None);
            let marker = ast.get(ast.roots()[1]).expect("packed record marker");
            assert_eq!(marker.kind, NodeKind::PragmaPack);
            assert_eq!(marker.lhs, 1);
            front.drop_with(&alloc);
        });
        counting.assert_empty();
    }
}

#[test]
fn parser_refusals_restore_ast_and_release_scratch() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut front = AroFrontEnd::new();
        assert!(matches!(
            front.parse_preprocessed(&alloc),
            Err(ParseError::PreprocessorIncomplete { state: FrontState::Begin })
        ));
        let prior = front.ast_mut()
            .push_int_lit(&alloc, 42, false, Span::SYNTHETIC)
            .expect("prior node");
        front.ast_mut().push_root(&alloc, prior).expect("prior root");
        assert!(matches!(
            front.preprocess_and_parse(
                &alloc,
                arm64_macos_target(),
                CDialect::Gnu23,
                Lang::C,
                RelPath::new("broken.c").expect("path"),
                b"int good = 1; int broken = ;",
            ),
            Err(FrontParseError::Parse(ParseError::Syntax { .. }))
        ));
        let ast = front.ast();
        assert_eq!(ast.roots(), &[prior]);
        assert_eq!(ast.len(), 1);
        assert!(ast.extra().is_empty());
        assert_eq!(ast.int_lit_value(prior), Some((42, false)));
        front.drop_with(&alloc);

        const PREFIX: &[u8] = b"int deep(void) { return ";
        const SUFFIX: &[u8] = b"1; }";
        const SUFFIX_AT: usize = PREFIX.len() + MOST_DEPTH + 8;
        let mut source = [b'!'; SUFFIX_AT + SUFFIX.len()];
        source[..PREFIX.len()].copy_from_slice(PREFIX);
        source[SUFFIX_AT..].copy_from_slice(SUFFIX);
        let mut front = AroFrontEnd::new();
        assert!(matches!(
            front.preprocess_and_parse(
                &alloc,
                arm64_macos_target(),
                CDialect::Gnu23,
                Lang::C,
                RelPath::new("deep.c").expect("path"),
                &source,
            ),
            Err(FrontParseError::Parse(ParseError::Ast(AstError::DepthExceeded { max_depth })))
                if max_depth == MOST_DEPTH
        ));
        assert!(front.ast().is_empty());
        assert!(front.ast().roots().is_empty());
        front.drop_with(&alloc);
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------------------------
// `blaze-sim` Property Tests (Rule 43 & PR-1 Gate)
// ---------------------------------------------------------------------------------------------

#[test]
fn sim_if_expr_signed_unsigned_oracle() {
    check(Config::cases(200), |tape: &Tape| -> Result<(), Broke> {
        let a_mag = tape.int_in::<u64>(0..=1_000_000, "a_mag");
        let a_neg = tape.coin("a_neg");
        let a_uns = tape.coin("a_uns");
        let b_mag = tape.int_in::<u64>(0..=1_000_000, "b_mag");
        let b_neg = tape.coin("b_neg");
        let b_uns = tape.coin("b_uns");
        let op = tape.int_in::<u8>(0..=9, "op");

        let a_bits = if a_neg { 0u64.wrapping_sub(a_mag) } else { a_mag };
        let b_bits = if b_neg { 0u64.wrapping_sub(b_mag) } else { b_mag };
        let promoted_u = a_uns || b_uns;

        let expected: bool = match op {
            0 => if promoted_u { a_bits < b_bits } else { (a_bits as i64) < (b_bits as i64) },
            1 => if promoted_u { a_bits <= b_bits } else { (a_bits as i64) <= (b_bits as i64) },
            2 => if promoted_u { a_bits > b_bits } else { (a_bits as i64) > (b_bits as i64) },
            3 => if promoted_u { a_bits >= b_bits } else { (a_bits as i64) >= (b_bits as i64) },
            4 => a_bits == b_bits,
            5 => a_bits != b_bits,
            6 => a_bits.wrapping_add(b_bits) != 0,
            7 => a_bits.wrapping_sub(b_bits) != 0,
            8 => (a_bits & b_bits) != 0,
            _ => (a_bits ^ b_bits) != 0,
        };
        let op_str = match op {
            0 => "<",
            1 => "<=",
            2 => ">",
            3 => ">=",
            4 => "==",
            5 => "!=",
            6 => "+",
            7 => "-",
            8 => "&",
            _ => "^",
        };

        let counting = Counting::new(TestHeap);
        let got = with_brand(|brand| -> Result<bool, Broke> {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut src = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'_>| s.free(&alloc),
            );
            src.push_str(&alloc, "#if (");
            if a_neg {
                src.push(&alloc, '-');
            }
            push_u64_decimal(&mut src, &alloc, a_mag);
            if a_uns {
                src.push_str(&alloc, "ULL");
            } else {
                src.push_str(&alloc, "LL");
            }
            src.push_str(&alloc, ") ");
            src.push_str(&alloc, op_str);
            src.push_str(&alloc, " (");
            if b_neg {
                src.push(&alloc, '-');
            }
            push_u64_decimal(&mut src, &alloc, b_mag);
            if b_uns {
                src.push_str(&alloc, "ULL");
            } else {
                src.push_str(&alloc, "LL");
            }
            src.push_str(&alloc, ")\nOK\n#endif\n");

            let mut pp = LinearGuard::new(Preprocessor::new(), move |p: Preprocessor<'_>| p.free(&alloc));
            pp.preprocess_buffer(
                &alloc,
                arm64_macos_target(),
                CDialect::Gnu11,
                Lang::C,
                RelPath::new("sim_if.h").expect("path"),
                src.as_str().as_bytes(),
            )
            .map_err(|_| broke!(oracle: "preprocessor error on valid #if expression"))?;
            let truthy = pp.tokens().len() == 1 && pp.token_text(pp.tokens()[0]) == "OK";
            Ok(truthy)
        })?;
        counting.assert_empty();

        if got != expected {
            return Err(broke!(oracle: "mismatch for op ", op, " expected ", expected, " got ", got));
        }
        Ok(())
    });
}

#[test]
fn sim_pragma_pack_stack_and_macro_pasting_oracle() {
    check(Config::cases(150), |tape: &Tape| -> Result<(), Broke> {
        let steps = tape.int_in::<usize>(1..=16, "steps");
        let counting = Counting::new(TestHeap);
        with_brand(|brand| -> Result<(), Broke> {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut src = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'_>| s.free(&alloc),
            );
            // Reference pack stack model.
            let mut model_stack = LinearGuard::new(
                UnmanagedVec::new(),
                move |v: UnmanagedVec<'_, (u8, Option<u32>)>| v.free(&alloc),
            );
            let mut model_pack: Option<u32> = None;

            // Include a macro pasting + blue-paint prologue driven by tape choices.
            let suffix_val = tape.int_in::<u8>(0..=3, "suffix");
            let suffix_str = match suffix_val {
                0 => "8",
                1 => "16",
                2 => "32",
                _ => "64",
            };
            src.push_str(&alloc, "#define W ");
            src.push_str(&alloc, suffix_str);
            src.push_str(&alloc, "\n#define J(a,b) a##b\n#define G(a,b) J(a,b)\n#define REC REC\n");
            src.push_str(&alloc, "G(fn_, W) REC\n");

            for step in 0..steps {
                let action = tape.int_in::<u8>(0..=4, "action");
                let align_choice = tape.int_in::<u8>(0..=4, "align");
                let align_val: u32 = 1u32 << align_choice; // 1, 2, 4, 8, 16
                let label = tape.int_in::<u8>(0..=2, "label"); // 0 = unlabeled, 1 = L1, 2 = L2
                match action {
                    0 => {
                        // push, align
                        src.push_str(&alloc, "#pragma pack(push, ");
                        push_u64_decimal(&mut src, &alloc, align_val as u64);
                        src.push_str(&alloc, ")\n");
                        model_stack.push(&alloc, (0, model_pack));
                        model_pack = Some(align_val);
                    }
                    1 => {
                        // push, label, align
                        src.push_str(&alloc, "#pragma pack(push, ");
                        let tag = if label <= 1 { 1 } else { 2 };
                        src.push_str(&alloc, if tag == 1 { "L1" } else { "L2" });
                        src.push_str(&alloc, ", ");
                        push_u64_decimal(&mut src, &alloc, align_val as u64);
                        src.push_str(&alloc, ")\n");
                        model_stack.push(&alloc, (tag, model_pack));
                        model_pack = Some(align_val);
                    }
                    2 => {
                        // pop (unlabeled)
                        src.push_str(&alloc, "#pragma pack(pop)\n");
                        if let Some((_, saved)) = model_stack.pop() {
                            model_pack = saved;
                        }
                    }
                    3 => {
                        // pop (labeled)
                        let tag = if label <= 1 { 1 } else { 2 };
                        src.push_str(&alloc, "#pragma pack(pop, ");
                        src.push_str(&alloc, if tag == 1 { "L1" } else { "L2" });
                        src.push_str(&alloc, ")\n");
                        if let Some(pos) = model_stack.as_slice().iter().rposition(|&(t, _)| t == tag) {
                            model_pack = model_stack[pos].1;
                            while model_stack.len() > pos {
                                model_stack.pop();
                            }
                        }
                    }
                    _ => {
                        // direct set or reset
                        if align_choice == 0 {
                            src.push_str(&alloc, "#pragma pack()\n");
                            model_pack = None;
                        } else {
                            src.push_str(&alloc, "#pragma pack(");
                            push_u64_decimal(&mut src, &alloc, align_val as u64);
                            src.push_str(&alloc, ")\n");
                            model_pack = Some(align_val);
                        }
                    }
                }
                // Emit a marker token at each step so pack events stay distinct.
                src.push_str(&alloc, "t");
                push_i64_decimal(&mut src, &alloc, step as i64);
                src.push(&alloc, '\n');
            }

            let mut pp = LinearGuard::new(Preprocessor::new(), move |p: Preprocessor<'_>| p.free(&alloc));
            pp.preprocess_buffer(
                &alloc,
                arm64_macos_target(),
                CDialect::Gnu23,
                Lang::C,
                RelPath::new("sim_pack.h").expect("path"),
                src.as_str().as_bytes(),
            )
            .map_err(|_| broke!(oracle: "preprocess failed on valid pack/macro program"))?;

            if pp.current_pack() != model_pack {
                return Err(broke!(oracle: "pack stack mismatch"));
            }
            // Verify pasted token and blue-painted recursion token.
            let mut expected_fn = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'_>| s.free(&alloc),
            );
            expected_fn.push_str(&alloc, "fn_");
            expected_fn.push_str(&alloc, suffix_str);
            if pp.tokens().len() < 2
                || pp.token_text(pp.tokens()[0]) != expected_fn.as_str()
                || pp.token_text(pp.tokens()[1]) != "REC"
            {
                return Err(broke!(oracle: "macro paste or blue-paint mismatch"));
            }
            Ok(())
        })?;
        counting.assert_empty();
        Ok(())
    });
}

#[test]
fn sim_deterministic_include_dag_and_read_lists() {
    check(Config::cases(100), |tape: &Tape| -> Result<(), Broke> {
        let use_once_a = tape.coin("once_a");
        let use_guard_b = tape.coin("guard_b");
        let inc_a_twice = tape.coin("inc_a_twice");
        let inc_b_from_a = tape.coin("inc_b_from_a");
        let angled_b = tape.coin("angled_b");

        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let req_alloc = erased.handle();

        with_brand(|brand| -> Result<(), Broke> {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut root_src = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'_>| s.free(&alloc),
            );
            root_src.push_str(&alloc, "#include \"a.h\"\n");
            if inc_a_twice {
                root_src.push_str(&alloc, "#include \"a.h\"\n");
            }
            root_src.push_str(&alloc, if angled_b { "#include <b.h>\n" } else { "#include \"b.h\"\n" });
            root_src.push_str(&alloc, "ROOT_END\n");

            let mut a_src = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'_>| s.free(&alloc),
            );
            if use_once_a {
                a_src.push_str(&alloc, "#pragma once\n");
            }
            if inc_b_from_a {
                a_src.push_str(&alloc, if angled_b { "#include <b.h>\n" } else { "#include \"b.h\"\n" });
            }
            a_src.push_str(&alloc, "IN_A\n");

            let mut b_src = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'_>| s.free(&alloc),
            );
            if use_guard_b {
                b_src.push_str(&alloc, "#ifndef B_GUARD\n#define B_GUARD\nIN_B\n#endif\n");
            } else {
                b_src.push_str(&alloc, "IN_B\n");
            }

            fn run_once<'id, 'r, A: Allocator>(
                alloc: &BrandedAlloc<'id, A>,
                req_alloc: Alloc<'r>,
                root_bytes: &[u8],
                a_bytes: &[u8],
                b_bytes: &[u8],
                out_tokens: &mut UnmanagedString<'id>,
                out_reads: &mut UnmanagedString<'id>,
            ) -> Result<(), Broke> {
                let req = make_request(req_alloc, &["root.h"], &["inc"], &[]);
                let mut pp = LinearGuard::new(
                    Preprocessor::new(),
                    move |p: Preprocessor<'id>| p.free(alloc),
                );
                let mut st = pp
                    .step(
                        alloc,
                        PpInput::Begin {
                            request: &req,
                            target: arm64_macos_target(),
                            dialect: CDialect::Gnu11,
                            lang: Lang::C,
                        },
                    )
                    .map_err(|_| broke!(oracle: "begin failed"))?;
                let mut fno = 0u32;
                while st == FrontState::Reading {
                    let pending = pp
                        .pending_read()
                        .ok_or_else(|| broke!(oracle: "missing pending read"))?;
                    let req_name = pending.name().as_str();
                    out_reads.push_str(alloc, req_name);
                    out_reads.push(alloc, ';');

                    let mut resolved: Option<(Root, UnmanagedString<'id>, &[u8])> = None;
                    for k in 0..pending.len() {
                        let dir = pending.dir(k).expect("dir");
                        let mut cand: UnmanagedString<'_> = UnmanagedString::new();
                        if let Some(p) = dir.path {
                            cand.push_str(alloc, p.as_str());
                            cand.push(alloc, '/');
                        }
                        cand.push_str(alloc, req_name);
                        let found_bytes: Option<&[u8]> = match (dir.root, cand.as_str()) {
                            (Root::Package, "root.h") => Some(root_bytes),
                            (Root::Package, "a.h") => Some(a_bytes),
                            (Root::Package, "inc/b.h") => Some(b_bytes),
                            _ => None,
                        };
                        if let Some(bytes) = found_bytes {
                            resolved = Some((dir.root, cand, bytes));
                            break;
                        }
                        cand.free(alloc);
                    }
                    st = match resolved {
                        Some((r, pstr, bytes)) => {
                            let place = Place {
                                root: r,
                                path: RelPath::new(pstr.as_str()).expect("rel"),
                            };
                            let step_res = pp.step(
                                alloc,
                                PpInput::File { file: FileNo(fno), place, text: bytes },
                            );
                            fno += 1;
                            pstr.free(alloc);
                            step_res.map_err(|_| broke!(oracle: "step file failed"))?
                        }
                        None => pp
                            .step(alloc, PpInput::Missing)
                            .map_err(|_| broke!(oracle: "unexpected missing"))?,
                    };
                }
                if st != FrontState::Done {
                    return Err(broke!(oracle: "did not reach Done"));
                }
                let rendered = render_tokens(&pp, alloc);
                out_tokens.push_str(alloc, rendered.as_str());
                rendered.free(alloc);
                Ok(())
            }

            let mut toks1 = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'_>| s.free(&alloc),
            );
            let mut reads1 = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'_>| s.free(&alloc),
            );
            let mut toks2 = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'_>| s.free(&alloc),
            );
            let mut reads2 = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'_>| s.free(&alloc),
            );

            run_once(
                &alloc,
                req_alloc,
                root_src.as_str().as_bytes(),
                a_src.as_str().as_bytes(),
                b_src.as_str().as_bytes(),
                &mut toks1,
                &mut reads1,
            )?;
            run_once(
                &alloc,
                req_alloc,
                root_src.as_str().as_bytes(),
                a_src.as_str().as_bytes(),
                b_src.as_str().as_bytes(),
                &mut toks2,
                &mut reads2,
            )?;

            if toks1.as_str() != toks2.as_str() {
                return Err(broke!(oracle: "non-deterministic token output"));
            }
            if reads1.as_str() != reads2.as_str() {
                return Err(broke!(oracle: "non-deterministic read list"));
            }
            Ok(())
        })?;
        counting.assert_empty();
        Ok(())
    });
}
