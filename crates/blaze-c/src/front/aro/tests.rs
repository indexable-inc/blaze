//! Unit tests, zero-stored-allocator layout proofs, leak-checked `Counting::assert_empty()`
//! runs, and `blaze-sim` property tests for `front::aro`.

#![blaze::sans_io]

use core::mem::size_of;

use blaze_own::testing::{Counting, TestHeap};
use blaze_own::cap::{CompactString, CompactVec};
use blaze_own::{Alloc, DropWith, Erased, LinearGuard};
use blaze_sim::{Broke, Config, Tape, broke, check};

use super::ast::{Ast, AstError, BinaryOp, BuiltinTyKind, MOST_DEPTH, NodeId, NodeKind, UnaryOp};
use super::lex::{
    Keyword, Lang, Lexer, RawToken, TokenFlags, TokenKind, parse_char_literal, parse_int_literal,
};
use super::pp::{
    FIXED_DATE, FIXED_TIME, FIXED_TIMESTAMP, Interner, MacroTable, PackEvent, PpError, PpInput,
    PpToken, Preprocessor, Sym,
};
use super::source::{SourceMap, Span};
use super::{AroFrontEnd, FrontParseError, ParseError};
use crate::{
    CAbi, CDialect, CSafetyMode, CTarget, Define, DefineValue, Endian, FileNo, FrontEffect, FrontState,
    HeaderId, Place, RelPath, Request, Root, Scalar, SearchList, must_err, must_ok, must_some,
};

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
fn render_tokens(pp: &Preprocessor) -> CompactString using alloc: Alloc<'_> {
    let mut out = CompactString::new();
    for (i, &tok) in pp.tokens().iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        out.push_str(pp.token_text(tok));
    }
    out
}

fn push_u64_decimal(
    out: &mut CompactString,
    mut v: u64,
) using alloc: Alloc<'_> {
    if v == 0 {
        out.push('0');
        return;
    }
    let mut buf = [0u8; 24];
    let mut i = buf.len();
    while v > 0 {
        i -= 1;
        buf[i] = b'0' + must_ok(u8::try_from(v % 10), "decimal digit");
        v /= 10;
    }
    let s = must_ok(core::str::from_utf8(&buf[i..]), "ASCII");
    out.push_str(s);
}

fn make_request<'r>(
    headers: &[&'r str],
    includes: &[&'r str],
    defines: &[Define<'r>],
) -> Request<'r> using alloc: Alloc<'r> {
    let mut request = Request::new("test_mod", alloc);
    for &header in headers {
        request.headers.push(must_ok(RelPath::new(header), "valid relpath"));
    }
    for &dir in includes {
        request.include.push(must_ok(RelPath::new(dir), "valid relpath"));
    }
    request.defines.extend_from_slice(defines);
    request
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
        assert_eq!(size_of::<SourceMap>(), 16);
        assert_eq!(size_of::<Interner>(), 48);
        assert_eq!(size_of::<MacroTable>(), 64);
        assert_eq!(size_of::<Ast>(), 128);
        assert_eq!(size_of::<Lexer<'_>>(), 24);
        assert_eq!(size_of::<super::source::SourceFile>(), 112);
        // Zero stored allocator handles anywhere inside Preprocessor or AroFrontEnd.
        assert_eq!(size_of::<Preprocessor>(), 608);
        assert_eq!(size_of::<AroFrontEnd>(), 736);
    }

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut front = AroFrontEnd::new();
        must_ok(
            front.preprocess_buffer(
                arm64_macos_target(),
                CDialect::Gnu23,
                Lang::C,
                must_ok(RelPath::new("smoke.h"), "path"),
                b"#define X 42\nint y = X;\n",
            ),
            "preprocess",
        );
        let rendered = render_tokens(front.preprocessor());
        assert_eq!(rendered.as_str(), "int y = 42 ;");
        rendered.drop_with(alloc);
        front.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn phase_1_2_line_splicing_and_item_relative_spans() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut sm = SourceMap::new();
        // UTF-8 BOM (3 bytes) + CRLF + backslash-space-CRLF splice inside identifier.
        let raw = b"\xEF\xBB\xBFint a;\r\nfo\\  \r\no = 1;\rbar";
        let id = must_ok(
            sm.add_file(Root::Package, must_ok(RelPath::new("dir/splice.h"), "path"), raw),
            "add file",
        );
        let sf = must_some(sm.get(id), "exists");
        assert_eq!(sf.content_digest(), crate::model::content_digest(raw));
        assert_eq!(sf.spliced_bytes(), b"int a;\nfoo = 1;\nbar");
        assert_eq!(sf.header(), HeaderId(0));

        // Verify exact raw byte mapping for `int`, `foo`, and `bar`.
        let mut lex = Lexer::new(sf.spliced_bytes(), CDialect::Gnu23, Lang::C);
        let t_int = lex.next_token();
        let s_int = sf.span_of(t_int.start, t_int.end());
        assert_eq!(s_int, Span::new(id, 3, 3)); // skips 3-byte BOM
        assert_eq!(sf.line_col(s_int.at), (1, 4));

        // Advance to `foo` (after `a`, `;`, `\n`).
        assert_eq!(lex.next_token().bytes(sf.spliced_bytes()), b"a");
        assert_eq!(lex.next_token().bytes(sf.spliced_bytes()), b";");
        assert_eq!(lex.next_token().kind, TokenKind::Newline);
        let t_foo = lex.next_token();
        assert_eq!(t_foo.bytes(sf.spliced_bytes()), b"foo");
        let s_foo = sf.span_of(t_foo.start, t_foo.end());
        // Raw bytes for `fo\  \r\no` start right after `\xEF\xBB\xBFint a;\r\n` (3 + 8 = 11), len = 8
        assert_eq!(&raw[crate::at(s_foo.at)..crate::at(s_foo.end())], b"fo\\  \r\no");
        assert_eq!(sf.line_col(s_foo.at), (2, 1));
        assert_eq!(sf.logical_line(t_foo.start), 2);
        // The `o` byte at `t_foo.start + 2` lives on physical line 3!
        assert_eq!(sf.logical_line(t_foo.start + 2), 3);

        // Item-relative span helper (Rule 71).
        assert_eq!(s_foo.relative_to(s_int.at), (8, 8));

        sm.drop_with(alloc);
    }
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
    // The four-byte limit counts UTF-8 execution bytes after escape expansion.
    assert_eq!(parse_char_literal(b"'abcd'"), Some(0x6162_6364));
    assert_eq!(parse_char_literal(br"'ab\u00e9'"), Some(0x6162_c3a9));
    assert_eq!(parse_char_literal(b"'abcde'"), None);
    assert_eq!(parse_char_literal(br"'abc\u00e9'"), None);
}

#[test]
fn pcre2_suffix_token_pasting_and_rescan() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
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
        must_ok(pp.preprocess_buffer(
            arm64_macos_target(),
            CDialect::Gnu11,
            Lang::C,
            must_ok(RelPath::new("pcre2.h"), "path"),
            src,
        ), "preprocess");
        let text = render_tokens(&pp);
        assert_eq!(
            text.as_str(),
            "int pcre2_compile_8 ( void ) ; int pcre2_compile_PCRE2_CODE_UNIT_WIDTH ( void ) ;"
        );
        text.drop_with(alloc);
        pp.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn blue_paint_direct_mutual_and_deferred_recursion() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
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
        must_ok(pp.preprocess_buffer(
            arm64_macos_target(),
            CDialect::Gnu11,
            Lang::C,
            must_ok(RelPath::new("rec.h"), "path"),
            src,
        ), "preprocess");
        let text = render_tokens(&pp);
        // `SELF` -> SELF, `FN(9)` -> FN ( 9 ), `A` -> A + 2 + 1, `DEFER(HI)()` -> HI ( ), `EXPAND(DEFER(HI)())` -> 77
        assert_eq!(text.as_str(), "SELF FN ( 9 ) A + 2 + 1 HI ( ) 77");
        text.drop_with(alloc);
        pp.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn stringification_variadic_and_va_opt() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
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
        must_ok(pp.preprocess_buffer(
            arm64_macos_target(),
            CDialect::Gnu23,
            Lang::C,
            must_ok(RelPath::new("va.h"), "path"),
            src,
        ), "preprocess");
        let text = render_tokens(&pp);
        assert_eq!(
            text.as_str(),
            "\"VAL\" \"123\" \"a + \\\"hi\\\\n\\\"\" printf ( \"a\" ) printf ( \"b\" , 1 , 2 ) printf ( \"c\" ) printf ( \"d\" ) printf ( \"e\" , 9 )"
        );
        text.drop_with(alloc);
        pp.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn macro_parameters_and_stringification_are_validated_at_definition() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let path = must_ok(RelPath::new("define.h"), "path");
        for dialect in CDialect::ALL {
            for source in [
                &b"#define F(x) #\n"[..],
                &b"#define F(x) #1\n"[..],
                &b"#define F(x) #other\n"[..],
                &b"#define F(__VA_ARGS__, ...) __VA_ARGS__\n"[..],
            ] {
                let mut pp = Preprocessor::new();
                let result = pp.preprocess_buffer(arm64_macos_target(), dialect, Lang::C, path, source);
                assert!(matches!(result, Err(PpError::MalformedDirective { .. })));
                pp.drop_with(alloc);
            }
            let mut pp = Preprocessor::new();
            must_ok(pp.preprocess_buffer(
                arm64_macos_target(), dialect, Lang::C, path,
                b"#define HASH #\n#define STR(...) #__VA_ARGS__\nHASH STR(word)\n",
            ), "object hash and variadic stringification");
            let text = render_tokens(&pp);
            assert_eq!(text.as_str(), "# \"word\"");
            text.drop_with(alloc);
            pp.drop_with(alloc);

            let mut pp = Preprocessor::new();
            let result = pp.preprocess_buffer(
                arm64_macos_target(), dialect, Lang::C, path,
                b"#define STR(args...) #args\nSTR(word)\n",
            );
            match dialect {
                CDialect::C11 | CDialect::C17 | CDialect::C23 => {
                    assert!(matches!(result, Err(PpError::MalformedDirective { .. })));
                }
                CDialect::Gnu11 | CDialect::Gnu17 | CDialect::Gnu23 => {
                    must_ok(result, "GNU named variadic parameter");
                    let text = render_tokens(&pp);
                    assert_eq!(text.as_str(), "\"word\"");
                    text.drop_with(alloc);
                }
            }
            pp.drop_with(alloc);
        }
    }
    counting.assert_empty();
}

#[test]
fn variadic_omission_and_comma_elision_follow_the_dialect() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let path = must_ok(RelPath::new("variadic.h"), "path");
        for dialect in CDialect::ALL {
            let mut pp = Preprocessor::new();
            let result = pp.preprocess_buffer(
                arm64_macos_target(), dialect, Lang::C, path,
                b"#define F(x, ...) x , ## __VA_ARGS__\nF(one)\n",
            );
            match dialect {
                CDialect::C11 | CDialect::C17 => {
                    assert!(matches!(result, Err(PpError::MacroArgCountMismatch {
                        expected: 2, got: 1, ..
                    })));
                }
                CDialect::C23 | CDialect::Gnu11 | CDialect::Gnu17 | CDialect::Gnu23 => {
                    must_ok(result, "omitted variadic tail");
                    let text = render_tokens(&pp);
                    assert_eq!(text.as_str(), if dialect == CDialect::C23 { "one ," } else { "one" });
                    text.drop_with(alloc);
                }
            }
            pp.drop_with(alloc);

            let mut pp = Preprocessor::new();
            must_ok(pp.preprocess_buffer(
                arm64_macos_target(), dialect, Lang::C, path,
                b"#define F(x, ...) x , ## __VA_ARGS__\nF(two,)\n",
            ), "explicit empty variadic tail");
            let text = render_tokens(&pp);
            assert_eq!(text.as_str(), "two ,");
            text.drop_with(alloc);
            pp.drop_with(alloc);
        }
    }
    counting.assert_empty();
}

#[test]
fn object_rescan_limits_hide_set_growth() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut src = CompactString::new();
        for i in 0..=must_ok(u64::try_from(super::pp::MAX_EXPANSION_DEPTH), "depth fits u64") {
            src.push_str("#define M");
            push_u64_decimal(&mut src, i);
            src.push_str(" M");
            push_u64_decimal(&mut src, i + 1);
            src.push('\n');
        }
        src.push_str("M0\n");
        let mut pp = Preprocessor::new();
        let err = must_err(pp.preprocess_buffer(
            arm64_macos_target(), CDialect::C11, Lang::C,
            must_ok(RelPath::new("rescan.h"), "path"), src.as_str().as_bytes(),
        ), "bounded hide sets");
        assert!(matches!(err, PpError::ExpansionLimitExceeded { .. }));
        pp.drop_with(alloc);
        src.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn nested_macro_prescan_stops_at_depth_limit() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut src = CompactString::new();
        src.push_str("#define ID(x) x\n");
        for _ in 0..=super::pp::MAX_EXPANSION_DEPTH {
            src.push_str("ID(");
        }
        src.push('1');
        for _ in 0..=super::pp::MAX_EXPANSION_DEPTH {
            src.push(')');
        }
        let mut pp = Preprocessor::new();
        let err = must_err(pp.preprocess_buffer(
            arm64_macos_target(), CDialect::C11, Lang::C,
            must_ok(RelPath::new("depth.h"), "path"), src.as_str().as_bytes(),
        ), "bounded macro argument prescan");
        assert!(matches!(err, PpError::ExpansionLimitExceeded { .. }));
        pp.drop_with(alloc);
        src.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn empty_variadic_arguments_and_nested_elif_are_bounded() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let path = must_ok(RelPath::new("limits.h"), "path");
        let mut src = CompactString::new();
        src.push_str("#define IGNORE(...) 1\nIGNORE(");
        for _ in 0..4096 {
            src.push(',');
        }
        src.push_str(")\n");
        let mut pp = Preprocessor::new();
        let err = must_err(pp.preprocess_buffer(
            arm64_macos_target(), CDialect::C11, Lang::C, path, src.as_str().as_bytes(),
        ), "4097 arguments, even though none will be substituted");
        assert!(matches!(err, PpError::ExpansionLimitExceeded { .. }));
        pp.drop_with(alloc);
        src.drop_with(alloc);

        let mut src = CompactString::new();
        src.push_str("#if 0\n#elif ");
        for _ in 0..=super::pp::MAX_EXPR_DEPTH {
            src.push('(');
        }
        src.push('1');
        for _ in 0..=super::pp::MAX_EXPR_DEPTH {
            src.push(')');
        }
        src.push_str("\n#endif\n");
        let mut pp = Preprocessor::new();
        let err = must_err(pp.preprocess_buffer(
            arm64_macos_target(), CDialect::C11, Lang::C, path, src.as_str().as_bytes(),
        ), "nested elif");
        assert!(matches!(err, PpError::ExprDepthExceeded { .. }));
        pp.drop_with(alloc);
        src.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn if_signed_unsigned_promotion_short_circuit_and_builtins() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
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
        must_ok(pp.preprocess_buffer(
            arm64_macos_target(),
            CDialect::Gnu23,
            Lang::C,
            must_ok(RelPath::new("cond.h"), "path"),
            src,
        ), "preprocess");
        let text = render_tokens(&pp);
        assert_eq!(
            text.as_str(),
            "SIGNED_OK UNSIGNED_PROMOTED_OK TERNARY_OK SHORT_CIRCUIT_OK BUILTINS_OK SHIFT_CHAR_OK ELIFDEF_OK C23_BOOL_OK"
        );
        text.drop_with(alloc);
        pp.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn if_invalid_operations_are_diagnosed_only_when_evaluated() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        for source in [
            &b"#if 9223372036854775808\n#endif\n"[..],
            &b"#if 9223372036854775807 + 1\n#endif\n"[..],
            &b"#if -9223372036854775807 - 2\n#endif\n"[..],
            &b"#if 4611686018427387904 * 2\n#endif\n"[..],
            &b"#if -(-9223372036854775807 - 1)\n#endif\n"[..],
            &b"#if (-9223372036854775807 - 1) / -1\n#endif\n"[..],
            &b"#if (-9223372036854775807 - 1) % -1\n#endif\n"[..],
            &b"#if 1 << 63\n#endif\n"[..],
            &b"#if -1 << 1\n#endif\n"[..],
            &b"#if 1U << 64\n#endif\n"[..],
            &b"#if 1 >> -1\n#endif\n"[..],
            &b"#if (0, 1)\n#endif\n"[..],
        ] {
            let mut pp = Preprocessor::new();
            let err = must_err(pp.preprocess_buffer(
                arm64_macos_target(), CDialect::C11, Lang::C,
                must_ok(RelPath::new("overflow.h"), "path"), source,
            ), "invalid integer expression");
            assert!(matches!(err, PpError::InvalidExpr { .. }));
            pp.drop_with(alloc);
        }
        let mut pp = Preprocessor::new();
        must_ok(pp.preprocess_buffer(
            arm64_macos_target(), CDialect::C11, Lang::C,
            must_ok(RelPath::new("skip.h"), "path"),
            br#"
#if (1 || (9223372036854775807 + 1)) && !(0 && (1 >> -1)) && (1 || (0, 1))
SKIP
#endif
#if (1 ? -1 : (1U << 64)) > 0 && (-2 >> 1U) == -1
TYPE
#endif
#if (0xffffffffffffffffU + 1) == 0 && (1U << 63) > 0
WRAP
#endif
"#,
        ), "conditional evaluation");
        let text = render_tokens(&pp);
        assert_eq!(text.as_str(), "SKIP TYPE WRAP");
        text.drop_with(alloc);
        pp.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn active_directives_cannot_silently_discard_input() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        for source in [
            &b"#embed \"data.bin\"\n"[..],
            &b"#include <a.h> extra\n"[..],
            &b"#line 0\n"[..],
            &b"#line 1U\n"[..],
            &b"#line 2147483648\n"[..],
            &b"#line 9223372036854775808\n"[..],
            &b"#pragma pack(1, 2)\n"[..],
            &b"#pragma pack(push 4)\n"[..],
            &b"#pragma pack(push, tag, 1, 2)\n"[..],
            &b"#pragma pack(pop,, tag)\n"[..],
            &b"#pragma pack(pop, tag,)\n"[..],
            &b"#ifdef A || B\n#endif\n"[..],
            &b"#if 0\n#elifndef A B\n#endif\n"[..],
        ] {
            let mut pp = Preprocessor::new();
            let error = must_err(pp.preprocess_buffer(
                arm64_macos_target(), CDialect::C23, Lang::C,
                must_ok(RelPath::new("directive.h"), "path"), source,
            ), "malformed or unsupported directive");
            assert!(matches!(error, PpError::MalformedDirective { .. }));
            pp.drop_with(alloc);
        }
    }
    counting.assert_empty();
}

#[test]
fn if_divide_by_zero_is_typed_error() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut pp = Preprocessor::new();
        let err = must_err(
            pp.preprocess_buffer(
                arm64_macos_target(),
                CDialect::Gnu11,
                Lang::C,
                must_ok(RelPath::new("div0.h"), "path"),
                b"#if 1 / 0\n#endif\n",
            ),
            "must refuse divide by zero",
        );
        assert!(matches!(err, PpError::DivideByZero { .. }));
        pp.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn error_warning_line_and_computed_include_directives() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {

        // 1. `#error` produces typed `PpError::ErrorDirective`.
        let mut pp_err = Preprocessor::new();
        let err = must_err(
            pp_err.preprocess_buffer(
                arm64_macos_target(),
                CDialect::Gnu11,
                Lang::C,
                must_ok(RelPath::new("err.h"), "path"),
                b"#error unsupported target\n",
            ),
            "must return ErrorDirective",
        );
        let PpError::ErrorDirective { message, .. } = err else {
            panic!("expected ErrorDirective, got {err:?}");
        };
        assert_eq!(pp_err.interner().get_str(message), Some("unsupported target"));
        pp_err.drop_with(alloc);

        // 2. `#warning` records warning + `#line` adjusts `__LINE__`.
        let mut pp_warn = Preprocessor::new();
        must_ok(
            pp_warn.preprocess_buffer(
                arm64_macos_target(),
                CDialect::Gnu11,
                Lang::C,
                must_ok(RelPath::new("warn.h"), "path"),
                br#"#warning heads up
#define LINE_NO 0500
#line LINE_NO \
"virtual.h"
__LINE__ __FILE__
#line 42
__LINE__ __FILE__
"#,
            ),
            "warn + line",
        );
        assert_eq!(pp_warn.warnings().len(), 1);
        assert_eq!(pp_warn.interner().get_str(pp_warn.warnings()[0].message), Some("heads up"));
        let rendered = render_tokens(&pp_warn);
        assert_eq!(rendered.as_str(), r#"500 "virtual.h" 42 "virtual.h""#);
        rendered.drop_with(alloc);
        pp_warn.drop_with(alloc);

        // 3. Computed `#include MACRO` + `#undef` invalidating include guard memoization!
        let req = make_request(&["root.h"], &["inc"], &[]);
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
        let mut st = must_ok(
            pp.step(
                PpInput::Begin {
                    request: &req,
                    target: arm64_macos_target(),
                    dialect: CDialect::Gnu11,
                    lang: Lang::C,
                },
            ),
            "begin",
        );
        let mut fno = 0u32;
        let mut dyn_reads = 0u32;
        while st == FrontState::Reading {
            let pending = must_some(pp.pending_read(), "pending");
            if pending.name().as_str() == "dyn.h" {
                dyn_reads += 1;
            }
            let mut cand = LinearGuard::new(
                CompactString::new(),
                move |s: CompactString| s.drop_with(alloc),
            );
            let mut found = None;
            for k in 0..pending.len() {
                let d = must_some(pending.dir(k), "dir");
                cand.clear();
                if let Some(p) = d.path {
                    cand.push_str(p.as_str());
                    cand.push('/');
                }
                cand.push_str(pending.name().as_str());
                if let Some(&(r, _, bytes)) =
                    vfs.iter().find(|&&(vr, vp, _)| vr == d.root && vp == cand.as_str())
                {
                    found = Some((r, bytes));
                    break;
                }
            }
            st = match found {
                Some((r, bytes)) => {
                    let place = Place { root: r, path: must_ok(RelPath::new(cand.as_str()), "rel") };
                    let res = pp.step(PpInput::File { file: FileNo(fno), place, text: bytes });
                    fno += 1;
                    must_ok(res, "file")
                }
                None => must_ok(pp.step(PpInput::Missing), "missing"),
            };
        }
        assert_eq!(st, FrontState::Done);
        // 1st include reads dyn.h; 2nd is skipped by DYN_H guard; after `#undef DYN_H`, 3rd reads again!
        assert_eq!(dyn_reads, 2);
        let text = render_tokens(&pp);
        assert_eq!(text.as_str(), "DYN_TOK DYN_TOK");
        text.drop_with(alloc);
        pp.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn pragma_pack_push_pop_stack_and_labels() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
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
        must_ok(pp.preprocess_buffer(
            arm64_macos_target(),
            CDialect::Gnu11,
            Lang::C,
            must_ok(RelPath::new("pack.h"), "path"),
            src,
        ), "preprocess");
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
        pp.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn include_paths_reject_drive_prefixes_after_normalization() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        for source in [
            &b"#include \"C:/outside.h\"\n"[..],
            &b"#define H \"dir/../c:outside.h\"\n#include H\n"[..],
            &b"#if __has_include(\"./D:/outside.h\")\n#endif\n"[..],
        ] {
            let mut pp = Preprocessor::new();
            let error = must_err(pp.preprocess_buffer(
                arm64_macos_target(), CDialect::C11, Lang::C,
                must_ok(RelPath::new("header.h"), "path"), source,
            ), "drive prefix");
            assert!(matches!(error, PpError::Path(crate::PlaceError::Absolute)));
            pp.drop_with(alloc);
        }
    }
    counting.assert_empty();
}

#[test]
fn include_guard_must_cover_pragmas_and_inactive_trailing_conditionals() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        for header in [
            &b"#pragma pack(1)\n#ifndef G\n#define G\nBODY\n#endif\n"[..],
            &b"#ifndef G\n#define G\nBODY\n#endif\n#pragma pack(1)\n"[..],
            &b"#ifndef G\n#define G\nBODY\n#endif\n#ifdef AGAIN\n#pragma pack(1)\n#endif\n"[..],
        ] {
            let req = make_request(&["root.h"], &["inc"], &[]);
            let mut pp = Preprocessor::new();
            let mut state = must_ok(pp.step(PpInput::Begin {
                request: &req,
                target: arm64_macos_target(),
                dialect: CDialect::Gnu11,
                lang: Lang::C,
            }), "begin");
            let root = &b"#include <h.h>\n#pragma pack(4)\n#define AGAIN\n#include <h.h>\n"[..];
            for (file, path, text) in [(0, "root.h", root), (1, "inc/h.h", header), (2, "inc/h.h", header)] {
                assert_eq!(state, FrontState::Reading);
                let place = Place { root: Root::Package, path: must_ok(RelPath::new(path), "path") };
                state = must_ok(pp.step(PpInput::File { file: FileNo(file), place, text }), "file");
            }
            assert_eq!(state, FrontState::Done);
            assert_eq!(pp.current_pack(), Some(1));
            assert_eq!(pp.tokens().len(), 1);
            assert_eq!(pp.token_text(pp.tokens()[0]), "BODY");
            pp.drop_with(alloc);
        }
    }
    counting.assert_empty();
}

#[test]
fn sans_io_includes_search_order_pragma_once_guards_and_has_include() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let defines = [Define {
            name: "USER_DEF",
            value: Some(DefineValue { negative: false, text: "99" }),
        }];
        let req = make_request(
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
#define STR_I(n) #n
#define STR(n) STR_I(n)
#if __has_include(STR(__COUNTER__))
#error unexpected computed header
#endif
__COUNTER__
#if !__has_include_next(<first.h>)
#error missing first include directory
#endif
#include <layered.h>
#if __has_include("local.h") && !__has_include(<missing_hdr.h>)
HAS_INC_OK
#endif
USER_DEF
"#,
            ),
            (Root::Package, "pkg/local.h", b"#pragma once\nFROM_LOCAL\n"),
            (Root::Package, "inc1/local.h", b"WRONG_SHADOW\n"),
            (Root::Package, "inc1/first.h", b"#error probe must not expand a header\n"),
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
            (Root::Shelf, "layered.h", b"#if __has_include_next(<first.h>) || __has_include_next(<layered.h>)\n#error past shelf\n#endif\nLAYER_SHELF\n"),
        ];

        let mut pp = Preprocessor::new();
        let mut state = must_ok(
            pp.step(
                PpInput::Begin {
                    request: &req,
                    target: arm64_macos_target(),
                    dialect: CDialect::Gnu11,
                    lang: Lang::C,
                },
            ),
            "begin",
        );

        let mut file_no = 0u32;
        let mut reads_issued = 0u32;
        let mut local_reads = 0u32;
        let mut guarded_reads = 0u32;

        while state == FrontState::Reading {
            // Verify `next_front_effect` constructs a real `crate::FrontEffect::Read`.
            let mut search_list = SearchList::new(alloc);
            let effect = must_ok(
                must_some(pp.next_front_effect(&mut search_list), "reading must yield effect"),
                "valid effect",
            );
            let FrontEffect::Read { name, search } = effect;
            reads_issued += 1;
            assert!(reads_issued <= 12, "repeated include probe");
            if name.as_str() == "local.h" {
                local_reads += 1;
            }
            if name.as_str() == "guarded.h" {
                guarded_reads += 1;
            }

            // Probe search dirs in exact order, matching `crate::import::Import`.
            let mut candidate = LinearGuard::new(
                CompactString::new(),
                move |s: CompactString| s.drop_with(alloc),
            );
            let mut found = None;
            for k in 0..search.len() {
                let dir = must_some(search.get(k), "in range");
                candidate.clear();
                if let Some(p) = dir.path {
                    candidate.push_str(p.as_str());
                    candidate.push('/');
                }
                candidate.push_str(name.as_str());
                if let Some(&(r, _, bytes)) =
                    vfs.iter().find(|&&(vr, vp, _)| vr == dir.root && vp == candidate.as_str())
                {
                    found = Some((r, bytes));
                    break;
                }
            }

            drop(search_list);

            state = match found {
                Some((root, bytes)) => {
                    let place = Place {
                        root,
                        path: must_ok(RelPath::new(candidate.as_str()), "valid"),
                    };
                    let fno = FileNo(file_no);
                    file_no += 1;
                    let res = pp.step(PpInput::File { file: fno, place, text: bytes });
                    must_ok(res, "step file")
                }
                None => must_ok(pp.step(PpInput::Missing), "step missing"),
            };
        }

        assert_eq!(state, FrontState::Done);
        // `#pragma once` prevented a 2nd read of `local.h`!
        assert_eq!(local_reads, 1);
        // Classic include guard prevented a 2nd read of `guarded.h`!
        assert_eq!(guarded_reads, 1);
        assert!(reads_issued >= 6);

        let text = render_tokens(&pp);
        assert_eq!(
            text.as_str(),
            "FROM_LOCAL FROM_GUARDED 1 LAYER1 LAYER2 LAYER_SHELF HAS_INC_OK 99"
        );
        text.drop_with(alloc);
        pp.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn deterministic_target_predefined_macros_zero_clock() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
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
        must_ok(
            pp_mac.preprocess_buffer(
                arm64_macos_target(),
                CDialect::Gnu17,
                Lang::C,
                must_ok(RelPath::new("m.h"), "path"),
                snippet,
            ),
            "mac",
        );
        let t_mac = render_tokens(&pp_mac);
        let mut expected_mac: CompactString = CompactString::new();
        expected_mac.push_str("1234 8 201710L ");
        expected_mac.push_str(FIXED_DATE);
        expected_mac.push(' ');
        expected_mac.push_str(FIXED_TIME);
        expected_mac.push(' ');
        expected_mac.push_str(FIXED_TIMESTAMP);
        expected_mac.push_str(" 0 1 \"m.h\" 2 ARM64 APPLE");
        assert_eq!(t_mac.as_str(), expected_mac.as_str());
        expected_mac.free();
        t_mac.free();
        pp_mac.free();

        // 2. x86_64-unknown-linux-gnu
        let mut pp_lin = Preprocessor::new();
        must_ok(
            pp_lin.preprocess_buffer(
                x86_64_linux_target(),
                CDialect::Gnu23,
                Lang::C,
                must_ok(RelPath::new("l.h"), "path"),
                snippet,
            ),
            "linux",
        );
        let t_lin = render_tokens(&pp_lin);
        assert!(t_lin.as_str().contains("202311L"));
        assert!(t_lin.as_str().contains("X64 LINUX"));
        assert!(!t_lin.as_str().contains("APPLE"));
        t_lin.free();
        pp_lin.free();

        // 3. big-endian 32-bit unsigned-char target
        let mut pp_be = Preprocessor::new();
        must_ok(
            pp_be.preprocess_buffer(
                big_endian_32_target(),
                CDialect::Gnu11,
                Lang::C,
                must_ok(RelPath::new("be.h"), "path"),
                snippet,
            ),
            "be",
        );
        let t_be = render_tokens(&pp_be);
        assert!(t_be.as_str().starts_with("4321 4 201112L"));
        assert!(t_be.as_str().contains("LINUX BE UCHAR"));
        t_be.free();
        pp_be.free();
    }
    counting.assert_empty();
}

#[test]
fn ast_soa_arena_and_iterative_depth_bound() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut ast = Ast::new();
        let span = Span::new(HeaderId(0), 0, 4);

        let lit_a = must_ok(ast.push_int_lit(0x1234_5678_9ABC_DEF0, true, span), "lit");
        let lit_b = must_ok(ast.push_int_lit(7, false, span), "lit");
        assert_eq!(ast.int_lit_value(lit_a), Some((0x1234_5678_9ABC_DEF0, true)));
        assert_eq!(ast.int_lit_value(lit_b), Some((7, false)));
        assert_eq!(must_some(ast.get(lit_a), "wide unsigned").flags, 3);
        assert_eq!(must_some(ast.get(lit_b), "narrow signed").flags, 0);

        let add = must_ok(ast.push_binary(BinaryOp::Add, lit_a, lit_b, span), "add");
        let neg = must_ok(ast.push_unary(UnaryOp::Neg, add, span), "neg");
        let cond = must_ok(ast.push_ternary(lit_b, neg, lit_a, span), "ternary");
        must_ok(ast.push_root(cond), "root");

        let mut count = 0usize;
        let visited = must_ok(
            ast.walk_preorder(cond, |row, _depth| {
                if count == 0 {
                    assert_eq!(row.kind, NodeKind::ExprTernary);
                }
                count += 1;
            }),
            "walk",
        );
        assert_eq!(visited, 7);
        assert_eq!(must_ok(ast.max_depth(cond), "depth"), 3);

        // Record + field with bitfield.
        let ty_int = must_ok(ast.push_builtin_ty(BuiltinTyKind::Int, 0, 0, span), "ty");
        let ty_ptr = must_ok(ast.push_pointer_ty(ty_int, 1, span), "ptr");
        let f0 = must_ok(ast.push_field_decl(Sym(1), ty_ptr, NodeId::NONE, span), "f0");
        let f1 = must_ok(ast.push_field_decl(Sym(2), ty_int, lit_b, span), "f1");
        let flist = must_ok(ast.push_list(&[f0, f1]), "list");
        let rec = must_ok(ast.push_record_decl(false, Sym(0), flist, span), "rec");
        assert_eq!(must_ok(ast.walk_preorder(rec, |_, _| {}), "walk rec"), 7);

        // Deep chain exceeding MOST_DEPTH must fail cleanly with DepthExceeded (no stack overflow!).
        let mut cur = lit_b;
        for _ in 0..(MOST_DEPTH + 10) {
            cur = must_ok(ast.push_unary(UnaryOp::BitNot, cur, span), "push");
        }
        let err = must_err(ast.max_depth(cur), "must hit depth bound");
        assert_eq!(err, AstError::DepthExceeded { max_depth: MOST_DEPTH });

        ast.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn parser_array_parameters_loops_and_initializers() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut front = AroFrontEnd::new();
        must_ok(
            front.preprocess_buffer(
                arm64_macos_target(),
                CDialect::Gnu23,
                Lang::C,
                must_ok(RelPath::new("sum.c"), "path"),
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
            ),
            "preprocess",
        );
        let root = must_ok(front.parse_preprocessed(), "parse");
        let ast = front.ast();
        assert_eq!(must_some(ast.get(root), "root").kind, NodeKind::TranslationUnit);
        assert_eq!(ast.list(must_some(ast.node_range(root), "declarations")), ast.roots());
        assert_eq!(ast.roots().len(), 1);
        let function = must_some(ast.fn_decl(ast.roots()[0]), "function");
        let interner = front.preprocessor().interner();
        assert_eq!(interner.get_bytes(function.name), b"sum");
        assert_eq!(function.safety, None);
        let params = ast.list(function.params);
        assert_eq!(params.len(), 2);
        let parameter = must_some(ast.get(params[0]), "array parameter");
        assert_eq!(parameter.kind, NodeKind::ParamDecl);
        let pointer = must_some(ast.get(NodeId(parameter.rhs)), "decayed pointer");
        assert_eq!(pointer.kind, NodeKind::TyPointer);
        let int = must_some(ast.get(NodeId(pointer.lhs)), "pointed-to type");
        assert_eq!(int.flags, BuiltinTyKind::Int.code() | (super::ast::DeclFlags::CONST << 8));

        let mut seen = [
            (NodeKind::StmtFor, false), (NodeKind::StmtIf, false), (NodeKind::StmtWhile, false),
            (NodeKind::StmtDoWhile, false), (NodeKind::StmtReturn, false), (NodeKind::StmtContinue, false),
            (NodeKind::StmtBreak, false), (NodeKind::StmtEmpty, false), (NodeKind::ExprIndex, false),
        ];
        let mut saw_offsets = false;
        let mut saw_add_assign = false;
        must_ok(ast.walk_preorder(root, |row, _| {
            for (kind, visited) in &mut seen {
                *visited |= *kind == row.kind;
            }
            if row.kind == NodeKind::VarDecl {
                let decl = must_some(ast.var_decl(row.id), "variable");
                if interner.get_bytes(decl.name) == b"offsets" {
                    let array = must_some(ast.get(decl.ty), "array type");
                    assert_eq!(array.kind, NodeKind::TyArray);
                    assert_eq!(ast.int_lit_value(NodeId(array.rhs)), Some((4, false)));
                    let list = ast.list(must_some(ast.node_range(decl.init), "initializer list"));
                    assert_eq!(list.len(), 4);
                    assert_eq!(ast.int_lit_value(list[3]), Some((4, false)));
                    saw_offsets = true;
                }
            }
            if row.kind == NodeKind::StmtFor {
                let parts = must_some(ast.for_stmt(row.id), "for parts");
                let init = must_some(ast.var_decl(parts.init), "loop initializer");
                assert_eq!(interner.get_bytes(init.name), b"i");
                assert_eq!(ast.int_lit_value(init.init), Some((0, false)));
                assert_eq!(must_some(ast.get(parts.cond), "condition").flags, BinaryOp::Lt.code());
                assert_eq!(must_some(ast.get(parts.step), "step").flags, UnaryOp::PreInc.code());
                assert_eq!(must_some(ast.get(parts.body), "body").kind, NodeKind::StmtCompound);
            }
            if row.kind == NodeKind::StmtIf {
                let arms = must_some(ast.if_arms(row.id), "if arms");
                assert_eq!(must_some(ast.get(arms.then_stmt), "then arm").kind, NodeKind::StmtContinue);
                assert_eq!(arms.else_stmt, NodeId::NONE);
            }
            if row.kind == NodeKind::ExprBinary && row.flags == BinaryOp::AddAssign.code() {
                saw_add_assign = true;
            }
        }), "walk");
        assert!(saw_offsets);
        assert!(saw_add_assign);
        for (kind, visited) in seen {
            assert!(visited, "preorder missed {kind:?}");
        }
        front.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn typedef_index_restores_each_shadowed_binding() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut front = AroFrontEnd::new();
        must_ok(front.preprocess_and_parse(
            arm64_macos_target(), CDialect::C11, Lang::C,
            must_ok(RelPath::new("scope.c"), "path"),
            br#"
typedef int T;
int f(int T) {
    { typedef long T; T x = 0; }
    T = 1;
    { int size_t = 2; size_t = T; }
    size_t n = 3;
    return T;
}
T value;
"#,
        ), "restore parameter, implicit type and file scope");
        assert_eq!(front.ast().roots().len(), 3);
        front.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn parser_typedef_scope_members_casts_and_safety() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut front = AroFrontEnd::new();
        let root = must_ok(
            front.preprocess_and_parse(
                arm64_macos_target(),
                CDialect::Gnu23,
                Lang::C,
                must_ok(RelPath::new("layout.c"), "path"),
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
            ),
            "preprocess and parse",
        );
        let ast = front.ast();
        let interner = front.preprocessor().interner();
        assert_eq!(ast.roots().len(), 5);
        assert_eq!(must_some(ast.get(ast.roots()[0]), "typedef").kind, NodeKind::TypedefDecl);
        let record = must_some(ast.get(ast.roots()[1]), "record");
        assert_eq!(record.kind, NodeKind::RecordDecl);
        assert_eq!(interner.get_bytes(Sym(record.lhs)), b"Entry");
        assert_eq!(ast.list(must_some(ast.node_range(record.id), "fields")).len(), 1);
        let alias = must_some(ast.get(ast.roots()[2]), "record typedef");
        assert_eq!(alias.kind, NodeKind::TypedefDecl);
        let alias_type = must_some(ast.get(NodeId(alias.rhs)), "record typedef type");
        assert_eq!(alias_type.kind, NodeKind::TyRecord);
        assert_eq!(NodeId(alias_type.rhs), record.id);

        let proto = must_some(ast.fn_decl(ast.roots()[3]), "prototype");
        assert_eq!(proto.body, NodeId::NONE);
        assert_eq!(must_some(ast.get(ast.list(proto.params)[0]), "unnamed parameter").lhs, Sym::NONE.0);
        let function = must_some(ast.fn_decl(ast.roots()[4]), "definition");
        assert_eq!(function.safety, Some(CSafetyMode::RawC));
        assert_eq!(must_some(ast.get(ast.roots()[4]), "definition row").flags, 2);
        let mut casts = 0;
        let mut members = [false; 2];
        let mut seen = [false; 6];
        must_ok(ast.walk_preorder(root, |row, _| {
            if row.kind == NodeKind::ExprCast {
                casts += 1;
                let ty = must_some(ast.get(NodeId(row.lhs)), "cast type");
                assert_eq!(ty.kind, NodeKind::TyNamed);
                assert_eq!(interner.get_bytes(Sym(ty.lhs)), b"Count");
            }
            if row.kind == NodeKind::ExprMember {
                assert_eq!(interner.get_bytes(Sym(row.rhs)), b"value");
                members[usize::from(row.flags)] = true;
                if row.flags == 1 {
                    let base = must_some(ast.get(NodeId(row.lhs)), "arrow base");
                    assert_eq!(base.kind, NodeKind::ExprBinary);
                    assert_eq!(base.flags, BinaryOp::Add.code());
                }
            }
            seen[0] |= row.kind == NodeKind::ExprSizeofType;
            seen[1] |= row.kind == NodeKind::ExprSizeofExpr;
            if row.kind == NodeKind::ExprCall {
                let callee = must_some(ast.get(NodeId(row.lhs)), "callee");
                assert_eq!(callee.kind, NodeKind::ExprIdent);
                assert_eq!(interner.get_bytes(Sym(callee.lhs)), b"transform");
                assert_eq!(ast.list(must_some(ast.node_range(row.id), "arguments")).len(), 1);
                seen[2] = true;
            }
            seen[3] |= row.kind == NodeKind::StmtAsm;
            seen[4] |= row.kind == NodeKind::ExprCharLit && row.lhs == u32::from(b'a');
            seen[5] |= row.kind == NodeKind::ExprBoolLit && row.lhs == 1;
        }), "walk");
        assert_eq!(casts, 2);
        assert_eq!(members, [true; 2]);
        assert_eq!(seen, [true; 6]);
        front.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn literal_types_follow_target_long_width_and_plain_char_sign() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        for (target, char_bits, long_flags) in [
            (arm64_macos_target(), u32::MAX, 2u16),
            (big_endian_32_target(), 255, 1),
        ] {
            let mut front = AroFrontEnd::new();
            must_ok(front.preprocess_and_parse(
                target, CDialect::C11, Lang::C, must_ok(RelPath::new("target.c"), "path"),
                br#"
#if ('\xff' < 0) == defined(__CHAR_UNSIGNED__)
#error wrong character sign
#endif
int ch = '\xff';
unsigned long a = 0xffffffffL;
long long b = 0xffffffffLL;
long long c = 4294967295L;
"#,
            ), "parse target literals");
            let ast = front.ast();
            assert_eq!(ast.roots().len(), 4);
            let ch = must_some(ast.var_decl(ast.roots()[0]), "ch").init;
            assert_eq!(must_some(ast.get(ch), "character").lhs, char_bits);
            for (&decl, flags) in ast.roots()[1..].iter().zip([long_flags, 2, 2]) {
                let init = must_some(ast.var_decl(decl), "integer").init;
                assert_eq!(must_some(ast.get(init), "literal").flags, flags);
            }
            front.drop_with(alloc);
        }
    }
    counting.assert_empty();
}

#[test]
fn parser_preserves_dialect_macro_and_integer_literal_semantics() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut front = AroFrontEnd::new();
        let root = must_ok(
            front.preprocess_and_parse(
                arm64_macos_target(),
                CDialect::C11,
                Lang::C,
                must_ok(RelPath::new("literals.c"), "path"),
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
            ),
            "preprocess and parse C11",
        );
        let ast = front.ast();
        assert_eq!(ast.list(must_some(ast.node_range(root), "declarations")).len(), 7);
        for (&decl, expected) in ast.roots()[..2].iter().zip([b"true".as_slice(), b"nullptr"]) {
            let name = must_some(ast.var_decl(decl), "C11 variable").name;
            assert_eq!(front.preprocessor().interner().get_bytes(name), expected);
        }
        let pointer = must_some(ast.var_decl(ast.roots()[2]), "pointer declaration");
        let cast = must_some(ast.get(pointer.init), "expanded NULL");
        assert_eq!(cast.kind, NodeKind::ExprCast);
        assert_eq!(ast.int_lit_value(NodeId(cast.rhs)), Some((0, false)));
        for (&decl, (bits, unsigned, wide)) in ast.roots()[3..].iter().zip([
            (0x8000000000000000, true, true),
            (0x8000000000000000, true, true),
            (0x100000000, false, true),
            (0x80000000, true, false),
        ]) {
            let init = must_some(ast.var_decl(decl), "integer declaration").init;
            assert_eq!(ast.int_lit_value(init), Some((bits, unsigned)));
            assert_eq!(must_some(ast.get(init), "literal").flags & 2 != 0, wide);
        }
        front.drop_with(alloc);
    }
    counting.assert_empty();
    assert_eq!(parse_int_literal(b"18446744073709551616U"), None);
    assert_eq!(parse_int_literal(b"0x10000000000000000"), None);
    assert_eq!(parse_int_literal(b"0x'1234"), None);
    assert_eq!(parse_int_literal(b"1'U"), None);
    assert_eq!(parse_int_literal(b"1wB"), None);
}

#[test]
fn ast_rejects_invalid_roots_and_truncated_payloads() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut ast = Ast::new();
        assert_eq!(ast.push_root(NodeId::NONE), Err(AstError::InvalidNode { id: NodeId::NONE }));
        assert!(ast.roots().is_empty());
        for (kind, lhs, rhs) in [
            (NodeKind::TranslationUnit, u32::MAX, 2),
            (NodeKind::FnDecl, 0, 0),
        ] {
            let id = must_ok(ast.push_node(kind, 0, lhs, rhs, Span::SYNTHETIC), "raw row");
            assert_eq!(ast.max_depth(id), Err(AstError::InvalidNode { id }));
            assert_eq!(ast.node_range(id), None);
        }
        let payload = must_ok(ast.push_extra(&[0, u32::MAX, 2, 0]), "invalid parameter range");
        let decl = must_ok(ast.push_node(NodeKind::FnDecl, 0, 0, payload.0, Span::SYNTHETIC), "decl");
        assert!(ast.fn_decl(decl).is_none());
        let ty = must_ok(
            ast.push_node(NodeKind::TyFunction, 0, 0, payload.0 + 1, Span::SYNTHETIC),
            "type",
        );
        assert!(ast.function_ty(ty).is_none());
        ast.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn parser_checks_int128_support_and_retains_each_packed_definition() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let path = must_ok(RelPath::new("types.c"), "path");
        let mut front = AroFrontEnd::new();
        assert!(matches!(
            front.preprocess_and_parse(
                big_endian_32_target(), CDialect::Gnu23, Lang::C, path, b"unsigned __int128 x;",
            ),
            Err(FrontParseError::Parse(ParseError::Syntax { span, .. })) if span.at == 9
        ));
        assert!(front.ast().is_empty());
        front.drop_with(alloc);

        let mut front = AroFrontEnd::new();
        must_ok(front.preprocess_and_parse(
            arm64_macos_target(), CDialect::Gnu23, Lang::C, path,
            b"#pragma pack(1)\nstruct A { __int128 x; };\n#pragma pack(2)\nunion B { int y; };\n",
        ), "packed declarations");
        let ast = front.ast();
        assert_eq!(ast.roots().len(), 4);
        for (index, pack) in [(0, 1), (1, 2)] {
            let record = must_some(ast.get(ast.roots()[index]), "record");
            let marker = must_some(ast.get(ast.roots()[index + 2]), "marker");
            assert_eq!(marker.kind, NodeKind::PragmaPack);
            assert_eq!(marker.lhs, pack);
            assert_eq!(marker.span, record.span);
        }
        front.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn parser_marks_packed_definitions_after_pack_is_restored() {
    let counting = Counting::new(TestHeap);
    for source in [
        b"#pragma pack(push, 1)\nstruct Pair { char a; int b; };\n#pragma pack(pop)\n".as_slice(),
        b"void f(void) {\n#pragma pack(push, 1)\nstruct Pair { char a; int b; };\n#pragma pack(pop)\n}\n",
    ] {
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut front = AroFrontEnd::new();
            must_ok(front.preprocess_and_parse(
                arm64_macos_target(),
                CDialect::Gnu23,
                Lang::C,
                must_ok(RelPath::new("pack.c"), "path"),
                source,
            ), "parse packed record");
            let ast = front.ast();
            assert_eq!(front.preprocessor().current_pack(), None);
            let marker = must_some(ast.get(ast.roots()[1]), "packed record marker");
            assert_eq!(marker.kind, NodeKind::PragmaPack);
            assert_eq!(marker.lhs, 1);
            front.drop_with(alloc);
        }
        counting.assert_empty();
    }
}

#[test]
fn parser_checks_function_declarators_before_parameter_adjustment() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let path = must_ok(RelPath::new("declarators.c"), "path");
        let mut front = AroFrontEnd::new();
        must_ok(front.preprocess_and_parse(
            arm64_macos_target(), CDialect::C11, Lang::C, path,
            b"int (*table[2])(void *); int (*factory(void))(int); int (*row(void))[2];",
        ), "pointers separate function and array operators");
        front.drop_with(alloc);
        for source in [
            b"int f(void)[2];".as_slice(),
            b"int (f(void))(int);",
            b"int table[2](void);",
            b"int f(int table[2](void));",
            b"int f(void x);",
            b"int f(int, void);",
            b"int f(...);",
        ] {
            let mut front = AroFrontEnd::new();
            assert!(matches!(
                front.preprocess_and_parse(arm64_macos_target(), CDialect::C11, Lang::C, path, source),
                Err(FrontParseError::Parse(ParseError::Syntax { .. }))
            ));
            assert!(front.ast().is_empty());
            front.drop_with(alloc);
        }
    }
    counting.assert_empty();
}

#[test]
fn parser_checks_record_bounds_and_long_bitfield_width() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let path = must_ok(RelPath::new("fields.c"), "path");
        let mut windows = x86_64_linux_target();
        windows.triple = "x86_64-pc-windows-msvc";
        windows.abi.long = windows.abi.int;
        windows.abi.long_double = windows.abi.double;
        let wide = &b"struct S { unsigned long bits:33; int one:-4294967295u; int :0; char tail[]; };"[..];
        let mut front = AroFrontEnd::new();
        must_ok(
            front.preprocess_and_parse(x86_64_linux_target(), CDialect::C11, Lang::C, path, wide),
            "33 bits fit LP64 long",
        );
        front.drop_with(alloc);
        for source in [
            wide,
            &b"struct S { int bits:0; };"[..],
            &b"struct S { int bits:+33; };"[..],
            &b"struct S { int bits:-1u; };"[..],
            &b"struct S { int count; char tail[]; int next; };"[..],
            &b"struct S { char tail[]; };"[..],
            &b"union S { int count; char tail[]; };"[..],
            &b"struct S {};"[..],
            &b"int a[0];"[..],
            &b"int a[+0];"[..],
            &b"int a[-1];"[..],
            &b"struct S { int x;\n#pragma pack(1)\nint y; };"[..],
        ] {
            let mut front = AroFrontEnd::new();
            assert!(matches!(
                front.preprocess_and_parse(windows, CDialect::C11, Lang::C, path, source),
                Err(FrontParseError::Parse(ParseError::Syntax { .. }))
            ));
            assert!(front.ast().is_empty());
            front.drop_with(alloc);
        }
    }
    counting.assert_empty();
}

#[test]
fn parser_refusals_restore_ast_and_release_scratch() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut front = AroFrontEnd::new();
        assert!(matches!(
            front.parse_preprocessed(),
            Err(ParseError::PreprocessorIncomplete { state: FrontState::Begin })
        ));
        let prior = must_ok(
            front.ast_mut().push_int_lit(42, false, Span::SYNTHETIC),
            "prior node",
        );
        must_ok(front.ast_mut().push_root(prior), "prior root");
        assert!(matches!(
            front.preprocess_and_parse(
                arm64_macos_target(),
                CDialect::Gnu23,
                Lang::C,
                must_ok(RelPath::new("broken.c"), "path"),
                b"int good = 1; int broken = ;",
            ),
            Err(FrontParseError::Parse(ParseError::Syntax { .. }))
        ));
        let ast = front.ast();
        assert_eq!(ast.roots(), &[prior]);
        assert_eq!(ast.len(), 1);
        assert!(ast.extra().is_empty());
        assert_eq!(ast.int_lit_value(prior), Some((42, false)));
        front.drop_with(alloc);

        const PREFIX: &[u8] = b"int deep(void) { return ";
        const SUFFIX: &[u8] = b"1; }";
        const SUFFIX_AT: usize = PREFIX.len() + MOST_DEPTH + 8;
        let mut source = [b'!'; SUFFIX_AT + SUFFIX.len()];
        source[..PREFIX.len()].copy_from_slice(PREFIX);
        source[SUFFIX_AT..].copy_from_slice(SUFFIX);
        let mut front = AroFrontEnd::new();
        assert!(matches!(
            front.preprocess_and_parse(
                arm64_macos_target(),
                CDialect::Gnu23,
                Lang::C,
                must_ok(RelPath::new("deep.c"), "path"),
                &source,
            ),
            Err(FrontParseError::Parse(ParseError::Ast(AstError::DepthExceeded { max_depth })))
                if max_depth == super::parser::MAX_PARSE_DEPTH
        ));
        assert!(front.ast().is_empty());
        assert!(front.ast().roots().is_empty());
        front.drop_with(alloc);
    }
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
        let a_signed = i64::from_ne_bytes(a_bits.to_ne_bytes());
        let b_signed = i64::from_ne_bytes(b_bits.to_ne_bytes());

        let expected: bool = match op {
            0 => if promoted_u { a_bits < b_bits } else { a_signed < b_signed },
            1 => if promoted_u { a_bits <= b_bits } else { a_signed <= b_signed },
            2 => if promoted_u { a_bits > b_bits } else { a_signed > b_signed },
            3 => if promoted_u { a_bits >= b_bits } else { a_signed >= b_signed },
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
        let erased = Erased::new(&counting);
        let got = with alloc = erased.handle() {
            let mut src = LinearGuard::new(
                CompactString::new(),
                move |s: CompactString| s.drop_with(alloc),
            );
            src.push_str("#if (");
            if a_neg {
                src.push('-');
            }
            push_u64_decimal(&mut src, a_mag);
            if a_uns {
                src.push_str("ULL");
            } else {
                src.push_str("LL");
            }
            src.push_str(") ");
            src.push_str(op_str);
            src.push_str(" (");
            if b_neg {
                src.push('-');
            }
            push_u64_decimal(&mut src, b_mag);
            if b_uns {
                src.push_str("ULL");
            } else {
                src.push_str("LL");
            }
            src.push_str(")\nOK\n#endif\n");

            let mut pp = LinearGuard::new(
                Preprocessor::new(),
                move |p: Preprocessor| p.drop_with(alloc),
            );
            pp.preprocess_buffer(
                arm64_macos_target(),
                CDialect::Gnu11,
                Lang::C,
                must_ok(RelPath::new("sim_if.h"), "path"),
                src.as_str().as_bytes(),
            )
            .map_err(|cause| {
                broke!(oracle: "preprocessor error on valid #if expression ", format_args!("{:?}", cause))
            })?;
            let truthy = pp.tokens().len() == 1 && pp.token_text(pp.tokens()[0]) == "OK";
            truthy
        };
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
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut src = LinearGuard::new(
                CompactString::new(),
                move |s: CompactString| s.drop_with(alloc),
            );
            // Reference pack stack model.
            let mut model_stack = LinearGuard::new(
                CompactVec::new(),
                move |v: CompactVec<(u8, Option<u32>)>| v.drop_with(alloc),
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
            src.push_str("#define W ");
            src.push_str(suffix_str);
            src.push_str("\n#define J(a,b) a##b\n#define G(a,b) J(a,b)\n#define REC REC\n");
            src.push_str("G(fn_, W) REC\n");

            for step in 0..steps {
                let action = tape.int_in::<u8>(0..=4, "action");
                let align_choice = tape.int_in::<u8>(0..=4, "align");
                let align_val: u32 = 1u32 << align_choice; // 1, 2, 4, 8, 16
                let label = tape.int_in::<u8>(0..=2, "label"); // 0 = unlabeled, 1 = L1, 2 = L2
                match action {
                    0 => {
                        // push, align
                        src.push_str("#pragma pack(push, ");
                        push_u64_decimal(&mut src, u64::from(align_val));
                        src.push_str(")\n");
                        model_stack.push((0, model_pack));
                        model_pack = Some(align_val);
                    }
                    1 => {
                        // push, label, align
                        src.push_str("#pragma pack(push, ");
                        let tag = if label <= 1 { 1 } else { 2 };
                        src.push_str(if tag == 1 { "L1" } else { "L2" });
                        src.push_str(", ");
                        push_u64_decimal(&mut src, u64::from(align_val));
                        src.push_str(")\n");
                        model_stack.push((tag, model_pack));
                        model_pack = Some(align_val);
                    }
                    2 => {
                        // pop (unlabeled)
                        src.push_str("#pragma pack(pop)\n");
                        if let Some((_, saved)) = model_stack.pop() {
                            model_pack = saved;
                        }
                    }
                    3 => {
                        // pop (labeled)
                        let tag = if label <= 1 { 1 } else { 2 };
                        src.push_str("#pragma pack(pop, ");
                        src.push_str(if tag == 1 { "L1" } else { "L2" });
                        src.push_str(")\n");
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
                            src.push_str("#pragma pack()\n");
                            model_pack = None;
                        } else {
                            src.push_str("#pragma pack(");
                            push_u64_decimal(&mut src, u64::from(align_val));
                            src.push_str(")\n");
                            model_pack = Some(align_val);
                        }
                    }
                }
                // Emit a marker token at each step so pack events stay distinct.
                src.push_str("t");
                push_u64_decimal(&mut src, must_ok(u64::try_from(step), "step fits u64"));
                src.push('\n');
            }

            let mut pp = LinearGuard::new(
                Preprocessor::new(),
                move |p: Preprocessor| p.drop_with(alloc),
            );
            pp.preprocess_buffer(
                arm64_macos_target(),
                CDialect::Gnu23,
                Lang::C,
                must_ok(RelPath::new("sim_pack.h"), "path"),
                src.as_str().as_bytes(),
            )
            .map_err(|cause| {
                broke!(oracle: "preprocess failed on valid pack/macro program ", format_args!("{:?}", cause))
            })?;

            if pp.current_pack() != model_pack {
                return Err(broke!(oracle: "pack stack mismatch"));
            }
            // Verify pasted token and blue-painted recursion token.
            let mut expected_fn = LinearGuard::new(
                CompactString::new(),
                move |s: CompactString| s.drop_with(alloc),
            );
            expected_fn.push_str("fn_");
            expected_fn.push_str(suffix_str);
            if pp.tokens().len() < 2
                || pp.token_text(pp.tokens()[0]) != expected_fn.as_str()
                || pp.token_text(pp.tokens()[1]) != "REC"
            {
                return Err(broke!(oracle: "macro paste or blue-paint mismatch"));
            }
        }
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
        with alloc = erased.handle() {
            let mut root_src = LinearGuard::new(
                CompactString::new(),
                move |s: CompactString| s.drop_with(alloc),
            );
            root_src.push_str("#include \"a.h\"\n");
            if inc_a_twice {
                root_src.push_str("#include \"a.h\"\n");
            }
            root_src.push_str(if angled_b { "#include <b.h>\n" } else { "#include \"b.h\"\n" });
            root_src.push_str("ROOT_END\n");

            let mut a_src = LinearGuard::new(
                CompactString::new(),
                move |s: CompactString| s.drop_with(alloc),
            );
            if use_once_a {
                a_src.push_str("#pragma once\n");
            }
            if inc_b_from_a {
                a_src.push_str(if angled_b { "#include <b.h>\n" } else { "#include \"b.h\"\n" });
            }
            a_src.push_str("IN_A\n");

            let mut b_src = LinearGuard::new(
                CompactString::new(),
                move |s: CompactString| s.drop_with(alloc),
            );
            if use_guard_b {
                b_src.push_str("#ifndef B_GUARD\n#define B_GUARD\nIN_B\n#endif\n");
            } else {
                b_src.push_str("IN_B\n");
            }

            fn run_once(
                root_bytes: &[u8],
                a_bytes: &[u8],
                b_bytes: &[u8],
                out_tokens: &mut CompactString,
                out_reads: &mut CompactString,
            ) -> Result<(), Broke> using alloc: Alloc<'_> {
                let req = make_request(&["root.h"], &["inc"], &[]);
                let mut pp = LinearGuard::new(
                    Preprocessor::new(),
                    move |p: Preprocessor| p.drop_with(alloc),
                );
                let mut st = pp
                    .step(
                        PpInput::Begin {
                            request: &req,
                            target: arm64_macos_target(),
                            dialect: CDialect::Gnu11,
                            lang: Lang::C,
                        },
                    )
                    .map_err(|cause| {
                        broke!(oracle: "begin failed ", format_args!("{:?}", cause))
                    })?;
                let mut fno = 0u32;
                while st == FrontState::Reading {
                    let pending = pp
                        .pending_read()
                        .ok_or_else(|| broke!(oracle: "missing pending read"))?;
                    let req_name = pending.name().as_str();
                    out_reads.push_str(req_name);
                    out_reads.push(';');

                    let mut cand = LinearGuard::new(
                        CompactString::new(),
                        move |s: CompactString| s.drop_with(alloc),
                    );
                    let mut resolved = None;
                    for k in 0..pending.len() {
                        let dir = must_some(pending.dir(k), "dir");
                        cand.clear();
                        if let Some(p) = dir.path {
                            cand.push_str(p.as_str());
                            cand.push('/');
                        }
                        cand.push_str(req_name);
                        let found_bytes: Option<&[u8]> = match (dir.root, cand.as_str()) {
                            (Root::Package, "root.h") => Some(root_bytes),
                            (Root::Package, "a.h") => Some(a_bytes),
                            (Root::Package, "inc/b.h") => Some(b_bytes),
                            (Root::Package | Root::Shelf, _) => None,
                        };
                        if let Some(bytes) = found_bytes {
                            resolved = Some((dir.root, bytes));
                            break;
                        }
                    }
                    st = match resolved {
                        Some((r, bytes)) => {
                            let place = Place {
                                root: r,
                                path: must_ok(RelPath::new(cand.as_str()), "rel"),
                            };
                            let step_res = pp.step(
                                PpInput::File { file: FileNo(fno), place, text: bytes },
                            );
                            fno += 1;
                            step_res.map_err(|cause| {
                                broke!(oracle: "step file failed ", format_args!("{:?}", cause))
                            })?
                        }
                        None => pp
                            .step(PpInput::Missing)
                            .map_err(|cause| {
                                broke!(oracle: "unexpected missing ", format_args!("{:?}", cause))
                            })?,
                    };
                }
                if st != FrontState::Done {
                    return Err(broke!(oracle: "did not reach Done"));
                }
                let rendered = render_tokens(&pp);
                out_tokens.push_str(rendered.as_str());
                rendered.free();
                Ok(())
            }

            let mut toks1 = LinearGuard::new(
                CompactString::new(),
                move |s: CompactString| s.drop_with(alloc),
            );
            let mut reads1 = LinearGuard::new(
                CompactString::new(),
                move |s: CompactString| s.drop_with(alloc),
            );
            let mut toks2 = LinearGuard::new(
                CompactString::new(),
                move |s: CompactString| s.drop_with(alloc),
            );
            let mut reads2 = LinearGuard::new(
                CompactString::new(),
                move |s: CompactString| s.drop_with(alloc),
            );

            run_once(
                root_src.as_str().as_bytes(),
                a_src.as_str().as_bytes(),
                b_src.as_str().as_bytes(),
                &mut toks1,
                &mut reads1,
            )?;
            run_once(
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
        }
        counting.assert_empty();
        Ok(())
    });
}

#[test]
fn prescan_once_and_paste_only_immediate_operands() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut pp = Preprocessor::new();
        let src = br#"
#define DUP(x) x x
#define STR(...) #__VA_ARGS__
#define JOIN(x,y,z) before x ## y ## z after
#define OPT(...) before __VA_OPT__(left) ## end start ## __VA_OPT__(right) after
#define EMPTY
#define LOG(x, ...) x , ## __VA_ARGS__
STR(__COUNTER__) DUP(__COUNTER__) __COUNTER__
STR(a ,
b)
JOIN(,,tail) JOIN(,a,b) JOIN(a,,b)
OPT() OPT(EMPTY) OPT(1)
LOG(one) LOG(two,)
"#;
        must_ok(pp.preprocess_buffer(
            arm64_macos_target(),
            CDialect::Gnu23,
            Lang::C,
            must_ok(RelPath::new("args.h"), "path"),
            src,
        ), "preprocess");
        let text = render_tokens(&pp);
        assert_eq!(
            text.as_str(),
            r#""__COUNTER__" 0 0 1 "a , b" before tail after before ab after before ab after before end start after before end start after before leftend startright after one two ,"#
        );
        text.drop_with(alloc);
        pp.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn paste_rejects_multiple_tokens_and_comments() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        for src in ["#define F(x) x ## +\nF(name)", "#define F / ## *\nF"] {
            let mut pp = Preprocessor::new();
            let result = pp.preprocess_buffer(
                arm64_macos_target(),
                CDialect::Gnu11,
                Lang::C,
                must_ok(RelPath::new("bad-paste.h"), "path"),
                src.as_bytes(),
            );
            assert!(matches!(result, Err(PpError::MalformedDirective { .. })));
            assert_eq!(pp.state(), FrontState::Failed);
            assert!(matches!(pp.step(PpInput::Tick), Err(PpError::OutOfState { state: FrontState::Failed })));
            pp.drop_with(alloc);
        }
    }
    counting.assert_empty();
}

#[test]
fn pending_effect_replaces_search_and_validates_each_file_reply() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut pp = Preprocessor::new();
        let empty = make_request(&[], &[], &[]);
        assert_eq!(pp.step(PpInput::Begin {
            request: &empty, target: arm64_macos_target(), dialect: CDialect::Gnu11, lang: Lang::C,
        }), Err(PpError::NoRootHeader));
        pp.drop_with(alloc);

        let req = make_request(&["pkg/root.h"], &["inc"], &[]);
        let mut buf = SearchList::new(alloc);
        for (file, path, fault) in [
            (FileNo(0), "inc/foo.h", PpError::UnexpectedFileNumber { expected: FileNo(1), got: FileNo(0) }),
            (FileNo(1), "pkg/foo.h", PpError::UnexpectedFilePlace { file: FileNo(1) }),
        ] {
            let mut pp = Preprocessor::new();
            must_ok(pp.step(PpInput::Begin {
                request: &req, target: arm64_macos_target(), dialect: CDialect::Gnu11, lang: Lang::C,
            }), "begin");
            let FrontEffect::Read { search, .. } = must_ok(
                must_some(pp.next_front_effect(&mut buf), "root request"),
                "root search",
            );
            assert_eq!(search.len(), 1);
            must_ok(pp.step(PpInput::File {
                file: FileNo(0),
                place: Place { root: Root::Package, path: req.headers[0] },
                text: b"#define foo other\n#if __has_include(<foo.h>)\n#endif\n",
            }), "probe");
            let pending = must_some(pp.pending_read(), "reading");
            assert!(pending.is_has_include());
            let FrontEffect::Read { name, search } = must_ok(
                pending.to_front_effect(&mut buf),
                "probe search",
            );
            assert_eq!(name.as_str(), "foo.h");
            assert_eq!(search.len(), 2);
            assert_eq!(must_some(search.get(0), "inc").path, Some(req.include[0]));
            assert_eq!(must_some(search.get(1), "shelf").root, Root::Shelf);
            let place = Place { root: Root::Package, path: must_ok(RelPath::new(path), "path") };
            assert_eq!(pp.step(PpInput::File { file, place, text: b"" }), Err(fault));
            assert_eq!(pp.state(), FrontState::Failed);
            assert!(pp.pending_read().is_none());
            pp.drop_with(alloc);
        }
    }
    counting.assert_empty();
}

#[test]
fn standalone_buffer_finishes_probes_and_refuses_missing_or_absolute_headers() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let path = must_ok(RelPath::new("root.h"), "path");
        let mut pp = Preprocessor::new();
        must_ok(pp.preprocess_buffer(arm64_macos_target(), CDialect::Gnu11, Lang::C, path,
            b"#if __has_include(<missing.h>)\n#error unexpected\n#endif\nAFTER\n"), "probe");
        assert_eq!(pp.state(), FrontState::Done);
        assert_eq!(pp.token_text(pp.tokens()[0]), "AFTER");
        pp.drop_with(alloc);

        let mut pp = Preprocessor::new();
        let result = pp.preprocess_buffer(arm64_macos_target(), CDialect::Gnu11, Lang::C, path,
            b"#include <missing.h>\n");
        assert!(matches!(result, Err(PpError::IncludeNotFound { .. })));
        assert_eq!(pp.state(), FrontState::Failed);
        pp.drop_with(alloc);

        let mut pp = Preprocessor::new();
        let result = pp.preprocess_buffer(arm64_macos_target(), CDialect::Gnu11, Lang::C, path,
            b"#include \"./C:/../local.h\"\n");
        assert_eq!(result, Err(PpError::Path(crate::PlaceError::Absolute)));
        pp.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn literal_candidates_and_preprocessing_follow_target_and_dialect() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let path = must_ok(RelPath::new("literals.h"), "path");
        let mut windows = x86_64_linux_target();
        windows.triple = "x86_64-pc-windows-msvc";
        windows.abi.long = windows.abi.int;
        windows.abi.long_double = windows.abi.double;
        let mut arm = arm64_macos_target();
        arm.triple = "aarch64-unknown-linux-gnu";
        for (target, condition, flags) in [
            (windows, &br"L'\xffff' == 65535"[..], 1u16),
            (arm, &br"L'\xffffffff' > 0 && !(-1 < L'A')"[..], 2),
            (arm64_macos_target(), &br"L'\xffffffff' == -1"[..], 2),
        ] {
            let mut source = CompactVec::new();
            must_ok(source.try_extend_from_slice(b"#if "), "prefix");
            must_ok(source.try_extend_from_slice(condition), "condition");
            must_ok(source.try_extend_from_slice(
                b" && !(-1 < U'A') && (-1 < 0xffffffffL) && 0b1'0 == 2 && 1wb\nint x = 0xffffffffL;\n#endif\n",
            ), "suffix");
            let mut front = AroFrontEnd::new();
            must_ok(
                front.preprocess_and_parse(target, CDialect::C23, Lang::C, path, source.as_slice()),
                "target literal",
            );
            let ast = front.ast();
            assert_eq!(ast.roots().len(), 1);
            let init = must_some(ast.var_decl(ast.roots()[0]), "x").init;
            assert_eq!(must_some(ast.get(init), "initializer").flags, flags);
            front.drop_with(alloc);
            source.drop_with(alloc);
        }
        for src in [
            &b"#if 0b1\n#endif\n"[..],
            &b"#if 1wb\n#endif\n"[..],
            &b"#if L'\\x10000'\n#endif\n"[..],
        ] {
            let mut pp = Preprocessor::new();
            let err = must_err(
                pp.preprocess_buffer(windows, CDialect::C17, Lang::C, path, src),
                "invalid constant",
            );
            assert!(matches!(err, PpError::InvalidExpr { .. }));
            pp.drop_with(alloc);
        }
        for src in [
            &b"/*"[..],
            &b"#define UNUSED /* missing"[..],
            &b"#if 0\n\"missing\n#endif\n"[..],
            &b"#define UNUSED 'missing\n"[..],
        ] {
            let mut pp = Preprocessor::new();
            let err = must_err(
                pp.preprocess_buffer(windows, CDialect::C17, Lang::C, path, src),
                "missing delimiter",
            );
            assert!(matches!(err, PpError::UnterminatedToken { .. }));
            pp.drop_with(alloc);
        }
    }
    counting.assert_empty();
    let mut lex = Lexer::new(b"u8'a' 1'2'", CDialect::C17, Lang::C);
    assert_eq!(lex.next_token().kind, TokenKind::Ident);
    assert_eq!(lex.next_token().kind, TokenKind::CharLit);
    assert_eq!(lex.next_token().len, 1);
    assert_eq!(lex.next_token().kind, TokenKind::CharLit);
}

#[test]
fn target_models_control_predefines_and_feature_probes() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let path = must_ok(RelPath::new("abi.h"), "path");
        let mut windows = x86_64_linux_target();
        windows.triple = "x86_64-pc-windows-msvc";
        windows.abi.long = windows.abi.int;
        windows.abi.long_double = windows.abi.double;
        windows.abi.int128 = None;
        let source = br#"
#if !defined(__has_include) || !defined(__has_builtin) || !defined(__STRICT_ANSI__)
#error feature query
#endif
#if defined(__LP64__) + defined(__ILP32__) + defined(__LLP64__) != 1
#error ambiguous model
#endif
#ifdef __LLP64__
_WIN32 _WIN64
#elif defined(__ILP32__)
_ILP32
#else
_LP64
#endif
#ifdef __SIZEOF_INT128__
__SIZEOF_INT128__
#endif
__SIZE_TYPE__ / __PTRDIFF_TYPE__ / __WCHAR_TYPE__ / __INT64_TYPE__ /
__INTMAX_TYPE__ / __UINTMAX_TYPE__
__SIZEOF_SIZE_T__ __SIZEOF_PTRDIFF_T__ __SIZEOF_WCHAR_T__ __SIZEOF_LONG_DOUBLE__
__POINTER_WIDTH__ __LONG_WIDTH__ __WCHAR_WIDTH__ __BYTE_ORDER__
"#;
        for (target, expected) in [
            (windows, "1 1 unsigned long long / long long / unsigned short / long long / long long / unsigned long long 8 8 2 8 64 32 16 1234"),
            (big_endian_32_target(), "1 unsigned int / int / int / long long / long long / unsigned long long 4 4 4 8 32 32 32 4321"),
            (arm64_macos_target(), "1 16 unsigned long / long / int / long long / long / unsigned long 8 8 4 8 64 64 32 1234"),
            (x86_64_linux_target(), "1 16 unsigned long / long / int / long / long / unsigned long 8 8 4 16 64 64 32 1234"),
        ] {
            let mut pp = Preprocessor::new();
            must_ok(pp.preprocess_buffer(target, CDialect::C17, Lang::C, path, source), "target");
            let text = render_tokens(&pp);
            assert_eq!(text.as_str(), expected);
            text.drop_with(alloc);
            pp.drop_with(alloc);
        }
        let mut bad = windows;
        bad.abi.int = bad.abi.short;
        let mut pp = Preprocessor::new();
        assert_eq!(pp.preprocess_buffer(bad, CDialect::C11, Lang::C, path, source), Err(PpError::UnsupportedAbi));
        assert_eq!(pp.state(), FrontState::Failed);
        pp.drop_with(alloc);
    }
    counting.assert_empty();
}

#[test]
fn request_macros_reject_reserved_or_truncated_input() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        for (name, text) in [("defined", "1"), ("bad-name", "1"), ("X", "1\n2"), ("X", "/*")] {
            let def = Define { name, value: Some(DefineValue { negative: false, text }) };
            let req = make_request(&["root.h"], &[], &[def]);
            let mut pp = Preprocessor::new();
            let result = pp.step(PpInput::Begin {
                request: &req, target: arm64_macos_target(), dialect: CDialect::C11, lang: Lang::C,
            });
            assert!(matches!(result, Err(PpError::MalformedDirective { .. } | PpError::UnterminatedToken { .. })));
            assert_eq!(pp.state(), FrontState::Failed);
            pp.drop_with(alloc);
        }
        let mut table = MacroTable::new();
        assert!(table.define(Sym::NONE, Span::SYNTHETIC, false, &[], None, &[]).is_err());
        table.drop_with(alloc);
    }
    counting.assert_empty();
}
