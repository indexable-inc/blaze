//! A file's parse as stored bytes read in place: base-db keeps the parses of library files in
//! the daemon's image and maps them back at a restart instead of lexing and parsing the files
//! again (docs/plan/design/bottom.md section 10).
//!
//! A parse's record, little-endian, from a multiple of 8, every offset from its start: a head
//! of [`HEAD`] `u32`s (magic, the record's length, [`TREE_VERSION`], the edition plus one
//! in byte 0 for outlines or byte 3 for full parses with extensions in byte 1 and verification
//! in bit 16, how many errors, where their rows are, where their messages
//! are and how long, where the tree's record is and how long, two 0s), the lexer's and
//! parser's errors as rows `[start, end, message offset, message length]`, their messages,
//! and the tree's record (`syntax_tree`'s `FlatTree::write_image`).

use core::ops::Range;
use std::sync::Arc;

use blaze_bytes::{Bytes, le::get_u32 as u32_at};
pub use syntax_tree::ImageError;

use crate::{
    Edition, Extensions, FlatTree, Parse, RustLanguage, SourceFile, SyntaxError, SyntaxKind, Text,
    TextRange, TextSize, Tree, VerificationEnabled, parsing,
};

/// What a stored tree depends on besides its text, its edition, its syntax extensions and the
/// tree record's layout
/// (`syntax_tree::IMAGE_LAYOUT`): the lexer, the parser, the grammar's kinds and how a tree
/// is built of their output. Bump it with any change to the tree or the errors some text
/// parses to; `the_tree_version_names_the_trees_parsed` fails when a file of the parser's test
/// data parses to another tree under the same version.
///
/// 3: a token is parsed under the extensions of the crate that wrote it (a macro's expansion
/// reads `&uniq` and `A | B`), `&uniq pat` is a pattern, and a parse made under extensions is
/// stored and read back under them.
/// 4: under `#![blaze::error_unions]`, a generic argument that starts with a name goes on to
/// an error union (`Result<(), A | B>`), which was a syntax error.
/// 5: verification qualifiers and ghost bindings, with optional verification blocks.
/// 6: lowercase `type` in type position forms a path type.
/// 7: CRLF blank lines detach comments and unfinished literals use checked delimiters.
/// 8: effect rows form `EFFECT_ROW` nodes and named arguments form `RECORD_EXPR_FIELD`
/// nodes inside `ARG_LIST`.
/// 9: `ghost fn` produces a function node with a `GHOST_KW` qualifier.
/// 10: generic path arguments accept region suffixes before unions, Rust shorthand
/// records named `defer` or `errdefer` stay records, and validation accepts Blaze
/// `is` expressions and package visibility.
pub const TREE_VERSION: u32 = 10;

const MAGIC: u32 = u32::from_le_bytes(*b"bzp1");
const HEAD: usize = 12;
/// An error row's `u32`s.
const ERROR: usize = 4;

/// Appends `parse` (its tree, the bodies parsed so far, and its lexer's and parser's errors)
/// to `out` as a record [`read`] maps back: from the next multiple of 8 of `out`'s length,
/// which is where in `out` it is. The record keeps the syntax extensions the parse was made
/// under beside the file's edition, and [`read`] takes a record only under the extensions
/// it was made under, so one made under an extension never reads back as one made under
/// another set or none. An error leaves the previous contents of `out` intact.
pub fn write(parse: &Parse<SourceFile>, out: &mut Vec<u8>) -> Result<Range<usize>, ImageError> {
    let original = out.len();
    let result = append(parse, out);
    if result.is_err() {
        out.truncate(original);
    }
    result
}

fn append(parse: &Parse<SourceFile>, out: &mut Vec<u8>) -> Result<Range<usize>, ImageError> {
    let start = aligned_end(out.len())
        .ok_or(ImageError { at: out.len(), what: "parse padding exceeds address space" })?;
    let wrong = |what| ImageError { at: start, what };
    let size = |n: usize| match u32::try_from(n) {
        Ok(word) => Ok(word),
        Err(_) => Err(wrong("parse record exceeds u32")),
    };
    let header_end = start.checked_add(HEAD * 4).ok_or(wrong("parse header overflow"))?;
    if out.try_reserve(header_end - out.len()).is_err() {
        return Err(wrong("cannot reserve parse header"));
    }
    out.resize(header_end, 0);
    let mut head = [0u32; HEAD];
    let errors = parse.errors.as_deref().unwrap_or(&[]);
    head[5] = size(out.len() - start)?;
    let rows = errors.len().checked_mul(ERROR * 4).ok_or(wrong("parse error rows overflow"))?;
    head[6] = head[5].checked_add(size(rows)?).ok_or(wrong("parse error rows exceed u32"))?;
    out.try_reserve(rows).map_err(|_| wrong("cannot reserve parse error rows"))?;
    let mut message = 0u32;
    for error in errors {
        let range = error.range();
        let len = size(error.message().len())?;
        for word in [range.start().into(), range.end().into(), message, len] {
            out.extend_from_slice(&u32::to_le_bytes(word));
        }
        message = message.checked_add(len).ok_or(wrong("parse error messages exceed u32"))?;
    }
    head[7] = message;
    head[6].checked_add(message).ok_or(wrong("parse diagnostics exceed u32"))?;
    let bytes = usize::try_from(message).map_err(|_| wrong("parse messages exceed address space"))?;
    out.try_reserve(bytes).map_err(|_| wrong("cannot reserve parse error messages"))?;
    for error in errors {
        out.extend_from_slice(error.message().as_bytes());
    }
    let tree = parse.tree.as_ref().ok_or(wrong("missing parse tree"))?.flat().write_image(out)?;
    head[0] = MAGIC;
    head[1] = size(out.len() - start)?;
    head[2] = TREE_VERSION;
    head[3] = kind_word(parse.edition, parse.outline, parse.extensions, parse.verification);
    head[4] = size(errors.len())?;
    head[8] = size(tree.start - start)?;
    head[9] = size(tree.len())?;
    let header = out.get_mut(start..header_end).ok_or(wrong("missing parse header"))?;
    for (slot, word) in header.chunks_exact_mut(4).zip(head) {
        slot.copy_from_slice(&word.to_le_bytes());
    }
    Ok(start..out.len())
}

/// Keep the outline encoding. Old full parses recorded no edition and cannot be reused.
fn kind_word(
    edition: Edition,
    outline: bool,
    extensions: Extensions,
    verification: VerificationEnabled,
) -> u32 {
    let data = parsing::lazy_data(edition, extensions, verification);
    let code = (data & 0xff) + 1;
    (data & !0xff) | if outline { code } else { code << 24 }
}

/// The parse of `text` in `edition` under `extensions` (an outline when `outline`) stored at
/// byte `at` of `bytes` by [`write`], its tree read in place from `bytes`. An error says what
/// about the bytes is not that parse: another parser's tree ([`TREE_VERSION`]), another
/// edition's or kind of parse, one made under other syntax extensions
/// (`edition::Extensions`), or a tree of another text's length.
pub fn read(
    bytes: &Bytes,
    at: usize,
    text: &Text,
    edition: Edition,
    outline: bool,
    extensions: Extensions,
) -> Result<Parse<SourceFile>, ImageError> {
    read_with_verification(
        bytes, at, text, edition, outline, extensions, VerificationEnabled::Disabled,
    )
}

/// Like [`read`], requiring the stored tree to use the requested verification mode.
pub fn read_with_verification(
    bytes: &Bytes,
    at: usize,
    text: &Text,
    edition: Edition,
    outline: bool,
    extensions: Extensions,
    verification: VerificationEnabled,
) -> Result<Parse<SourceFile>, ImageError> {
    let wrong = |what| ImageError { at, what };
    if at % 8 != 0 {
        return Err(wrong("a misaligned parse record"));
    }
    let tail = bytes.get(at..).ok_or(wrong("a parse record past its bytes' end"))?;
    let mut head = [0u32; HEAD];
    for (n, word) in head.iter_mut().enumerate() {
        *word = u32_at(tail, 4 * n).ok_or(wrong("a truncated parse header"))?;
    }
    if head[0] != MAGIC {
        return Err(wrong("not a parse record of this layout"));
    }
    if head[2] != TREE_VERSION {
        return Err(wrong("a tree of another parser version"));
    }
    if head[3] != kind_word(edition, outline, extensions, verification) {
        return Err(wrong("a tree of another edition, syntax extensions or kind of parse"));
    }
    let size = |n: u32| usize::try_from(n).map_err(|_| wrong("a parse offset too large"));
    let len = size(head[1])?;
    let record = tail.get(..len).ok_or(wrong("a truncated parse record"))?;
    let (count, rows, messages) = (size(head[4])?, size(head[5])?, size(head[6])?);
    let (tree_at, tree_len) = (size(head[8])?, size(head[9])?);
    let rows_end = count.checked_mul(ERROR * 4).and_then(|n| rows.checked_add(n));
    let messages_end = messages.checked_add(size(head[7])?).ok_or(wrong("message range overflow"))?;
    // These sections are consecutive. Independently bounding them permits aliases into
    // the header or tree, and an inner tree could extend into the next parse.
    if head[10] != 0 || head[11] != 0 || rows != HEAD * 4 || rows_end != Some(messages)
        || aligned_end(messages_end) != Some(tree_at)
        || tree_at.checked_add(tree_len) != Some(len) || len % 8 != 0
    {
        return Err(wrong("invalid parse record layout"));
    }
    let padding = record.get(messages_end..tree_at).ok_or(wrong("invalid parse padding range"))?;
    if padding.iter().any(|&byte| byte != 0) {
        return Err(wrong("nonzero parse record padding"));
    }
    // Only the enclosing record length and expander settings are parse-specific.
    // FlatTree checks all columns and nested records before exposing any element.
    const _: () = assert!(syntax_tree::IMAGE_LAYOUT == 1);
    let stored = record.get(tree_at..).ok_or(wrong("invalid embedded tree offset"))?;
    if u32_at(stored, 4) != Some(head[9]) {
        return Err(wrong("invalid embedded tree length"));
    }
    if u32_at(stored, 12) == Some(1)
        && (!outline || u32_at(stored, 16) != Some(parsing::lazy_data(edition, extensions, verification)))
    {
        return Err(wrong("lazy bodies with incompatible parse settings"));
    }
    let text_len = TextSize::try_from(text.len()).map_err(|_| wrong("source too long"))?;
    let whole = TextRange::up_to(text_len);
    let rows = record.get(rows..messages).ok_or(wrong("invalid parse error rows"))?;
    let messages = record.get(messages..messages_end).ok_or(wrong("invalid parse messages"))?;
    core::alloc::Layout::array::<SyntaxError>(count)
        .map_err(|_| wrong("too many parse errors"))?;
    // alloc: the parse's errors, as parsing makes them
    let mut errors = Vec::with_capacity(count);
    let mut next = 0usize;
    for row in rows.chunks_exact(ERROR * 4) {
        let word = |k: usize| u32_at(row, 4 * k).ok_or(wrong("a truncated parse error"));
        let (start, end) = (word(0)?, word(1)?);
        if text.as_str().get(size(start)?..size(end)?).is_none() {
            return Err(wrong("a parse error outside source character boundaries"));
        }
        let offset = size(word(2)?)?;
        if offset != next {
            return Err(wrong("nonconsecutive parse error messages"));
        }
        next = offset.checked_add(size(word(3)?)?).ok_or(wrong("message length overflow"))?;
        let message = messages.get(offset..next).ok_or(wrong("a truncated parse error message"))?;
        let message = core::str::from_utf8(message)
            .map_err(|_| wrong("invalid UTF-8 in a parse error"))?;
        errors.push(SyntaxError::new(message, TextRange::new(start.into(), end.into())));
    }
    if next != messages.len() {
        return Err(wrong("extra parse error message bytes"));
    }
    let tree = FlatTree::from_image(
        bytes,
        at.checked_add(tree_at).ok_or(wrong("embedded tree offset overflow"))?,
        text.clone(), // clone: a count of the file's text, which the tree shares
        parsing::expand_lazy,
    )?;
    let file = <RustLanguage as syntax_tree::Language>::kind_to_raw(SyntaxKind::SOURCE_FILE);
    if tree.is_token(0) || tree.is_lazy(0) || tree.end(0) != tree.len()
        || tree.kind(0) != file || tree.range(0) != whole
    {
        return Err(wrong("a tree that is not a file of this text's length"));
    }
    // Validation calls infallible AST accessors. Check the direct edges
    // those accessors require, without forcing unparsed bodies.
    let check_nodes = |flat: &FlatTree| {
        use crate::{AstNode, ast::AnyAttr};
        use SyntaxKind::{FALSE_KW, F_STRING, REGEX_STRING, TRUE_KW};

        // Check all raw kinds before converting even a forward child reference.
        for at in 0..flat.len() {
            let raw = flat.kind(at).0;
            if raw <= u16::from(SyntaxKind::EOF) || raw >= u16::from(SyntaxKind::__LAST)
                || raw == u16::from(SyntaxKind::LAZY_BODY) || raw == u16::from(SyntaxKind::UNIQ_KW)
            {
                return Err(wrong("invalid stored Rust syntax kind"));
            }
            // ERROR can be a lexer token or a recovery node. Later additions
            // to the grammar interleave tokens and nodes after WHITESPACE.
            let kind = SyntaxKind::from(raw);
            let token = raw <= u16::from(SyntaxKind::WHITESPACE)
                || kind.fixed_text().is_some() || matches!(kind, F_STRING | REGEX_STRING);
            if kind != SyntaxKind::ERROR && flat.is_token(at) != token {
                return Err(wrong("stored Rust kind disagrees with its element tag"));
            }
            if at != 0 && kind == SyntaxKind::SOURCE_FILE {
                return Err(wrong("nested stored source file"));
            }
        }
        // The flat reader already checked every parent index. Check the grammar
        // edges locally so even a deep chain of nested records takes linear work.
        let kind_of = |at| SyntaxKind::from(flat.kind(at).0);
        for node in 0..flat.len() {
            let kind = kind_of(node);
            let parent_is = |expected| flat.parent(node).map(kind_of) == Some(expected);
            let in_list = |list, owner| {
                flat.parent(node).map_or(false, |p| {
                    kind_of(p) == list && flat.parent(p).map(kind_of) == Some(owner)
                })
            };
            if kind == SyntaxKind::PATH_SEGMENT && !parent_is(SyntaxKind::PATH) {
                return Err(wrong("stored path segment outside a path"));
            } else if kind == SyntaxKind::USE_TREE_LIST && !parent_is(SyntaxKind::USE_TREE) {
                return Err(wrong("stored use tree list outside a use tree"));
            } else if kind == SyntaxKind::VARIANT
                && !in_list(SyntaxKind::VARIANT_LIST, SyntaxKind::ENUM)
            {
                return Err(wrong("stored variant outside an enum"));
            } else if kind == SyntaxKind::MATCH_ARM
                && !in_list(SyntaxKind::MATCH_ARM_LIST, SyntaxKind::MATCH_EXPR)
            {
                return Err(wrong("stored match arm outside a match expression"));
            } else if kind == SyntaxKind::RECORD_EXPR_FIELD
                && !in_list(SyntaxKind::RECORD_EXPR_FIELD_LIST, SyntaxKind::RECORD_EXPR)
            {
                return Err(wrong("stored record field outside a record expression"));
            } else if kind == SyntaxKind::RECORD_PAT_FIELD
                && !in_list(SyntaxKind::RECORD_PAT_FIELD_LIST, SyntaxKind::RECORD_PAT)
            {
                return Err(wrong("stored pattern field outside a record pattern"));
            } else if kind == SyntaxKind::DOC_COMMENT {
                let valid = flat.children_with_tokens(node).next().map_or(false, |child| {
                    flat.is_token(child)
                        && matches!(
                            kind_of(child),
                            SyntaxKind::INNER_DOC_COMMENT | SyntaxKind::OUTER_DOC_COMMENT
                        )
                });
                if !valid {
                    return Err(wrong("stored doc comment lacks a doc token"));
                }
            } else if kind == SyntaxKind::LITERAL {
                let leading = flat.children_with_tokens(node).find(|&child| {
                    let kind = kind_of(child);
                    !AnyAttr::can_cast(kind) && !kind.is_trivia()
                });
                let valid = leading.map_or(false, |child| {
                    let kind = kind_of(child);
                    flat.is_token(child)
                        && (kind.is_literal()
                            || matches!(kind, TRUE_KW | FALSE_KW | F_STRING | REGEX_STRING))
                });
                if !valid {
                    return Err(wrong("stored literal lacks a leading literal token"));
                }
            }
        }
        Ok(())
    };
    check_nodes(&tree)?;
    let mut previous_end = TextSize::new(0);
    for node in tree.lazies() {
        if !tree.is_lazy(node) || tree.kind(node).0 != u16::from(SyntaxKind::BLOCK_EXPR)
            || tree.parent(node).map_or(true, |p| tree.kind(p).0 != u16::from(SyntaxKind::FN))
        {
            return Err(wrong("lazy node is not a function body"));
        }
        let range = tree.range(node);
        if range.start() < previous_end {
            return Err(wrong("overlapping lazy blocks"));
        }
        previous_end = range.end();
        // Reparsing a neighbor reads either delimiter as a single byte,
        // even when this body's parsed part is already in the image.
        let body = text.as_str().get(Range::<usize>::from(range))
            .ok_or(wrong("lazy block outside source character boundaries"))?;
        if !body.starts_with('{') || !body.ends_with('}') {
            return Err(wrong("missing lazy block delimiters"));
        }
        if tree.is_parsed(node) {
            check_nodes(tree.part(node))?;
        } else {
            // Expansion requires exactly one complete block. An arbitrary
            // source slice can otherwise make the reparser stop short.
            let lexed = parser::LexedStr::new(edition, body);
            if !parsing::braced(&lexed, edition) {
                return Err(wrong("invalid unparsed block"));
            }
        }
    }
    // alloc: the parse's shared tree, once per file read
    let tree = Tree::new(Arc::new(tree));
    Ok(Parse::with_outline(tree, errors, edition, outline, extensions, verification))
}

fn aligned_end(len: usize) -> Option<usize> {
    len.checked_add(7).map(|end| end & !7)
}

#[cfg(test)]
mod tests {
    use std::{collections::BTreeMap, fs, sync::Arc};

    use blaze_bytes::Bytes;
    use test_utils::repo_root;

    use super::{ImageError, TREE_VERSION, read, write};
    use crate::{
        AstNode, Edition, Extensions, Parse, SourceFile, SyntaxNode, Text,
        tests::{par_map, rust_files_under},
    };

    /// The parser's test data, as paths under it and texts.
    fn corpus() -> std::io::Result<Vec<(String, String)>> {
        let root = repo_root()?.join("packages/parser/test_data");
        let mut paths = Vec::new();
        rust_files_under(&root, &mut paths)?;
        paths.sort();
        assert!(paths.len() > 400, "the parser's test data: {}", paths.len());
        paths
            .into_iter()
            .map(|path| {
                let Ok(relative) = path.strip_prefix(&root) else {
                    panic!("{} lies outside {}", path.display(), root.display());
                };
                let name = relative.to_string_lossy().replace('\\', "/");
                Ok((name, fs::read_to_string(&path)?))
            })
            .collect()
    }

    /// Every element of the tree a cursor walks, parsing every lazy body, as kind and range.
    fn elements(root: &SyntaxNode) -> Vec<(crate::SyntaxKind, crate::TextRange)> {
        root.descendants_with_tokens().map(|it| (it.kind(), it.text_range())).collect()
    }

    fn stored(parse: &Parse<SourceFile>) -> (Bytes, usize) {
        let mut out = vec![0; 8];
        let at = match write(parse, &mut out) {
            Ok(range) => range.start,
            Err(error) => panic!("failed to store parse: {error}"),
        };
        (Bytes::from(Arc::<[u8]>::from(out)), at)
    }

    #[test]
    fn failed_write_preserves_the_unaligned_prefix() {
        let mut parse = SourceFile::parse("fn", Edition::CURRENT);
        parse.tree = None;
        let mut out = vec![1, 2, 3];
        let Err(error) = write(&parse, &mut out) else {
            panic!("stored a missing tree");
        };
        assert_eq!((error.at, error.what), (8, "missing parse tree"));
        assert_eq!(out.as_slice(), &[1, 2, 3]);
    }

    /// Every file of the parser's test data, parsed in full and as an outline with some bodies
    /// walked, reads back from its record as the same parse: the same tree (the bodies walked
    /// before it was stored parsed, the rest not), the same errors with every body's, and the
    /// same elements walked; and a record is refused for another edition or kind of parse.
    #[test]
    fn a_stored_parse_reads_back_as_a_fresh_parse() -> std::io::Result<()> {
        let edition = Edition::CURRENT;
        par_map(&corpus()?, |(name, text)| {
            let text = Text::from(text.as_str());
            for outline in [false, true] {
                let parse = match outline {
                    true => SourceFile::parse_outline(text.clone(), edition),
                    false => SourceFile::parse_shared(text.clone(), edition),
                };
                let tree = parse.syntax_tree().flat().clone();
                let walked: Vec<u32> = tree.lazies().step_by(2).collect();
                for &at in &walked {
                    let _ = tree.part(at);
                }
                let (bytes, at) = stored(&parse);
                let read = read(&bytes, at, &text, edition, outline, Extensions::NONE)
                    .unwrap_or_else(|it| panic!("{name}: {it}"));
                let mapped = read.syntax_tree().flat().clone();
                assert!(mapped.is_read_in_place(), "{name}");
                assert!(mapped.source().ptr_eq(&text), "{name}: over the file's text");
                assert_eq!(read, parse, "{name}");
                for at in tree.lazies() {
                    assert_eq!(mapped.is_parsed(at), walked.contains(&at), "{name}: {at}");
                }
                assert_eq!(read.errors_with_bodies(), parse.errors_with_bodies(), "{name}");
                let fresh = SourceFile::parse_shared(text.clone(), edition);
                assert_eq!(elements(read.tree().syntax()), elements(&fresh.syntax_node()));
                let other = read_other(&bytes, at, &text, edition, outline);
                assert_eq!(other, Some(OTHER), "{name}");
                let gated = super::read(&bytes, at, &text, edition, outline, Extensions::UNIQ);
                assert_eq!(gated.err().map(|it| it.what), Some(OTHER), "{name}: under uniq");
            }
        });
        Ok(())
    }

    #[test]
    fn stored_kinds_must_match_their_element_tags() {
        use crate::{SyntaxKind, SyntaxTreeBuilder, Tree};

        let text = Text::from("x");
        for (node, token) in [
            (SyntaxKind::IDENT, SyntaxKind::IDENT),
            (SyntaxKind::FN, SyntaxKind::BLOCK_EXPR),
            (SyntaxKind::FN, SyntaxKind::UNIQ_KW),
            (SyntaxKind::SOURCE_FILE, SyntaxKind::IDENT),
            (SyntaxKind::ERROR, SyntaxKind::ERROR),
        ] {
            let mut builder = SyntaxTreeBuilder::default();
            builder.start_node(SyntaxKind::SOURCE_FILE);
            builder.start_node(node);
            builder.token(token, "x");
            builder.finish_node();
            builder.finish_node();
            let (flat, errors) = builder.finish_raw(
                Edition::CURRENT, Extensions::NONE, crate::VerificationEnabled::Disabled,
            );
            let parse = Parse::new(Tree::new(Arc::new(flat)), errors);
            let (bytes, at) = stored(&parse);
            let result = read(&bytes, at, &text, Edition::CURRENT, false, Extensions::NONE);
            assert_eq!(result.is_ok(), node == SyntaxKind::ERROR, "{node:?} / {token:?}");
        }
    }

    #[test]
    fn only_function_bodies_can_be_lazy_in_stored_files() {
        use crate::{SyntaxKind, SyntaxTreeBuilder, TextRange, TextSize, Tree, VerificationEnabled};

        let text = Text::from("{}");
        let Ok(len) = TextSize::of(text.as_str()) else {
            panic!("block fixture exceeds TextSize");
        };
        let mut builder = SyntaxTreeBuilder::sourced_range(text.clone(), TextRange::up_to(len));
        builder.start_node(SyntaxKind::SOURCE_FILE);
        builder.lazy(SyntaxKind::BLOCK_EXPR, len);
        builder.finish_node();
        let edition = Edition::CURRENT;
        let (flat, errors) = builder.finish_raw(edition, Extensions::NONE, VerificationEnabled::Disabled);
        let parse = Parse::with_outline(
            Tree::new(Arc::new(flat)), errors, edition, true, Extensions::NONE,
            VerificationEnabled::Disabled,
        );
        for parsed in [false, true] {
            if parsed {
                let _ = parse.syntax_tree().flat().part(1);
            }
            let (bytes, at) = stored(&parse);
            let result = read(&bytes, at, &text, edition, true, Extensions::NONE);
            assert_eq!(result.err().map(|it| it.what), Some("lazy node is not a function body"));
        }
    }

    #[test]
    fn a_stored_parsed_body_still_requires_braces() {
        let edition = Edition::CURRENT;
        let parse = SourceFile::parse_outline(Text::from("fn f() {}"), edition);
        let tree = parse.syntax_tree().flat();
        let _ = tree.part(tree.lazy_nodes()[0]);
        let (bytes, at) = stored(&parse);
        for source in ["fn f() [}", "fn f() {]"] {
            let text = Text::from(source);
            let result = read(&bytes, at, &text, edition, true, Extensions::NONE);
            assert_eq!(result.err().map(|it| it.what), Some("missing lazy block delimiters"));
        }
    }

    #[test]
    fn highest_extension_survives_deferred_expansion_and_image_restore() -> Result<(), ImageError> {
        let edition = Edition::CURRENT;
        let text = Text::from("fn f() { let x = &uniq value; }");
        let extensions = Extensions::ENUM_LITERALS.with(Extensions::UNIQ);
        let parse = SourceFile::parse_outline_with(text.clone(), edition, extensions);
        assert_eq!(parse.syntax_tree().flat().lazy_nodes().len(), 1);
        let (bytes, at) = stored(&parse);
        assert!(read(&bytes, at, &text, edition, true, Extensions::UNIQ).is_err());
        let restored = read(&bytes, at, &text, edition, true, extensions)?;
        assert!(restored.errors_with_bodies().is_empty());
        let fresh = SourceFile::parse_shared_with(text, edition, extensions);
        assert_eq!(elements(&restored.syntax_node()), elements(&fresh.syntax_node()));
        Ok(())
    }

    #[test]
    fn verification_mode_round_trips_with_lazy_bodies() -> Result<(), ImageError> {
        let edition = Edition::CURRENT;
        let text = Text::from("ghost fn g() {} proof fn f() { ghost { let x = 1; } }");
        let enabled = crate::VerificationEnabled::Enabled;
        let parse = SourceFile::parse_outline_with_verification(
            text.clone(), edition, Extensions::NONE, enabled,
        );
        let (bytes, at) = stored(&parse);
        assert!(read(&bytes, at, &text, edition, true, Extensions::NONE).is_err());
        let restored = super::read_with_verification(
            &bytes, at, &text, edition, true, Extensions::NONE, enabled,
        )?;
        assert_eq!(restored, parse);
        assert!(restored.errors_with_bodies().is_empty());
        Ok(())
    }

    /// What [`read`] says of a record of another edition, syntax extensions or kind of parse.
    const OTHER: &str = "a tree of another edition, syntax extensions or kind of parse";

    /// A file that only parses under each set of syntax extensions, with a body an outline
    /// leaves lazy: stored and read back under the set it is the same parse (the same tree,
    /// its lazy body parsed under the set too, the same errors, none), and its record is
    /// refused under every other set, so a gated tree never reads back as Rust's or the
    /// reverse.
    #[test]
    fn a_stored_gated_parse_reads_back_under_its_extensions_only() {
        let edition = Edition::CURRENT;
        let both = Extensions::UNIQ.with(Extensions::ERROR_UNIONS);
        let sets = [Extensions::NONE, Extensions::UNIQ, Extensions::ERROR_UNIONS, both];
        let source = "fn f(x: &uniq u8) -> &uniq u8 { let y: &uniq u8 = &uniq *x; y }\n\
                      fn g(e: A | B) { h(e) }\n";
        for extensions in sets {
            let text = Text::from(source);
            for outline in [false, true] {
                let parse = match outline {
                    true => SourceFile::parse_outline_with(text.clone(), edition, extensions),
                    false => SourceFile::parse_shared_with(text.clone(), edition, extensions),
                };
                assert_eq!(parse.errors_with_bodies().is_empty(), extensions == both);
                let (bytes, at) = stored(&parse);
                let read = super::read(&bytes, at, &text, edition, outline, extensions)
                    .unwrap_or_else(|it| panic!("{extensions:?}: {it}"));
                assert_eq!(read, parse, "{extensions:?}");
                assert_eq!(read.extensions(), extensions);
                assert_eq!(read.errors_with_bodies(), parse.errors_with_bodies());
                let fresh = SourceFile::parse_shared_with(text.clone(), edition, extensions);
                assert_eq!(elements(read.tree().syntax()), elements(&fresh.syntax_node()));
                for other in sets.into_iter().filter(|&it| it != extensions) {
                    let refused = super::read(&bytes, at, &text, edition, outline, other);
                    assert_eq!(refused.err().map(|it| it.what), Some(OTHER), "{other:?}");
                }
            }
        }
    }

    fn read_other(
        bytes: &Bytes,
        at: usize,
        text: &Text,
        edition: Edition,
        outline: bool,
    ) -> Option<&'static str> {
        read(bytes, at, text, edition, !outline, Extensions::NONE).err().map(|it| it.what)
    }

    /// The digest of what `text` parses to, in full and as an outline with every body
    /// walked: each tree's subtree hash (its elements' words and its text) and its errors.
    fn digest(text: &str) -> String {
        let edition = Edition::CURRENT;
        let mut hasher = blaze_ids::Hasher::new("blaze v2 syntax tree version guard 1");
        for parse in [
            SourceFile::parse_shared(Text::from(text), edition),
            SourceFile::parse_outline(Text::from(text), edition),
        ] {
            let tree = parse.syntax_tree().flat().clone();
            hasher.update(&tree.subtree_hash(0).to_le_bytes());
            for at in tree.lazies() {
                hasher.update(&tree.part(at).subtree_hash(0).to_le_bytes());
            }
            for error in parse.errors_with_bodies() {
                let range = error.range();
                hasher.update(&u32::from(range.start()).to_le_bytes());
                hasher.update(&u32::from(range.end()).to_le_bytes());
                hasher.part(error.to_string().as_bytes());
            }
        }
        format!("{:032x}", hasher.finish().fingerprint().0)
    }

    /// The digest of `text` itself: a file of the test data that was edited (an inline test
    /// added to `generated/runner.rs`) has new trees because it is new text, not because the
    /// parser changed.
    fn text_digest(text: &str) -> String {
        let mut hasher = blaze_ids::Hasher::new("blaze v2 syntax tree version guard text 1");
        hasher.part(text.as_bytes());
        format!("{:032x}", hasher.finish().fingerprint().0)
    }

    /// `test_data/tree_version` is the version and, for each file of the parser's test data,
    /// the digest of its text and of its trees under it: a file whose text is the same but
    /// whose trees changed under the same [`TREE_VERSION`] fails here, as stored trees of the
    /// old parser would be read as this one's. An edited file is no change of the parser: its
    /// line is recorded again, as is every line after a bump (or a new file); the first run
    /// records them.
    #[test]
    fn the_tree_version_names_the_trees_parsed() -> std::io::Result<()> {
        let path = repo_root()?.join("packages/syntax/test_data/tree_version");
        let digests: BTreeMap<String, (String, String)> =
            par_map(&corpus()?, |(name, text)| (name.clone(), (text_digest(text), digest(text))))
                .into_iter()
                .collect();
        let stored = fs::read_to_string(&path).unwrap_or_default();
        let mut lines = stored.lines();
        if lines.next() == Some(TREE_VERSION.to_string().as_str()) {
            let changed: Vec<&str> = lines
                .filter_map(|line| {
                    let mut fields = line.split(' ');
                    Some((fields.next()?, fields.next()?, fields.next()?))
                })
                .filter(|(name, text, trees)| {
                    digests.get(*name).is_some_and(|(now_text, now_trees)| {
                        now_text == text && now_trees != trees
                    })
                })
                .map(|(name, ..)| name)
                .collect();
            assert!(
                changed.is_empty(),
                "the parser makes other trees of {changed:?} under TREE_VERSION {TREE_VERSION}: \
                 bump syntax::image::TREE_VERSION, which records them again"
            );
        }
        let mut now = format!("{TREE_VERSION}\n");
        for (name, (text, trees)) in &digests {
            now.push_str(&format!("{name} {text} {trees}\n"));
        }
        if now != stored {
            fs::write(&path, now)?;
        }
        Ok(())
    }
}
