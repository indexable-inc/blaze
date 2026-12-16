use test_utils::expect;

use crate::TopEntryPoint;

#[test]
fn source_file() {
    check(
        TopEntryPoint::SourceFile,
        "",
        &expect![[r#"
        SOURCE_FILE
    "#]],
    );

    check(
        TopEntryPoint::SourceFile,
        "struct S;",
        &expect![[r#"
        SOURCE_FILE
          STRUCT
            STRUCT_KW "struct"
            WHITESPACE " "
            NAME
              IDENT "S"
            SEMICOLON ";"
    "#]],
    );

    check(
        TopEntryPoint::SourceFile,
        "@error@",
        &expect![[r#"
            SOURCE_FILE
              ERROR
                AT "@"
              ERROR
                PATH
                  PATH_SEGMENT
                    NAME_REF
                      IDENT "error"
              ERROR
                AT "@"
            error 0: expected an item
            error 6: expected an item
            error 6: expected an item
        "#]],
    );
}

#[test]
fn macro_stmt() {
    check(
        TopEntryPoint::MacroStmts,
        "",
        &expect![[r#"
            MACRO_STMTS
        "#]],
    );
    check(
        TopEntryPoint::MacroStmts,
        "#!/usr/bin/rust",
        &expect![[r##"
            MACRO_STMTS
              ERROR
                SHEBANG "#!/usr/bin/rust"
            error 0: expected expression, item or let statement
        "##]],
    );
    check(
        TopEntryPoint::MacroStmts,
        "let x = 1 2 struct S;",
        &expect![[r#"
            MACRO_STMTS
              LET_STMT
                LET_KW "let"
                WHITESPACE " "
                IDENT_PAT
                  NAME
                    IDENT "x"
                WHITESPACE " "
                EQ "="
                WHITESPACE " "
                LITERAL
                  INT_NUMBER "1"
              WHITESPACE " "
              EXPR_STMT
                LITERAL
                  INT_NUMBER "2"
              WHITESPACE " "
              STRUCT
                STRUCT_KW "struct"
                WHITESPACE " "
                NAME
                  IDENT "S"
                SEMICOLON ";"
        "#]],
    );
}

#[test]
fn macro_items() {
    check(
        TopEntryPoint::MacroItems,
        "",
        &expect![[r#"
            MACRO_ITEMS
        "#]],
    );
    check(
        TopEntryPoint::MacroItems,
        "#!/usr/bin/rust",
        &expect![[r##"
            MACRO_ITEMS
              ERROR
                SHEBANG "#!/usr/bin/rust"
            error 0: expected an item
        "##]],
    );
    check(
        TopEntryPoint::MacroItems,
        "struct S; foo!{}",
        &expect![[r#"
            MACRO_ITEMS
              STRUCT
                STRUCT_KW "struct"
                WHITESPACE " "
                NAME
                  IDENT "S"
                SEMICOLON ";"
              WHITESPACE " "
              MACRO_CALL
                PATH
                  PATH_SEGMENT
                    NAME_REF
                      IDENT "foo"
                BANG "!"
                TOKEN_TREE
                  L_CURLY "{"
                  R_CURLY "}"
        "#]],
    );
}

#[test]
fn macro_pattern() {
    check(
        TopEntryPoint::Pattern,
        "",
        &expect![[r#"
            ERROR
            error 0: expected pattern
        "#]],
    );
    check(
        TopEntryPoint::Pattern,
        "Some(_)",
        &expect![[r#"
            TUPLE_STRUCT_PAT
              PATH
                PATH_SEGMENT
                  NAME_REF
                    IDENT "Some"
              L_PAREN "("
              WILDCARD_PAT
                UNDERSCORE "_"
              R_PAREN ")"
        "#]],
    );

    check(
        TopEntryPoint::Pattern,
        "None leftover tokens",
        &expect![[r#"
            ERROR
              IDENT_PAT
                NAME
                  IDENT "None"
              WHITESPACE " "
              IDENT "leftover"
              WHITESPACE " "
              IDENT "tokens"
        "#]],
    );

    check(
        TopEntryPoint::Pattern,
        "@err",
        &expect![[r#"
            ERROR
              ERROR
                AT "@"
              IDENT "err"
            error 0: expected pattern
        "#]],
    );

    check(
        TopEntryPoint::Pattern,
        "| 42 | 43",
        &expect![[r#"
            OR_PAT
              PIPE "|"
              WHITESPACE " "
              LITERAL_PAT
                LITERAL
                  INT_NUMBER "42"
              WHITESPACE " "
              PIPE "|"
              WHITESPACE " "
              LITERAL_PAT
                LITERAL
                  INT_NUMBER "43"
        "#]],
    );

    check(
        TopEntryPoint::Pattern,
        "| 42",
        &expect![[r#"
            OR_PAT
              PIPE "|"
              WHITESPACE " "
              LITERAL_PAT
                LITERAL
                  INT_NUMBER "42"
        "#]],
    );
}

#[test]
fn type_() {
    check(
        TopEntryPoint::Type,
        "",
        &expect![[r#"
            ERROR
            error 0: expected type
        "#]],
    );

    check(
        TopEntryPoint::Type,
        "Option<!>",
        &expect![[r#"
            PATH_TYPE
              PATH
                PATH_SEGMENT
                  NAME_REF
                    IDENT "Option"
                  GENERIC_ARG_LIST
                    L_ANGLE "<"
                    TYPE_ARG
                      NEVER_TYPE
                        BANG "!"
                    R_ANGLE ">"
        "#]],
    );
    check(
        TopEntryPoint::Type,
        "() () ()",
        &expect![[r#"
            ERROR
              TUPLE_TYPE
                L_PAREN "("
                R_PAREN ")"
              WHITESPACE " "
              L_PAREN "("
              R_PAREN ")"
              WHITESPACE " "
              L_PAREN "("
              R_PAREN ")"
        "#]],
    );
    check(
        TopEntryPoint::Type,
        "$$$",
        &expect![[r#"
            ERROR
              ERROR
                DOLLAR "$"
              DOLLAR "$"
              DOLLAR "$"
            error 0: expected type
        "#]],
    );
    check(
        TopEntryPoint::Type,
        "builtin #",
        &expect![[r#"
            ERROR
              BUILTIN_KW "builtin"
              WHITESPACE " "
              POUND "#"
            error 9: expected `pattern_type`
        "#]],
    );
    check(
        TopEntryPoint::Type,
        "builtin # foo",
        &expect![[r#"
            ERROR
              ERROR
                BUILTIN_KW "builtin"
                WHITESPACE " "
                POUND "#"
              WHITESPACE " "
              IDENT "foo"
            error 9: expected `pattern_type`
        "#]],
    );
    check(
        TopEntryPoint::Type,
        "unsafe",
        &expect![[r#"
            ERROR
              UNSAFE_KW "unsafe"
            error 6: expected `fn`
        "#]],
    );
    check(
        TopEntryPoint::Type,
        "extern \"C\"",
        &expect![[r#"
            ERROR
              ABI
                EXTERN_KW "extern"
                WHITESPACE " "
                STRING "\"C\""
            error 10: expected `fn`
        "#]],
    );
}

#[test]
fn expr() {
    check(
        TopEntryPoint::Expr,
        "",
        &expect![[r#"
            ERROR
            error 0: expected expression
        "#]],
    );
    check(
        TopEntryPoint::Expr,
        "2 + 2 == 5",
        &expect![[r#"
        BIN_EXPR
          BIN_EXPR
            LITERAL
              INT_NUMBER "2"
            WHITESPACE " "
            PLUS "+"
            WHITESPACE " "
            LITERAL
              INT_NUMBER "2"
          WHITESPACE " "
          EQ2 "=="
          WHITESPACE " "
          LITERAL
            INT_NUMBER "5"
    "#]],
    );
    check(
        TopEntryPoint::Expr,
        "let _ = 0;",
        &expect![[r#"
            ERROR
              LET_EXPR
                LET_KW "let"
                WHITESPACE " "
                WILDCARD_PAT
                  UNDERSCORE "_"
                WHITESPACE " "
                EQ "="
                WHITESPACE " "
                LITERAL
                  INT_NUMBER "0"
              SEMICOLON ";"
        "#]],
    );
}

#[test]
fn split_tuple_fields_form_one_deep_postfix_chain() {
    use crate::{Edition, LexedStr, Step, SyntaxKind};

    let splits = 16_384;
    let text = format!("x.{}0", "0. ".repeat(splits));
    let lexed = LexedStr::new(Edition::CURRENT, &text);
    let output = TopEntryPoint::Expr.parse(&lexed.to_input(Edition::CURRENT));
    let mut steps = output.iter();
    for _ in 0..=splits {
        assert_eq!(steps.next(), Some(Step::Enter { kind: SyntaxKind::FIELD_EXPR }));
    }
    assert_eq!(steps.next(), Some(Step::Enter { kind: SyntaxKind::PATH_EXPR }));
    let trailing = steps.filter(|s| matches!(s, Step::FloatSplit { ends_in_dot: true }));
    assert_eq!(trailing.count(), splits);
    assert!(!output.iter().any(|s| matches!(s, Step::Error { .. })));
}

/// The grammar allocates a fixed number of buffers per parse, none per token or node, so this
/// budget holds for files of any size:
/// - the event list, sized at 2 events a token, plus one doubling, since a token is about 3.1
///   events at 1.05 nodes a token;
/// - the output's words, sized exactly;
/// - `event::process`'s forward-parent list, which starts empty and grows to the longest
///   `precede` chain (a method chain is one link a call): three allocations reach 16.
#[test]
fn a_parse_allocates_its_buffers_not_per_token() {
    for text in super::sources() {
        let lexed = crate::LexedStr::new(crate::Edition::CURRENT, &text);
        let input = lexed.to_input(crate::Edition::CURRENT);
        drop(TopEntryPoint::SourceFile.parse(&input));
        blaze_alloc_count::assert_at_most(0, "parsing one of the parser's sources again", || {
            TopEntryPoint::SourceFile.parse(&input)
        });
    }
}

#[track_caller]
fn check(entry: TopEntryPoint, input: &str, expect: &test_utils::Expect) {
    let (parsed, _errors) = super::parse(entry, input, crate::Edition::CURRENT);
    expect.assert_eq(&parsed)
}
