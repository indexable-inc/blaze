use test_utils::expect_text;

use crate::TopEntryPoint;

#[test]
fn source_file() {
    expect_text(
        r#"
        SOURCE_FILE
    "#,
        &parse_text(TopEntryPoint::SourceFile, ""),
    );

    expect_text(
        r#"
        SOURCE_FILE
          STRUCT
            STRUCT_KW "struct"
            WHITESPACE " "
            NAME
              IDENT "S"
            SEMICOLON ";"
    "#,
        &parse_text(TopEntryPoint::SourceFile, "struct S;"),
    );

    expect_text(
        r#"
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
        "#,
        &parse_text(TopEntryPoint::SourceFile, "@error@"),
    );
}

#[test]
fn macro_stmt() {
    expect_text(
        r#"
            MACRO_STMTS
        "#,
        &parse_text(TopEntryPoint::MacroStmts, ""),
    );
    expect_text(
        r##"
            MACRO_STMTS
              ERROR
                SHEBANG "#!/usr/bin/rust"
            error 0: expected expression, item or let statement
        "##,
        &parse_text(TopEntryPoint::MacroStmts, "#!/usr/bin/rust"),
    );
    expect_text(
        r#"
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
        "#,
        &parse_text(TopEntryPoint::MacroStmts, "let x = 1 2 struct S;"),
    );
}

#[test]
fn macro_items() {
    expect_text(
        r#"
            MACRO_ITEMS
        "#,
        &parse_text(TopEntryPoint::MacroItems, ""),
    );
    expect_text(
        r##"
            MACRO_ITEMS
              ERROR
                SHEBANG "#!/usr/bin/rust"
            error 0: expected an item
        "##,
        &parse_text(TopEntryPoint::MacroItems, "#!/usr/bin/rust"),
    );
    expect_text(
        r#"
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
        "#,
        &parse_text(TopEntryPoint::MacroItems, "struct S; foo!{}"),
    );
}

#[test]
fn macro_pattern() {
    expect_text(
        r#"
            ERROR
            error 0: expected pattern
        "#,
        &parse_text(TopEntryPoint::Pattern, ""),
    );
    expect_text(
        r#"
            TUPLE_STRUCT_PAT
              PATH
                PATH_SEGMENT
                  NAME_REF
                    IDENT "Some"
              L_PAREN "("
              WILDCARD_PAT
                UNDERSCORE "_"
              R_PAREN ")"
        "#,
        &parse_text(TopEntryPoint::Pattern, "Some(_)"),
    );

    expect_text(
        r#"
            ERROR
              IDENT_PAT
                NAME
                  IDENT "None"
              WHITESPACE " "
              IDENT "leftover"
              WHITESPACE " "
              IDENT "tokens"
        "#,
        &parse_text(TopEntryPoint::Pattern, "None leftover tokens"),
    );

    expect_text(
        r#"
            ERROR
              ERROR
                AT "@"
              IDENT "err"
            error 0: expected pattern
        "#,
        &parse_text(TopEntryPoint::Pattern, "@err"),
    );

    expect_text(
        r#"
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
        "#,
        &parse_text(TopEntryPoint::Pattern, "| 42 | 43"),
    );

    expect_text(
        r#"
            OR_PAT
              PIPE "|"
              WHITESPACE " "
              LITERAL_PAT
                LITERAL
                  INT_NUMBER "42"
        "#,
        &parse_text(TopEntryPoint::Pattern, "| 42"),
    );
}

#[test]
fn type_() {
    expect_text(
        r#"
            ERROR
            error 0: expected type
        "#,
        &parse_text(TopEntryPoint::Type, ""),
    );

    expect_text(
        r#"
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
        "#,
        &parse_text(TopEntryPoint::Type, "Option<!>"),
    );
    expect_text(
        r#"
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
        "#,
        &parse_text(TopEntryPoint::Type, "() () ()"),
    );
    expect_text(
        r#"
            ERROR
              ERROR
                DOLLAR "$"
              DOLLAR "$"
              DOLLAR "$"
            error 0: expected type
        "#,
        &parse_text(TopEntryPoint::Type, "$$$"),
    );
    expect_text(
        r##"
            ERROR
              BUILTIN_KW "builtin"
              WHITESPACE " "
              POUND "#"
            error 9: expected `pattern_type`
        "##,
        &parse_text(TopEntryPoint::Type, "builtin #"),
    );
    expect_text(
        r##"
            ERROR
              ERROR
                BUILTIN_KW "builtin"
                WHITESPACE " "
                POUND "#"
              WHITESPACE " "
              IDENT "foo"
            error 9: expected `pattern_type`
        "##,
        &parse_text(TopEntryPoint::Type, "builtin # foo"),
    );
    expect_text(
        r#"
            ERROR
              UNSAFE_KW "unsafe"
            error 6: expected `fn`
        "#,
        &parse_text(TopEntryPoint::Type, "unsafe"),
    );
    expect_text(
        r#"
            ERROR
              ABI
                EXTERN_KW "extern"
                WHITESPACE " "
                STRING "\"C\""
            error 10: expected `fn`
        "#,
        &parse_text(TopEntryPoint::Type, "extern \"C\""),
    );
}

#[test]
fn expr() {
    expect_text(
        r#"
            ERROR
            error 0: expected expression
        "#,
        &parse_text(TopEntryPoint::Expr, ""),
    );
    expect_text(
        r#"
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
    "#,
        &parse_text(TopEntryPoint::Expr, "2 + 2 == 5"),
    );
    expect_text(
        r#"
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
        "#,
        &parse_text(TopEntryPoint::Expr, "let _ = 0;"),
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

fn parse_text(entry: TopEntryPoint, input: &str) -> String {
    super::parse(entry, input, crate::Edition::CURRENT).0
}
