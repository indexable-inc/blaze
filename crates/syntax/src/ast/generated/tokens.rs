//! Typed tokens and their corresponding syntax kinds.

use crate::{
    node_schema::{syntax_tokens, syntax_wrapper},
    SyntaxKind::{self, *},
    SyntaxToken,
    ast::AstToken,
};

syntax_tokens!(owned);
