//! Typed token views and their corresponding syntax kinds.

use crate::{
    node_schema::{syntax_tokens, syntax_wrapper},
    SyntaxKind::{self, *},
    view::{AstToken, Token},
};

syntax_tokens!(view);
