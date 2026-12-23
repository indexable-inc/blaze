//! Types, with rustc's `parse_ty_common` span: the type's first token to its last.

use syntax::{NodeOrToken, SyntaxKind};
use syntax::view::{self as ra, AstNode};

use super::Lower;
use crate::ast::{self, DUMMY_NODE_ID, ThinVec};

impl Lower<'_> {
    pub(crate) fn ty(&self, ty: ra::Type<'_>) -> Box<ast::Ty> {
        let span = self.nsp(ty.syntax());
        let kind = match ty {
            ra::Type::ArrayType(t) => {
                let elem = self.opt_ty(t.ty(), span);
                match t.const_arg().and_then(|c| c.expr()) {
                    Some(len) => ast::TyKind::Array(elem, self.anon_const(len)),
                    None => self.ty_kind_err(span),
                }
            }
            ra::Type::SliceType(t) => ast::TyKind::Slice(self.opt_ty(t.ty(), span)),
            ra::Type::DynTraitType(t) => {
                let bounds = t
                    .type_bound_list()
                    .map(|b| self.bounds(b))
                    .unwrap_or_default();
                let syntax = if t.dyn_token().is_some() {
                    ast::TraitObjectSyntax::Dyn
                } else {
                    ast::TraitObjectSyntax::None
                };
                ast::TyKind::TraitObject(bounds, syntax)
            }
            ra::Type::ImplTraitType(t) => {
                let bounds = t
                    .type_bound_list()
                    .map(|b| self.bounds(b))
                    .unwrap_or_default();
                ast::TyKind::ImplTrait(DUMMY_NODE_ID, bounds)
            }
            ra::Type::FnPtrType(t) => ast::TyKind::FnPtr(self.fn_ptr(t, ThinVec::new())),
            ra::Type::ForType(t) => {
                let params: ThinVec<ast::GenericParam> = t
                    .for_binder()
                    .and_then(|b| b.generic_param_list())
                    .map(|l| l.generic_params().map(|g| self.generic_param(g)).collect())
                    .unwrap_or_default();
                if let Some(ra::Type::FnPtrType(f)) = t.ty() {
                    ast::TyKind::FnPtr(self.fn_ptr(f, params))
                } else {
                    self.unsupported(span, "a `for<..>` type that is not a function pointer");
                    ast::TyKind::Err(ast::ErrorGuaranteed::unchecked_error_guaranteed())
                }
            }
            ra::Type::UnsafeBinderType(t) => {
                let generic_params: ThinVec<ast::GenericParam> = t
                    .generic_param_list()
                    .map(|l| l.generic_params().map(|g| self.generic_param(g)).collect())
                    .unwrap_or_default();
                ast::TyKind::UnsafeBinder(Box::new(ast::UnsafeBinderTy {
                    generic_params,
                    inner_ty: self.opt_ty(t.ty(), span),
                }))
            }
            ra::Type::InferType(_) => ast::TyKind::Infer,
            ra::Type::MacroType(t) => match t.macro_call() {
                Some(mc) => ast::TyKind::MacCall(self.mac_call(mc)),
                None => self.ty_kind_err(span),
            },
            ra::Type::NeverType(_) => ast::TyKind::Never,
            ra::Type::ParenType(t) => ast::TyKind::Paren(self.opt_ty(t.ty(), span)),
            ra::Type::PathType(t) => match t.path() {
                Some(p) => {
                    let (qself, path) = self.path(p);
                    ast::TyKind::Path(qself, path)
                }
                None => self.ty_kind_err(span),
            },
            ra::Type::PtrType(t) => {
                let mutbl = super::mutability(t.mut_token());
                ast::TyKind::Ptr(self.opt_ty(t.ty(), span), mutbl)
            }
            ra::Type::RefType(t) => {
                // A field view can have its own `mut` tokens directly on the reference.
                if t.syntax().child_token(SyntaxKind::L_CURLY).is_some() {
                    self.unsupported(span, "a reference with a field view");
                }
                if t.syntax().child_token(SyntaxKind::OUT_KW).is_some() {
                    self.unsupported(span, "an output reference");
                }
                let mutbl = super::mutability(t.mut_token());
                let lt = t.lifetime().map(|l| self.lifetime(l));
                ast::TyKind::Ref(lt, self.opt_ty(t.ty(), span), mutbl)
            }
            ra::Type::TupleType(t) => ast::TyKind::Tup(t.fields().map(|f| self.ty(f)).collect()),
            ra::Type::PatternType(_) => {
                self.unsupported(span, "a pattern type");
                ast::TyKind::Err(ast::ErrorGuaranteed::unchecked_error_guaranteed())
            }
            ra::Type::UnionType(_) => {
                self.unsupported(span, "an error union (`#![blaze::error_unions]`)");
                ast::TyKind::Err(ast::ErrorGuaranteed::unchecked_error_guaranteed())
            }
            ra::Type::RecordType(_) => {
                self.unsupported(span, "a record type (`#![blaze::records]`)");
                ast::TyKind::Err(ast::ErrorGuaranteed::unchecked_error_guaranteed())
            }
        };
        Box::new(ast::Ty {
            id: DUMMY_NODE_ID,
            kind,
            span,
        })
    }

    pub(crate) fn opt_ty(&self, ty: Option<ra::Type<'_>>, span: crate::span::Span) -> Box<ast::Ty> {
        match ty {
            Some(ty) => self.ty(ty),
            None => {
                self.unsupported(span, "a type rust-analyzer did not parse");
                self.ty_err(span)
            }
        }
    }

    fn ty_kind_err(&self, span: crate::span::Span) -> ast::TyKind {
        self.unsupported(span, "a type rust-analyzer did not parse");
        ast::TyKind::Err(ast::ErrorGuaranteed::unchecked_error_guaranteed())
    }

    /// Walk the row's tokens to preserve comments between names and separators.
    pub(super) fn effect_row(&self, row: ra::EffectRow<'_>) -> ast::EffectRow {
        let row = row.syntax();
        let mut text = String::new();
        let mut comma = false;
        for token in row.descendants_with_tokens().filter_map(NodeOrToken::into_token) {
            let kind = token.kind();
            if matches!(kind, SyntaxKind::BANG | SyntaxKind::SLASH) {
                text.push_str("/ ");
            } else if kind == SyntaxKind::L_CURLY {
                text.push('{');
            } else if kind == SyntaxKind::R_CURLY {
                text.push('}');
            } else if kind == SyntaxKind::COMMA {
                // Delay separators so a trailing comma or a comma before a tail disappears.
                comma = true;
            } else if matches!(kind, SyntaxKind::PIPE | SyntaxKind::DOT2) {
                if !text.ends_with(['{', ' ', '\n']) {
                    text.push(' ');
                }
                text.push_str("| ");
                comma = false;
            } else if kind == SyntaxKind::IDENT {
                if comma {
                    text.push_str(", ");
                }
                text.push_str(token.text());
                comma = false;
            } else if kind == SyntaxKind::COMMENT {
                if comma {
                    text.push_str(", ");
                    comma = false;
                } else if !text.ends_with(['{', ' ', '\n']) {
                    text.push(' ');
                }
                text.push_str(token.text());
                text.push(if token.text().starts_with("//") { '\n' } else { ' ' });
            } else if kind != SyntaxKind::WHITESPACE {
                self.unsupported(self.tsp(token), "an unexpected token in an effect row");
            }
        }
        ast::EffectRow { text, span: self.nsp(row) }
    }

    /// rustc's `parse_ty_fn_ptr`: `decl_span` runs from the qualifiers (after any `for<..>`)
    /// through the return type.
    fn fn_ptr(
        &self,
        t: ra::FnPtrType<'_>,
        generic_params: ThinVec<ast::GenericParam>,
    ) -> Box<ast::FnPtrTy> {
        let decl_span = self.nsp(t.syntax());
        let safety = match t.unsafe_token() {
            Some(u) => ast::Safety::Unsafe(self.tsp(u)),
            None => ast::Safety::Default,
        };
        let ext = self.abi(t.abi());
        let mut decl = Box::new(self.fn_decl(t.param_list(), t.ret_type(), decl_span));
        decl.effects = t.effect_row().map(|row| self.effect_row(row));
        if let Some(c) = t.const_token().or(t.async_token()) {
            self.unsupported(self.tsp(c), "a `const` or `async` function pointer");
        }
        if let Some(pure) = t.syntax().child_token(SyntaxKind::PURE_KW) {
            self.unsupported(self.tsp(pure), "a `pure` function pointer");
        }
        Box::new(ast::FnPtrTy {
            safety,
            ext,
            generic_params,
            decl,
            decl_span,
        })
    }

    /// `extern` or `extern "abi"` (rustc's `parse_extern`).
    pub(crate) fn abi(&self, abi: Option<ra::Abi<'_>>) -> ast::Extern {
        let Some(abi) = abi else {
            return ast::Extern::None;
        };
        let Some(kw) = abi.extern_token() else {
            return ast::Extern::None;
        };
        let kw_span = self.tsp(kw);
        match abi.string_token() {
            None => ast::Extern::Implicit(kw_span),
            Some(s) => match self.str_lit(s) {
                Some(lit) => ast::Extern::Explicit(lit, kw_span),
                None => ast::Extern::Implicit(kw_span),
            },
        }
    }

    /// A string literal as `ast::StrLit`, as rustc's `parse_str_lit` builds it for ABIs.
    pub(crate) fn str_lit(&self, token: ra::Token<'_>) -> Option<ast::StrLit> {
        let span = self.tsp(token);
        let lit = self.token_lit(token);
        let Ok(ast::LitKind::Str(symbol_unescaped, style)) = ast::LitKind::from_token_lit(lit) else {
            self.unsupported(span, "an ABI that is not a plain string");
            return None;
        };
        Some(ast::StrLit {
            symbol: lit.symbol,
            suffix: lit.suffix,
            symbol_unescaped,
            style,
            span,
        })
    }

    /// Generics of an item that has them, with rustc's empty spans when written without.
    pub(crate) fn item_generics<'t>(
        &self,
        node: impl ra::HasGenericParams<'t>,
        after: crate::span::Span,
        where_after: crate::span::Span,
    ) -> ast::Generics {
        self.generics(
            node.generic_param_list(),
            node.where_clause(),
            after,
            where_after,
        )
    }

    pub(crate) fn opt_bounds<'t>(&self, node: impl ra::HasTypeBounds<'t>) -> ast::GenericBounds {
        node.type_bound_list()
            .map(|b| self.bounds(b))
            .unwrap_or_default()
    }
}
