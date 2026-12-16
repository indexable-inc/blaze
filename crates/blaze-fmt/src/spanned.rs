// Follows `src/tools/rustfmt/src/spanned.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use core::cmp::max;

use crate::ast;
use crate::span::{BytePos, Span};

use crate::macros::MacroArg;
use crate::utils::mk_sp;

/// Spanned returns a span including attributes, if available.
pub(crate) trait Spanned {
    fn span(&self) -> Span;
}

impl<T: Spanned> Spanned for Box<T> {
    fn span(&self) -> Span {
        (**self).span()
    }
}

impl<T> Spanned for crate::span::Spanned<T> {
    fn span(&self) -> Span {
        self.span
    }
}

fn span_with_attrs(attrs: &[ast::Attribute], lo: BytePos, hi: BytePos) -> Span {
    let first = attrs.iter().find(|attr| attr.style == ast::AttrStyle::Outer);
    mk_sp(first.map_or(lo, |attr| attr.span.lo()), hi)
}

macro_rules! implement_spanned {
    ($this:ident => $span:expr; $($node:ident),+) => {
        $(
            impl Spanned for ast::$node {
                fn span(&$this) -> Span {
                    $span
                }
            }
        )+
    };
}

implement_spanned!(self => span_with_attrs(&self.attrs, self.span.lo(), self.span.hi());
    AssocItem, Expr, ExprField, ForeignItem, Item, Local, WherePredicate);
implement_spanned!(self => self.span; Pat, Ty);
implement_spanned!(self => self.span(); FnRetTy, GenericBound, MetaItemInner);

impl Spanned for ast::Stmt {
    fn span(&self) -> Span {
        let lo = match &self.kind {
            ast::StmtKind::Let(local) => local.span().lo(),
            ast::StmtKind::Item(item) => item.span().lo(),
            ast::StmtKind::Expr(expr) | ast::StmtKind::Semi(expr) => expr.span().lo(),
            ast::StmtKind::MacCall(mac) if !mac.attrs.is_empty() => mac.attrs[0].span.lo(),
            ast::StmtKind::MacCall(_) | ast::StmtKind::Empty => return self.span,
        };
        mk_sp(lo, self.span.hi())
    }
}

impl Spanned for ast::Arm {
    fn span(&self) -> Span {
        let lo = if self.attrs.is_empty() {
            self.pat.span.lo()
        } else {
            self.attrs[0].span.lo()
        };
        let hi = if let Some(body) = &self.body {
            body.span.hi()
        } else {
            self.pat.span.hi()
        };
        span_with_attrs(&self.attrs, lo, hi)
    }
}

impl Spanned for ast::Param {
    fn span(&self) -> Span {
        if crate::items::is_named_param(self) {
            mk_sp(crate::items::span_lo_for_param(self), self.ty.span.hi())
        } else {
            self.ty.span
        }
    }
}

impl Spanned for ast::GenericParam {
    fn span(&self) -> Span {
        let lo = match self.kind {
            _ if !self.attrs.is_empty() => self.attrs[0].span.lo(),
            ast::GenericParamKind::Const { span, .. } => span.lo(),
            ast::GenericParamKind::Lifetime | ast::GenericParamKind::Type { .. } => {
                self.ident.span.lo()
            }
        };
        let hi = if self.bounds.is_empty() {
            self.ident.span.hi()
        } else {
            self.bounds.last().unwrap().span().hi()
        };
        let ty_hi = if let ast::GenericParamKind::Type {
            default: Some(ref ty),
        }
        | ast::GenericParamKind::Const { ref ty, .. } = self.kind
        {
            ty.span().hi()
        } else {
            hi
        };
        mk_sp(lo, max(hi, ty_hi))
    }
}

impl Spanned for ast::FieldDef {
    fn span(&self) -> Span {
        // FIXME(default_field_values): This needs to be adjusted.
        span_with_attrs(&self.attrs, self.span.lo(), self.ty.span.hi())
    }
}

impl Spanned for ast::GenericArg {
    fn span(&self) -> Span {
        match *self {
            ast::GenericArg::Lifetime(ref lt) => lt.ident.span,
            ast::GenericArg::Type(ref ty) => ty.span(),
            ast::GenericArg::Const(ref _const) => _const.value.span(),
        }
    }
}

impl Spanned for MacroArg {
    fn span(&self) -> Span {
        match *self {
            MacroArg::Expr(ref expr) => expr.span(),
            MacroArg::Ty(ref ty) => ty.span(),
            MacroArg::Pat(ref pat) => pat.span(),
            MacroArg::Item(ref item) => item.span(),
            MacroArg::Keyword(_, span) => span,
        }
    }
}

impl Spanned for ast::PreciseCapturingArg {
    fn span(&self) -> Span {
        match self {
            ast::PreciseCapturingArg::Lifetime(lt) => lt.ident.span,
            ast::PreciseCapturingArg::Arg(path, _) => path.span,
        }
    }
}
