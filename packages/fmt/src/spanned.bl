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

impl Spanned for ast::AssocItem {
    fn span(&self) -> Span {
        span_with_attrs(&self.attrs, self.span.lo(), self.span.hi())
    }
}

impl ast::Expr {
    /// Named arguments store the field's outer attributes before the value's own attributes.
    pub(crate) fn split_argument_attrs(&self) -> (&[ast::Attribute], &[ast::Attribute]) {
        let count = self.label.map_or(0, |label| {
            self.attrs.partition_point(|attr| attr.span.hi() <= label.span.lo())
        });
        self.attrs.split_at(count)
    }
}

impl Spanned for ast::Expr {
    fn span(&self) -> Span {
        let (_, value_attrs) = self.split_argument_attrs();
        span_with_attrs(value_attrs, self.span.lo(), self.span.hi())
    }
}

impl Spanned for ast::ExprField {
    fn span(&self) -> Span {
        span_with_attrs(&self.attrs, self.span.lo(), self.span.hi())
    }
}

impl Spanned for ast::ForeignItem {
    fn span(&self) -> Span {
        span_with_attrs(&self.attrs, self.span.lo(), self.span.hi())
    }
}

impl Spanned for ast::Item {
    fn span(&self) -> Span {
        span_with_attrs(&self.attrs, self.span.lo(), self.span.hi())
    }
}

impl Spanned for ast::Local {
    fn span(&self) -> Span {
        span_with_attrs(&self.attrs, self.span.lo(), self.span.hi())
    }
}

impl Spanned for ast::WherePredicate {
    fn span(&self) -> Span {
        span_with_attrs(&self.attrs, self.span.lo(), self.span.hi())
    }
}

impl Spanned for ast::Pat {
    fn span(&self) -> Span {
        self.span
    }
}

impl Spanned for ast::Ty {
    fn span(&self) -> Span {
        self.span
    }
}

impl Spanned for ast::FnRetTy {
    fn span(&self) -> Span {
        self.span()
    }
}

impl Spanned for ast::GenericBound {
    fn span(&self) -> Span {
        self.span()
    }
}

impl Spanned for ast::MetaItemInner {
    fn span(&self) -> Span {
        self.span()
    }
}

impl Spanned for ast::Stmt {
    fn span(&self) -> Span {
        let lo = match &self.kind {
            ast::StmtKind::Let(local) => local.span().lo(),
            ast::StmtKind::Item(item) => item.span().lo(),
            ast::StmtKind::Expr(expr) | ast::StmtKind::Semi(expr) => expr.span().lo(),
            ast::StmtKind::MacCall(mac) => mac.attrs.first().map_or(self.span.lo(), |a| a.span.lo()),
            ast::StmtKind::Empty => return self.span,
        };
        mk_sp(lo, self.span.hi())
    }
}

impl Spanned for ast::Arm {
    fn span(&self) -> Span {
        let lo = self.attrs.first().map_or(self.pat.span.lo(), |a| a.span.lo());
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
        let lo = if let Some(attr) = self.attrs.first() {
            attr.span.lo()
        } else if let ast::GenericParamKind::Const { span, .. } = self.kind {
            span.lo()
        } else {
            self.ident.span.lo()
        };
        let hi = self.bounds.last().map_or(self.ident.span.hi(), |bound| bound.span().hi());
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
