//! Issue #2914: RFC 2229 capture precision for struct-update (FRU) closures (`..job.settings`).
//!
//! `|| Settings { replaced: 2, ..job.settings }` must capture ONLY `job.settings.kept`
//! (`[Field(0), Field(0)]`, `len == 2`), NOT widen to `job` (`len == 0`) or `job.settings`
//! (`len == 1`), so disjoint moves such as `drop(job.owned)` remain valid.

use std::vec::Vec;

use super::{check_body, clauses};
use crate::body::{Expr, IntSuffix, StructBase};
use crate::columns::CaptureKind;
use crate::env_fields::CaptureProj;
use crate::fixture::{Bb, Fx, show};
use crate::ids::{ItemKey, LangItem, Name, UintTy};
use crate::infer::InferPlant;
use crate::machine::Plant;

struct FruWorld {
    fx: Fx,
    copy_case: ItemKey,
    non_copy_case: ItemKey,
}

fn fru_world() -> FruWorld {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, clauses(&[]), &[]);
    fx.lang(LangItem::Sized, sized);
    let copy = fx.tr("Copy", 1, clauses(&[]), &[]);
    fx.lang(LangItem::Copy, copy);
    let drop = fx.tr("Drop", 1, clauses(&[]), &[]);
    fx.lang(LangItem::Drop, drop);

    let u8_ = fx.u8();
    let unit = fx.unit();
    fx.imp("impl Copy for u8", 0, u8_, Some((copy, &[])), &[], clauses(&[]));

    let owned = fx.strukt("Owned", 0, &[("v", u8_)]);
    let owned_ty = fx.adt(owned, &[]);

    let settings = fx.strukt("Settings", 0, &[("kept", u8_), ("replaced", u8_)]);
    let settings_ty = fx.adt(settings, &[]);
    fx.imp("impl Copy for Settings", 0, settings_ty, Some((copy, &[])), &[], clauses(&[]));

    let job = fx.strukt("Job", 0, &[("settings", settings_ty), ("owned", owned_ty)]);
    let job_ty = fx.adt(job, &[]);

    let nc_settings = fx.strukt("NonCopySettings", 0, &[("kept", owned_ty), ("replaced", u8_)]);
    let nc_settings_ty = fx.adt(nc_settings, &[]);

    let holder = fx.strukt("Holder", 0, &[("inner", nc_settings_ty), ("other", owned_ty)]);
    let holder_ty = fx.adt(holder, &[]);

    let copy_case = fx.func("copy_case", 0, &[job_ty], unit, clauses(&[]));
    let non_copy_case = fx.func("non_copy_case", 0, &[holder_ty], unit, clauses(&[]));
    fx.finish();
    FruWorld { fx, copy_case, non_copy_case }
}

#[test]
fn replaying_nested_captures_excludes_the_outer_closures_own_locals() {
    let w = fru_world();
    let mut b = Bb::new();
    let job = b.param("job");
    let local = b.bind("local");
    let one = b.int(Some(IntSuffix::Uint(UintTy::U8)));
    let init = b.let_(local, None, one);
    let base = b.local(job);
    let settings = b.e(Expr::Field { base, name: Name::of("settings") });
    let kept = b.e(Expr::Field { base: settings, name: Name::of("kept") });
    let value = b.local(local);
    let pair = b.tuple(&[kept, value]);
    let inner = b.closure(&[], pair);
    let stmt = b.semi(inner);
    let body = b.block(&[init, stmt], None);
    let outer = b.closure(&[], body);
    let st = b.semi(outer);
    let root = b.block(&[st], None);
    let c = check_body(&w.fx, &b, w.copy_case, root, Plant::None, InferPlant::None);
    assert_eq!(c.diags.len(), 0, "{:?}", c.diags);
    let inner_fields: Vec<_> = c.env_fields_by::<crate::Places>(inner).map(|f| (f.base, f.len)).collect();
    let outer_fields: Vec<_> = c.env_fields_by::<crate::Places>(outer).map(|f| (f.base, f.len)).collect();
    assert_eq!(inner_fields, [(job, 2), (local, 0)]);
    assert_eq!(outer_fields, [(job, 2)]);
}

#[test]
fn repeated_reverse_order_field_reads_merge_at_the_packed_boundary() {
    for packed in [false, true] {
        let mut w = fru_world();
        if packed {
            let settings = w.fx.key_of("Settings");
            w.fx.set_attrs(settings, crate::world::TypeAttrs(crate::world::TypeAttrs::PACKED));
        }
        let mut b = Bb::new();
        let job = b.param("job");
        let mut values = Vec::new();
        for name in ["replaced", "kept", "replaced"] {
            let base = b.local(job);
            let settings = b.e(Expr::Field { base, name: Name::of("settings") });
            values.push(b.e(Expr::Field { base: settings, name: Name::of(name) }));
        }
        let tuple = b.tuple(&values);
        let cl = b.closure(&[], tuple);
        let st = b.semi(cl);
        let root = b.block(&[st], None);
        let c = check_body(&w.fx, &b, w.copy_case, root, Plant::None, InferPlant::None);
        assert_eq!(c.diags.len(), 0, "{:?}", c.diags);
        let fields: Vec<_> = c.env_fields_by::<crate::Places>(cl).collect();
        assert_eq!(fields.len(), if packed { 1 } else { 2 });
        for (i, f) in fields.iter().enumerate() {
            assert_eq!((f.base, f.how), (job, CaptureKind::ByRef));
            assert_eq!(f.len, if packed { 1 } else { 2 });
            assert_eq!(f.proj(&c, 0).map(|(p, _)| p), Some(CaptureProj::Field { variant: 0, field: 0 }));
            if !packed {
                assert_eq!(f.proj(&c, 1).map(|(p, _)| p), Some(CaptureProj::Field { variant: 0, field: crate::fixture::ordinal(i) }));
            }
        }
    }
}

/// Issue #2914 exact shape: `|| Settings { replaced: 2, ..job.settings }` captures
/// `job.settings.kept` (`len == 2`, `ByRef`, `&u8`), never widening to `job` (`len == 0`).
#[test]
fn fru_closure_captures_only_taken_copy_field() {
    let w = fru_world();
    let mut b = Bb::new();
    let job = b.param("job");
    let ljob = b.local(job);
    let base = b.e(Expr::Field { base: ljob, name: Name::of("settings") });
    let two = b.int(Some(IntSuffix::Uint(UintTy::U8)));
    let fru = b.struct_lit(&["Settings"], &[("replaced", two)], Some(base));
    let cl = b.closure(&[], fru);
    let st = b.semi(cl);
    let root = b.block(&[st], None);

    let c = check_body(&w.fx, &b, w.copy_case, root, Plant::None, InferPlant::None);
    assert_eq!(c.diags.len(), 0, "{:?}", c.diags);

    let fields: Vec<_> = c.env_fields_by::<crate::Places>(cl).collect();
    assert_eq!(fields.len(), 1, "expected 1 precise captured place for `job.settings.kept`");
    let f = fields[0];
    assert_eq!(f.base, job);
    assert_eq!(f.len, 2, "must capture `job.settings.kept` (len 2), not widened `job` (len 0)");
    assert_eq!(f.how, CaptureKind::ByRef);
    assert_eq!(f.proj(&c, 0).map(|(p, _)| p), Some(CaptureProj::Field { variant: 0, field: 0 }));
    assert_eq!(f.proj(&c, 1).map(|(p, _)| p), Some(CaptureProj::Field { variant: 0, field: 0 }));
    assert_eq!(show(&w.fx, c.types.view(), f.stored.expect("place stored type")), "&u8");
    let _ = StructBase::None;
}

/// Non-Copy taken field: `|| NonCopySettings { replaced: 2, ..h.inner }` captures
/// `h.inner.kept` by value (`len == 2`, `ByValue`, `Owned`), leaving `h.other` disjoint.
#[test]
fn fru_closure_captures_only_taken_non_copy_field() {
    let w = fru_world();
    let mut b = Bb::new();
    let h = b.param("h");
    let lh = b.local(h);
    let base = b.e(Expr::Field { base: lh, name: Name::of("inner") });
    let two = b.int(Some(IntSuffix::Uint(UintTy::U8)));
    let fru = b.struct_lit(&["NonCopySettings"], &[("replaced", two)], Some(base));
    let cl = b.closure(&[], fru);
    let st = b.semi(cl);
    let root = b.block(&[st], None);

    let c = check_body(&w.fx, &b, w.non_copy_case, root, Plant::None, InferPlant::None);
    assert_eq!(c.diags.len(), 0, "{:?}", c.diags);

    let fields: Vec<_> = c.env_fields_by::<crate::Places>(cl).collect();
    assert_eq!(fields.len(), 1, "expected 1 precise captured place for `h.inner.kept`");
    let f = fields[0];
    assert_eq!(f.base, h);
    assert_eq!(f.len, 2, "must capture `h.inner.kept` (len 2), not widened `h` (len 0)");
    assert_eq!(f.how, CaptureKind::ByValue);
    assert_eq!(f.proj(&c, 0).map(|(p, _)| p), Some(CaptureProj::Field { variant: 0, field: 0 }));
    assert_eq!(f.proj(&c, 1).map(|(p, _)| p), Some(CaptureProj::Field { variant: 0, field: 0 }));
    assert_eq!(show(&w.fx, c.types.view(), f.stored.expect("place stored type")), "Owned");
}
