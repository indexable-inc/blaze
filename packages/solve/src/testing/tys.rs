//! The tests' term arena: the model of what blaze-ty implements (`Tys`'s contract in tys.rs):
//! hash-consed terms, a union-find of inference variables with an undo log, and unification
//! by an explicit work list.

use blaze_own::Int as _;
use std::collections::HashMap;
use alloc::vec::Vec;

use blaze_own::{Alloc, Vec as OVec};

use crate::error::{Limit, SolveError};
use crate::term::{Children, Def, Flags, List, Markers, Rigid, Ty, TyKind, Var, VarKind, children, is_const, is_region};
use crate::tys::{FnBinder, Relate, Tys};

/// The arena.
pub struct TestTys {
    nodes: Vec<TyKind>,
    flags: Vec<Flags>,
    // Number of enclosing binders required to close the term. A bound
    // variable at depth u32::MAX still needs one more binder than its depth.
    outer: Vec<u64>,
    markers: Vec<Markers>,
    map: HashMap<(TyKind, FnBinder, Option<Def>), Ty>,
    scopes: Vec<Option<Def>>,
    binders: Vec<FnBinder>,
    lists: Vec<Ty>,
    list_map: HashMap<Vec<Ty>, List>,
    /// Per variable: its kind and its value (`Ty::NONE` while unbound).
    vars: Vec<(VarKind, Ty)>,
    /// Variable indices in binding order (the binding log).
    log: Vec<u32>,
    work: Vec<(Ty, Ty)>,
}

/// A snapshot: the binding log's length.
#[derive(Clone, Copy, Debug)]
pub struct Snap(u32);

/// The arena's bound (rule 18).
pub const MAX_NODES: usize = 1 << 24;

impl Default for TestTys {
    fn default() -> Self {
        Self::new()
    }
}

impl TestTys {
    pub fn new() -> TestTys {
        TestTys {
            nodes: Vec::new(),
            flags: Vec::new(),
            outer: Vec::new(),
            markers: Vec::new(),
            map: HashMap::new(),
            binders: Vec::new(),
            scopes: Vec::new(),
            lists: Vec::new(),
            list_map: HashMap::new(),
            vars: Vec::new(),
            log: Vec::new(),
            work: Vec::new(),
        }
    }

    fn intern(&mut self, k: TyKind, binder: FnBinder, scope: Option<Def>) -> Result<Ty, SolveError> {
        if let Some(&t) = self.map.get(&(k, binder, scope)) {
            return Ok(t);
        }
        if self.nodes.len() >= MAX_NODES {
            return Err(SolveError::Limit(Limit::Arena));
        }
        let mut f = Self::own_flags(k);
        let mut outer = 0u64;
        self.each_child(k, |c| {
            f = f.union(self.flags[crate::index(c.0)]);
            outer = outer.max(self.outer[crate::index(c.0)]);
        });
        if let TyKind::Bound(d, _) | TyKind::ReBound(d, _) = k {
            outer = u64::from(d) + 1;
        } else {
            outer = outer.saturating_sub(u64::from(crate::fold::binder_count(k)));
        }
        if outer == 0 {
            f.0 &= !Flags::HAS_BOUND;
        }
        let t = Ty(self.nodes.len().truncate_to::<u32>());
        self.nodes.push(k);
        self.flags.push(f);
        self.outer.push(outer);
        self.markers.push(Markers::default());
        self.binders.push(binder);
        self.scopes.push(scope);
        self.map.insert((k, binder, scope), t);
        Ok(t)
    }

    fn own_flags(k: TyKind) -> Flags {
        let mut f = 0u16;
        match k {
            TyKind::Infer(v) => {
                f |= if v.kind == VarKind::Region { Flags::HAS_RE_INFER } else { Flags::HAS_INFER };
            }
            TyKind::Param(_) | TyKind::ConstParam(_) => f |= Flags::HAS_PARAM,
            TyKind::ReParam(_) => f |= Flags::HAS_FREE_REGION,
            TyKind::Placeholder(..) | TyKind::RePlaceholder(..) => f |= Flags::HAS_PLACEHOLDER,
            TyKind::Alias(r, a, ..) => {
                f |= Flags::HAS_ALIAS;
                if a == crate::term::AliasKind::Opaque {
                    f |= Flags::HAS_OPAQUE;
                }
                if r == Rigid::No {
                    f |= Flags::HAS_NON_RIGID_ALIAS;
                }
            }
            TyKind::Bound(..) | TyKind::ReBound(..) => f |= Flags::HAS_BOUND,
            TyKind::Error => f |= Flags::HAS_ERROR,
            TyKind::Canonical(_) => f |= Flags::HAS_CANONICAL,
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
            | TyKind::Str | TyKind::Never | TyKind::Tuple(_) | TyKind::Record(..) | TyKind::Union(_)
            | TyKind::Ref(..) | TyKind::OutRef(..) | TyKind::RawPtr(..) | TyKind::Array(..)
            | TyKind::Slice(_) | TyKind::Pat(..) | TyKind::Adt(..) | TyKind::Foreign(_)
            | TyKind::FnDef(..) | TyKind::FnPtr(..) | TyKind::Closure(..) | TyKind::Coroutine(..)
            | TyKind::Dynamic(..) | TyKind::ReStatic | TyKind::ReErased | TyKind::ConstValue(..)
            | TyKind::ExTrait(..) | TyKind::ExProj(..) | TyKind::ExAuto(_) => {}
        }
        Flags(f)
    }

    fn each_child(&self, k: TyKind, mut f: impl FnMut(Ty)) {
        match children(k) {
            Children::None => {}
            Children::One(a) => f(a),
            Children::Two(a, b) => {
                f(a);
                f(b);
            }
            Children::List(l) => {
                for i in 0..l.len {
                    f(self.lists[crate::index(l.start + i)]);
                }
            }
            Children::ListThen(l, t) => {
                for i in 0..l.len {
                    f(self.lists[crate::index(l.start + i)]);
                }
                f(t);
            }
        }
    }

    /// The variable `t` is, if it is one.
    fn var_of(&self, t: Ty) -> Option<Var> {
        if let TyKind::Infer(v) = self.nodes[crate::index(t.0)] { Some(v) } else { None }
    }

    fn bind(&mut self, v: Var, t: Ty) {
        self.vars[crate::index(v.index)].1 = t;
        self.log.push(v.index);
    }

    /// Whether the variable `v` occurs in `t` (after resolving).
    fn occurs(&self, v: Var, t: Ty) -> bool {
        let mut stack = alloc::vec![t];
        let mut seen = std::collections::HashSet::new();
        while let Some(x) = stack.pop() {
            let x = self.shallow_resolve(x);
            if self.var_of(x).is_some_and(|w| w.index == v.index) {
                return true;
            }
            if !self.flags[crate::index(x.0)].has(Flags::HAS_INFER | Flags::HAS_RE_INFER) || !seen.insert(x) {
                continue;
            }
            self.each_child(self.nodes[crate::index(x.0)], |c| stack.push(c));
        }
        false
    }

    /// `t` with every bound variable replaced by its value, at every depth (the case runner's
    /// comparison; test terms are a few levels deep, `depth` bounds the walk).
    pub fn resolve(&mut self, t: Ty, depth: u32) -> Result<Ty, SolveError> {
        if depth > 256 {
            return Err(SolveError::Limit(Limit::Walk));
        }
        let t = self.shallow_resolve(t);
        if !self.flags[crate::index(t.0)].has(Flags::HAS_INFER | Flags::HAS_RE_INFER) {
            return Ok(t);
        }
        let k = self.nodes[crate::index(t.0)];
        let sub = |s: &mut TestTys, x: Ty| s.resolve(x, depth + 1);
        let list = |s: &mut TestTys, l: List| -> Result<List, SolveError> {
            let mut v = Vec::new();
            for i in 0..l.len {
                let x = s.lists[crate::index(l.start + i)];
                v.push(s.resolve(x, depth + 1)?);
            }
            s.mk_list(&v)
        };
        let k2 = match k {
            TyKind::Tuple(l) => TyKind::Tuple(list(self, l)?),
            TyKind::Record(s, d, l) => TyKind::Record(s, d, list(self, l)?),
            TyKind::Union(l) => TyKind::Union(list(self, l)?),
            TyKind::Ref(r, x, m) => TyKind::Ref(sub(self, r)?, sub(self, x)?, m),
            TyKind::OutRef(r, x) => TyKind::OutRef(sub(self, r)?, sub(self, x)?),
            TyKind::RawPtr(x, m) => TyKind::RawPtr(sub(self, x)?, m),
            TyKind::Array(x, n) => TyKind::Array(sub(self, x)?, sub(self, n)?),
            TyKind::Slice(x) => TyKind::Slice(sub(self, x)?),
            TyKind::Adt(d, l) => TyKind::Adt(d, list(self, l)?),
            TyKind::FnDef(d, l) => TyKind::FnDef(d, list(self, l)?),
            TyKind::FnPtr(l, h) => TyKind::FnPtr(list(self, l)?, h),
            TyKind::Closure(d, l) => TyKind::Closure(d, list(self, l)?),
            TyKind::Coroutine(d, l) => TyKind::Coroutine(d, list(self, l)?),
            TyKind::Dynamic(l, r) => TyKind::Dynamic(list(self, l)?, sub(self, r)?),
            TyKind::Alias(r, a, d, l) => TyKind::Alias(r, a, d, list(self, l)?),
            TyKind::ExTrait(d, l) => TyKind::ExTrait(d, list(self, l)?),
            TyKind::ExProj(d, l, x) => TyKind::ExProj(d, list(self, l)?, sub(self, x)?),
            TyKind::Pat(base, ranges) => TyKind::Pat(sub(self, base)?, list(self, ranges)?),
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
            | TyKind::Str | TyKind::Never | TyKind::Foreign(_) | TyKind::Param(_) | TyKind::Placeholder(..)
            | TyKind::Bound(..) | TyKind::Canonical(_) | TyKind::Infer(_) | TyKind::Error
            | TyKind::ReStatic | TyKind::ReErased | TyKind::ReParam(_) | TyKind::ReBound(..)
            | TyKind::RePlaceholder(..) | TyKind::ConstValue(..) | TyKind::ConstParam(_) | TyKind::ExAuto(_) => k,
        };
        self.intern(k2, self.fn_binder(t), self.scopes[crate::index(t.0)])
    }
}

fn same_head(a: TyKind, b: TyKind) -> bool {
    use TyKind::{
        Adt, Alias, Array, Bool, Bound, Canonical, Char, Closure, ConstParam, ConstValue,
        Coroutine, Dynamic, Error, ExAuto, ExProj, ExTrait, Float, FnDef, FnPtr, Foreign,
        Infer, Int, Never, OutRef, Param, Pat, Placeholder, RawPtr, ReBound, ReErased,
        ReParam, RePlaceholder, ReStatic, Record, Ref, Slice, Str, Tuple, Uint, Union,
    };
    match (a, b) {
        (Int(x), Int(y)) => x == y,
        (Uint(x), Uint(y)) => x == y,
        (Float(x), Float(y)) => x == y,
        (Tuple(x), Tuple(y)) | (Union(x), Union(y)) => x.len == y.len,
        (Record(s1, _, x), Record(s2, _, y)) => s1 == s2 && x.len == y.len,
        (Ref(_, _, m), Ref(_, _, n)) | (RawPtr(_, m), RawPtr(_, n)) => m == n,
        (Adt(d, _), Adt(e, _))
        | (FnDef(d, _), FnDef(e, _))
        | (Closure(d, _), Closure(e, _))
        | (Coroutine(d, _), Coroutine(e, _))
        | (ExTrait(d, _), ExTrait(e, _))
        | (ExProj(d, _, _), ExProj(e, _, _)) => d == e,
        (Foreign(d), Foreign(e)) | (ExAuto(d), ExAuto(e)) => d == e,
        (Alias(_, k, d, _), Alias(_, l, e, _)) => k == l && d == e,
        (FnPtr(x, h), FnPtr(y, i)) => x.len == y.len && h == i,
        (Dynamic(x, _), Dynamic(y, _)) => x.len == y.len,
        (Array(..), Array(..)) | (Slice(_), Slice(_)) | (OutRef(..), OutRef(..)) | (Pat(..), Pat(..)) => true,
        (Param(i), Param(j)) | (ConstParam(i), ConstParam(j)) => i == j,
        (Placeholder(u, i), Placeholder(v, j))
        | (Bound(u, i), Bound(v, j))
        | (RePlaceholder(u, i), RePlaceholder(v, j))
        | (ReBound(u, i), ReBound(v, j)) => u == v && i == j,
        (ConstValue(a, x), ConstValue(b, y)) => a == b && x == y,
        (Canonical(i), Canonical(j)) => i == j,
        (Bool | Char | Str | Never | Error | ReStatic | ReErased | ReParam(_) | Infer(_), _) => a == b,
        (Int(_) | Uint(_) | Float(_) | Tuple(_) | Record(..) | Union(_) | Ref(..) | OutRef(..)
        | RawPtr(..) | Array(..) | Slice(_) | Pat(..) | Adt(..) | Foreign(_) | FnDef(..) | FnPtr(..)
        | Closure(..) | Coroutine(..) | Dynamic(..) | Alias(..) | Param(_) | Placeholder(..)
        | Bound(..) | Canonical(_) | ReBound(..) | RePlaceholder(..) | ConstValue(..)
        | ConstParam(_) | ExTrait(..) | ExProj(..) | ExAuto(_), _) => false,
    }
}

impl Tys for TestTys {
    type Snapshot = Snap;

    fn kind(&self, t: Ty) -> TyKind {
        self.nodes[crate::index(t.0)]
    }

    fn flags(&self, t: Ty) -> Flags {
        self.flags[crate::index(t.0)]
    }

    fn markers(&self, t: Ty) -> Markers {
        self.markers[crate::index(t.0)]
    }

    fn set_markers(&mut self, t: Ty, m: Markers) {
        self.markers[crate::index(t.0)] = m;
    }

    fn list_get(&self, l: List, i: u32) -> Ty {
        self.lists[crate::index(l.start + i)]
    }

    fn mk(&mut self, k: TyKind) -> Result<Ty, SolveError> {
        self.intern(k, FnBinder::default(), None)
    }

    fn region_param(&self, t: Ty, index: u32) -> (Option<Def>, u32) {
        (self.scopes[crate::index(t.0)], index)
    }

    fn mk_region_param(&mut self, scope: Option<Def>, index: u32) -> Result<Ty, SolveError> {
        self.intern(TyKind::ReParam(index), FnBinder::default(), scope)
    }

    fn fn_binder(&self, ptr: Ty) -> FnBinder {
        self.binders[crate::index(ptr.0)]
    }

    fn mk_fn_ptr(&mut self, io: List, h: crate::term::FnPtrHeader, binder: FnBinder) -> Result<Ty, SolveError> {
        if binder.bound_vars > 0x7ff || binder.effects.is_some_and(|bits| bits > 0x3ff) {
            return Err(SolveError::Limit(Limit::Arena));
        }
        self.intern(TyKind::FnPtr(io, h), binder, None)
    }

    fn mk_list(&mut self, items: &[Ty]) -> Result<List, SolveError> {
        if items.is_empty() {
            return Ok(List::EMPTY);
        }
        if let Some(&l) = self.list_map.get(items) {
            return Ok(l);
        }
        if items.len() > MAX_NODES - self.lists.len() {
            return Err(SolveError::Limit(Limit::Arena));
        }
        let l = List { start: self.lists.len().truncate_to::<u32>(), len: items.len().truncate_to::<u32>() };
        self.lists.extend_from_slice(items);
        self.list_map.insert(items.to_vec(), l);
        Ok(l)
    }

    fn fresh(&mut self, kind: VarKind) -> Result<Ty, SolveError> {
        let index = self.vars.len().truncate_to::<u32>();
        self.vars.push((kind, Ty::NONE));
        self.mk(TyKind::Infer(Var { kind, index }))
    }

    fn shallow_resolve(&self, mut t: Ty) -> Ty {
        // Unification binds resolved roots only, so every edge leads to a
        // strictly later binding or an unbound root. Never return an intermediate slot.
        while let Some(v) = self.var_of(t) {
            let val = self.vars[crate::index(v.index)].1;
            if val == Ty::NONE {
                return t;
            }
            t = val;
        }
        t
    }

    fn unify(&mut self, a: Ty, b: Ty, how: Relate, deferred: &mut OVec<(Ty, Ty), Alloc<'_>>) -> Result<bool, SolveError> {
        let log0 = self.log.len();
        let def0 = deferred.len();
        let base = self.work.len();
        self.work.push((a, b));
        let mut steps = 0usize;
        let fail = |s: &mut TestTys, deferred: &mut OVec<(Ty, Ty), Alloc<'_>>| {
            for &v in s.log[log0..].iter() {
                s.vars[crate::index(v)].1 = Ty::NONE;
            }
            s.log.truncate(log0);
            s.work.truncate(base);
            deferred.truncate(def0);
        };
        while self.work.len() > base {
            steps += 1;
            if steps > 1 << 22 {
                fail(self, deferred);
                return Err(SolveError::Limit(Limit::Walk));
            }
            let Some((x, y)) = self.work.pop() else { break };
            let x = self.shallow_resolve(x);
            let y = self.shallow_resolve(y);
            if x == y {
                continue;
            }
            let (kx, ky) = (self.nodes[crate::index(x.0)], self.nodes[crate::index(y.0)]);
            // Check sorts before deferring aliases or binding a general type slot.
            // Error remains a recovery term of every sort.
            if kx != TyKind::Error && ky != TyKind::Error
                && (is_region(kx) != is_region(ky) || is_const(kx) != is_const(ky))
            {
                fail(self, deferred);
                return Ok(false);
            }
            if is_region(kx) || is_region(ky) {
                if matches!(kx, TyKind::ReErased | TyKind::Error) || matches!(ky, TyKind::ReErased | TyKind::Error) {
                    continue;
                }
                // Bound regions compare by depth and slot and cannot escape into a free variable.
                if matches!(kx, TyKind::ReBound(..)) || matches!(ky, TyKind::ReBound(..)) {
                    fail(self, deferred);
                    return Ok(false);
                }
                let rigid = |k| matches!(k, TyKind::RePlaceholder(..) | TyKind::ReStatic | TyKind::ReParam(_));
                let slot = |k| matches!(k, TyKind::Infer(Var { kind: VarKind::Region, .. }));
                if rigid(kx) && rigid(ky) {
                    fail(self, deferred);
                    return Ok(false);
                }
                if let TyKind::Infer(v) = kx {
                    if v.kind == VarKind::Region && (rigid(ky) || slot(ky)) {
                        self.bind(v, y);
                    }
                } else if let TyKind::Infer(v) = ky {
                    if v.kind == VarKind::Region && rigid(kx) {
                        self.bind(v, x);
                    }
                }
                continue;
            }
            // `Error` relates to anything, but a variable still binds to it.
            let var = matches!(kx, TyKind::Infer(_)) || matches!(ky, TyKind::Infer(_));
            if !var && (matches!(kx, TyKind::Error) || matches!(ky, TyKind::Error)) {
                continue;
            }
            // A binding or deferred goal leaves the current binder. Its
            // terms must be closed even when the bound slot is nested.
            let left_alias = matches!(kx, TyKind::Alias(Rigid::No, ..));
            let lazy = how == Relate::Lazy && (left_alias || matches!(ky, TyKind::Alias(Rigid::No, ..)));
            if (var || lazy) && (self.flags(x).has(Flags::HAS_BOUND) || self.flags(y).has(Flags::HAS_BOUND)) {
                fail(self, deferred);
                return Ok(false);
            }
            if lazy {
                deferred.push(if left_alias { (x, y) } else { (y, x) });
                continue;
            }
            match (self.var_of(x), self.var_of(y)) {
                (Some(v), Some(w)) => {
                    // An integer or float variable keeps its kind: bind the other to it.
                    let (from, to) = if v.kind == w.kind || v.kind == VarKind::Ty {
                        (v, y)
                    } else if w.kind == VarKind::Ty {
                        (w, x)
                    } else {
                        fail(self, deferred);
                        return Ok(false);
                    };
                    self.bind(from, to);
                }
                (Some(v), None) | (None, Some(v)) => {
                    let (other, k) = if matches!(kx, TyKind::Infer(_)) { (y, ky) } else { (x, kx) };
                    let ok = match v.kind {
                        VarKind::Ty => !self.occurs(v, other),
                        VarKind::Int => matches!(k, TyKind::Int(_) | TyKind::Uint(_)),
                        VarKind::Float => matches!(k, TyKind::Float(_)),
                        VarKind::Const => !self.occurs(v, other),
                        VarKind::Region => true,
                    };
                    if !ok {
                        fail(self, deferred);
                        return Ok(false);
                    }
                    self.bind(v, other);
                }
                (None, None) => {
                    if !same_head(kx, ky) || self.fn_binder(x) != self.fn_binder(y) {
                        fail(self, deferred);
                        return Ok(false);
                    }
                    let mut xs = Vec::new();
                    self.each_child(kx, |c| xs.push(c));
                    let mut ys = Vec::new();
                    self.each_child(ky, |c| ys.push(c));
                    if xs.len() != ys.len() {
                        fail(self, deferred);
                        return Ok(false);
                    }
                    for (p, q) in xs.into_iter().zip(ys).rev() {
                        self.work.push((p, q));
                    }
                }
            }
        }
        Ok(true)
    }

    fn snapshot(&mut self) -> Snap {
        Snap(self.log.len().truncate_to::<u32>())
    }

    fn rollback_to(&mut self, s: Snap) {
        let n = crate::index(s.0);
        while self.log.len() > n {
            let Some(v) = self.log.pop() else { break };
            self.vars[crate::index(v)].1 = Ty::NONE;
        }
    }

    fn commit(&mut self, _s: Snap) {}

    fn bindings_len(&self) -> u32 {
        self.log.len().truncate_to::<u32>()
    }

    fn binding(&self, i: u32) -> u32 {
        self.log[crate::index(i)]
    }

    fn var_count(&self) -> u32 {
        self.vars.len().truncate_to::<u32>()
    }
}

#[cfg(test)]
#[test]
fn binder_local_terms_cannot_escape_via_bindings_or_deferred_aliases() -> Result<(), SolveError> {
    use crate::term::{AliasKind, FnPtrHeader, Mutbl};
    let mut t = TestTys::new();
    let var = t.fresh(VarKind::Ty)?;
    let r = t.mk(TyKind::ReBound(0, 0))?;
    let ty = t.mk(TyKind::Bool)?;
    let open = t.mk(TyKind::Ref(r, ty, Mutbl::Not))?;
    let mut ptr = |arg| {
        let io = t.mk_list(&[arg, ty])?;
        t.mk_fn_ptr(io, FnPtrHeader::RUST, FnBinder { bound_vars: 1, effects: None })
    };
    let left = ptr(var)?;
    let right = ptr(open)?;
    let mut deferred = OVec::new_in(blaze_own::testing::heap().alloc());
    assert!(!t.unify(left, right, Relate::Structural, &mut deferred)?);
    assert_eq!(t.shallow_resolve(var), var);
    let alias = t.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, Def(1), List::EMPTY))?;
    assert!(!t.unify(alias, open, Relate::Lazy, &mut deferred)?);
    assert!(deferred.is_empty());
    assert!(t.unify(var, right, Relate::Structural, &mut deferred)?);
    Ok(())
}

#[cfg(test)]
#[test]
fn pattern_under_out_ref_unifies_and_resolves_structurally() -> Result<(), SolveError> {
    let mut t = TestTys::new();
    let region = t.mk(TyKind::ReErased)?;
    let var = t.fresh(VarKind::Ty)?;
    let concrete = t.mk(TyKind::Bool)?;
    let mut wrap = |base| {
        let pat = t.mk(TyKind::Pat(base, List::EMPTY))?;
        t.mk(TyKind::OutRef(region, pat))
    };
    let lhs = wrap(var)?;
    let rhs = wrap(concrete)?;
    let mut deferred = OVec::new_in(blaze_own::testing::heap().alloc());
    assert!(t.unify(lhs, rhs, Relate::Structural, &mut deferred)?);
    assert_eq!(t.resolve(lhs, 0)?, rhs);
    Ok(())
}

#[cfg(test)]
#[test]
fn sort_mismatch_rolls_back_before_defer_or_bind() -> Result<(), SolveError> {
    use crate::term::{AliasKind, Def, ValTy};
    let mut t = TestTys::new();
    let ty = t.fresh(VarKind::Ty)?;
    let n = t.fresh(VarKind::Const)?;
    let r = t.fresh(VarKind::Region)?;
    let bool_ty = t.mk(TyKind::Bool)?;
    let len = t.mk(TyKind::ConstValue(ValTy::USIZE, 4))?;
    let alias = t.mk(TyKind::Alias(Rigid::No, AliasKind::Const, Def(1), List::EMPTY))?;
    let region = t.mk(TyKind::ReErased)?;
    let error = t.mk(TyKind::Error)?;
    let mut deferred = OVec::new_in(blaze_own::testing::heap().alloc());
    for (a, b) in [(ty, n), (ty, alias), (ty, len), (bool_ty, n), (r, ty), (r, n), (region, bool_ty)] {
        assert!(!t.unify(a, b, Relate::Lazy, &mut deferred)?);
        assert!(!t.unify(b, a, Relate::Structural, &mut deferred)?);
    }
    let lhs = t.mk(TyKind::Array(ty, n))?;
    let malformed = t.mk(TyKind::Array(bool_ty, bool_ty))?;
    assert!(!t.unify(lhs, malformed, Relate::Structural, &mut deferred)?);
    assert_eq!(t.bindings_len(), 0);
    assert!(deferred.is_empty());
    assert!(t.unify(error, len, Relate::Structural, &mut deferred)?);
    assert!(t.unify(alias, n, Relate::Lazy, &mut deferred)?);
    assert_eq!(deferred.len(), 1);
    let rhs = t.mk(TyKind::Array(bool_ty, len))?;
    assert!(t.unify(lhs, rhs, Relate::Structural, &mut deferred)?);
    assert_eq!(t.resolve(lhs, 0)?, rhs);
    Ok(())
}
