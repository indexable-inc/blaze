//! The tests' world: the declarations of a case (the prelude's, its file's and its own),
//! lowered into one portable table and the records `Facts` answers with, and the lowering of a
//! case's goals into the arena.

use blaze_own::Int as _;
use alloc::collections::BTreeMap;
use std::collections::{HashMap, HashSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use blaze_own::{DropWith, cap, replace_linear};

use super::parse::{BoundA, CaseError, DeclA, Lt, ParamA, Parsed, PredA, TyA};
use crate::assembly::Clause;
use crate::error::SolveError;
use crate::facts::{
    AdtDef, AdtFlags, AssocDef, AssocKind, AssocTy, Facts, Fetch, FnSigDef, ImplAssoc, ImplFlags, ImplHeader, ImplPolarity, ImplSet,
    Missing, OpaqueDef, Portable, Seal, TraitDef, TraitFlags,
};
use crate::prefilter::{self, Columns};
use crate::term::{AliasKind, Def, Lang, List, Polarity, Pred, Rigid, Shape, Ty, TyKind, VarKind};
use crate::tys::Tys;

use super::tys::TestTys;

fn fnv(s: &str, seed: u64) -> u64 {
    let h = blaze_hash::Fnv1a64::from_state(blaze_hash::fnv::FNV64_OFFSET ^ seed).str(s).get();
    h ^ (h >> 31)
}

/// A definition's key from its kind and name: equal names give equal keys in every run.
pub fn def_of(kind: &str, name: &str) -> Def {
    let s = format!("{kind}:{name}");
    Def((u128::from(fnv(&s, 1)) << 64) | u128::from(fnv(&s, 2)))
}

fn lang_of(name: &str) -> Option<Lang> {
    Some(match name {
        "sized" => Lang::Sized,
        "meta_sized" => Lang::MetaSized,
        "pointee_sized" => Lang::PointeeSized,
        "copy" => Lang::Copy,
        "clone" => Lang::Clone,
        "send" => Lang::Send,
        "sync" => Lang::Sync,
        "unpin" => Lang::Unpin,
        "fn" => Lang::Fn,
        "fn_mut" => Lang::FnMut,
        "fn_once" => Lang::FnOnce,
        "fn_once_output" => Lang::FnOnceOutput,
        "fn_ptr_trait" => Lang::FnPtrTrait,
        "tuple" => Lang::Tuple,
        "pointee" => Lang::Pointee,
        "metadata" => Lang::Metadata,
        "dyn_metadata" => Lang::DynMetadata,
        "discriminant_kind" => Lang::DiscriminantKind,
        "discriminant" => Lang::Discriminant,
        "destruct" => Lang::Destruct,
        "drop" => Lang::Drop,
        "unsize" => Lang::Unsize,
        "from" => Lang::From,
        "coerce_unsized" => Lang::CoerceUnsized,
        "dispatch_from_dyn" => Lang::DispatchFromDyn,
        "phantom_data" => Lang::PhantomData,
        "owned_box" => Lang::OwnedBox,
        "manually_drop" => Lang::ManuallyDrop,
        "future_trait" => Lang::Future,
        "future_output" => Lang::FutureOutput,
        "async_fn" => Lang::AsyncFn,
        "async_fn_mut" => Lang::AsyncFnMut,
        "async_fn_once" => Lang::AsyncFnOnce,
        "async_fn_once_output" => Lang::AsyncFnOnceOutput,
        "call_once_future" => Lang::CallOnceFuture,
        "call_ref_future" => Lang::CallRefFuture,
        "blaze_enum" => Lang::Enum,
        "blaze_unit_enum" => Lang::UnitEnum,
        "try_as_dyn" => Lang::TryAsDyn,
        "eq" => Lang::PartialEq,
        "blaze_eq" => Lang::Eq,
        "blaze_hash" => Lang::Hash,
        "blaze_debug" => Lang::Debug,
        _ => return None,
    })
}

/// Where lowered terms go: the world's portable table, or a case's arena.
pub trait Sink {
    fn node(&mut self, k: TyKind) -> Result<Ty, SolveError>;
    fn list(&mut self, xs: &[Ty]) -> Result<List, SolveError>;
    fn kind_of(&self, t: Ty) -> TyKind;
    /// The variable named `name` (made on first use), or `None` where variables are not allowed.
    fn var(&mut self, name: &str, kind: VarKind) -> Result<Option<Ty>, SolveError>;
}

/// The portable table: hash-consed nodes and lists every record's terms index.
#[derive(Default)]
pub struct Table {
    pub nodes: Vec<TyKind>,
    map: HashMap<TyKind, Ty>,
    pub lists: Vec<Ty>,
    list_map: HashMap<Vec<Ty>, List>,
}

impl Sink for Table {
    fn node(&mut self, k: TyKind) -> Result<Ty, SolveError> {
        if let Some(&t) = self.map.get(&k) {
            return Ok(t);
        }
        let t = Ty(self.nodes.len().truncate_to::<u32>());
        self.nodes.push(k);
        self.map.insert(k, t);
        Ok(t)
    }

    fn list(&mut self, xs: &[Ty]) -> Result<List, SolveError> {
        if xs.is_empty() {
            return Ok(List::EMPTY);
        }
        if let Some(&l) = self.list_map.get(xs) {
            return Ok(l);
        }
        let l = List { start: self.lists.len().truncate_to::<u32>(), len: xs.len().truncate_to::<u32>() };
        self.lists.extend_from_slice(xs);
        self.list_map.insert(xs.to_vec(), l);
        Ok(l)
    }

    fn kind_of(&self, t: Ty) -> TyKind {
        self.nodes[crate::index(t.0)]
    }

    fn var(&mut self, _: &str, _: VarKind) -> Result<Option<Ty>, SolveError> {
        Ok(None)
    }
}

/// A case's arena with its named variables.
pub struct Arena<'x, T: Tys = TestTys> {
    pub tys: &'x mut T,
    pub vars: &'x mut HashMap<String, Ty>,
}

impl<T: Tys> Sink for Arena<'_, T> {
    fn node(&mut self, k: TyKind) -> Result<Ty, SolveError> {
        self.tys.mk(k)
    }

    fn list(&mut self, xs: &[Ty]) -> Result<List, SolveError> {
        self.tys.mk_list(xs)
    }

    fn kind_of(&self, t: Ty) -> TyKind {
        self.tys.kind(t)
    }

    fn var(&mut self, name: &str, kind: VarKind) -> Result<Option<Ty>, SolveError> {
        if let Some(&t) = self.vars.get(name) {
            return Ok(Some(t));
        }
        let t = self.tys.fresh(kind)?;
        self.vars.insert(name.to_string(), t);
        Ok(Some(t))
    }
}

/// A trait's name entry.
#[derive(Clone, Debug)]
struct TraitName {
    def: Def,
    generics: u32,
    auto: bool,
    supers: Vec<String>,
}

/// The names in scope of a case's declarations.
#[derive(Default)]
pub struct Names {
    /// Lifetime slots are independent of type and const parameters. The case
    /// language introduces a named lifetime at its first use in a declaration.
    regions: core::cell::RefCell<HashMap<String, u32>>,
    traits: HashMap<String, TraitName>,
    assoc: HashMap<(Def, String), (Def, AssocKind)>,
    adts: HashMap<String, Def>,
    foreign: HashMap<String, Def>,
    fns: HashMap<String, Def>,
    opaques: HashMap<String, Def>,
    pub impls: HashMap<String, Def>,
}

/// What names a term's parameters and bound variables resolve to.
#[derive(Clone, Copy)]
pub struct Scope<'s> {
    pub params: &'s [String],
    pub bound: &'s [String],
}

/// Share the parameter index across all terms and nested binders in a scope.
#[derive(Clone, Copy)]
pub(super) struct ScopeLookup<'s> {
    pub params: &'s HashMap<&'s str, usize>,
    pub bound: Option<&'s HashMap<&'s str, usize>>,
}

pub(super) fn name_indices(names: &[String]) -> HashMap<&str, usize> {
    let mut indices = HashMap::with_capacity(names.len());
    for (i, name) in names.iter().enumerate() {
        indices.entry(name.as_str()).or_insert(i);
    }
    indices
}

fn err(line: u32, what: impl Into<String>) -> CaseError {
    CaseError { line, what: what.into() }
}

fn solve_err(line: u32, e: SolveError) -> CaseError {
    err(line, format!("{e}"))
}

impl Names {
    fn trait_(&self, line: u32, n: &str) -> Parsed<&TraitName> {
        self.traits.get(n).ok_or_else(|| err(line, format!("no trait `{n}`")))
    }

    /// The associated item `name` of `trait_` or of one of its supertraits (by name).
    fn item(&self, line: u32, trait_: &str, name: &str) -> Parsed<(Def, AssocKind, u32)> {
        let mut work = alloc::vec![trait_.to_string()];
        let mut seen = HashSet::new();
        while let Some(t) = work.pop() {
            if !seen.insert(t.clone()) {
                continue;
            }
            let tn = self.trait_(line, &t)?;
            if let Some(&(d, k)) = self.assoc.get(&(tn.def, name.to_string())) {
                return Ok((d, k, tn.generics));
            }
            work.extend(tn.supers.iter().cloned());
        }
        Err(err(line, format!("no item `{name}` in `{trait_}` or its supertraits")))
    }

    pub(super) fn ty<'a, S: Sink>(&self, s: &mut S, sc: ScopeLookup<'_>, line: u32, t: &'a TyA) -> Parsed<Ty> {
        enum Work<'a> {
            Eval(&'a TyA),
            EvalConstVar(&'a str),
            Tuple(usize),
            Ref(&'a Lt, crate::term::Mutbl),
            Ptr(crate::term::Mutbl),
            Slice,
            Array,
            Adt(Def, usize),
            FnPtr(usize),
            FnDef(Def, usize),
            Closure { n: u64, ups_tuple_len: Option<usize> },
            Dyn { bounds: &'a [BoundA], lt: &'a Lt },
            Proj { item: Def, kind: AssocKind, generics: u32, total_args: usize, own_len: usize, rigid: bool },
            Opaque(Def, bool, usize),
        }
        let e = |x: SolveError| solve_err(line, x);
        let mut work: [Option<Work<'a>>; 256] = [const { None }; 256];
        let mut wp = 0usize;
        let mut vals = [Ty::NONE; 256];
        let mut vp = 0usize;
        let push_w = |work: &mut [Option<Work<'a>>; 256], wp: &mut usize, w: Work<'a>| -> Parsed<()> {
            let Some(slot) = work.get_mut(*wp) else {
                return Err(err(line, "type lowering stack overflow"));
            };
            *slot = Some(w);
            *wp += 1;
            Ok(())
        };
        let push_v = |vals: &mut [Ty; 256], vp: &mut usize, v: Ty| -> Parsed<()> {
            let Some(slot) = vals.get_mut(*vp) else {
                return Err(err(line, "type lowering value stack overflow"));
            };
            *slot = v;
            *vp += 1;
            Ok(())
        };
        let pop_v = |vals: &[Ty; 256], vp: &mut usize| -> Parsed<Ty> {
            *vp = vp.checked_sub(1).ok_or_else(|| err(line, "type lowering value stack underflow"))?;
            vals.get(*vp).copied().ok_or_else(|| err(line, "type lowering value stack out of bounds"))
        };
        fn slice_v(line: u32, vals: &[Ty; 256], start: usize, len: usize) -> Parsed<&[Ty]> {
            let end = start.checked_add(len).ok_or_else(|| err(line, "type lowering slice overflow"))?;
            vals.get(start..end).ok_or_else(|| err(line, "type lowering slice out of bounds"))
        }
        push_w(&mut work, &mut wp, Work::Eval(t))?;
        while wp > 0 {
            wp -= 1;
            let Some(item) = work.get_mut(wp).and_then(Option::take) else { break };
            match item {
                Work::EvalConstVar(v) => {
                    let ty = s
                        .var(v, VarKind::Const)
                        .map_err(e)?
                        .ok_or_else(|| err(line, "a variable outside a case"))?;
                    push_v(&mut vals, &mut vp, ty)?;
                }
                Work::Eval(node) => match node {
                    TyA::Bool => push_v(&mut vals, &mut vp, s.node(TyKind::Bool).map_err(e)?)?,
                    TyA::Char => push_v(&mut vals, &mut vp, s.node(TyKind::Char).map_err(e)?)?,
                    TyA::Int(i) => push_v(&mut vals, &mut vp, s.node(TyKind::Int(*i)).map_err(e)?)?,
                    TyA::Uint(u) => push_v(&mut vals, &mut vp, s.node(TyKind::Uint(*u)).map_err(e)?)?,
                    TyA::Float(f) => push_v(&mut vals, &mut vp, s.node(TyKind::Float(*f)).map_err(e)?)?,
                    TyA::Str => push_v(&mut vals, &mut vp, s.node(TyKind::Str).map_err(e)?)?,
                    TyA::Never => push_v(&mut vals, &mut vp, s.node(TyKind::Never).map_err(e)?)?,
                    TyA::Error => push_v(&mut vals, &mut vp, s.node(TyKind::Error).map_err(e)?)?,
                    TyA::Const(n) | TyA::Kind(n) => {
                        push_v(&mut vals, &mut vp, s.node(TyKind::ConstValue(crate::term::ValTy::USIZE, u128::from(*n))).map_err(e)?)?;
                    }
                    TyA::Placeholder(i) => push_v(&mut vals, &mut vp, s.node(TyKind::Placeholder(1, *i)).map_err(e)?)?,
                    TyA::Region(lt) => push_v(&mut vals, &mut vp, self.region(s, line, lt)?)?,
                    TyA::Tuple(xs) => {
                        push_w(&mut work, &mut wp, Work::Tuple(xs.len()))?;
                        for x in xs.iter().rev() {
                            push_w(&mut work, &mut wp, Work::Eval(x))?;
                        }
                    }
                    TyA::Ref(lt, x, m) => {
                        push_w(&mut work, &mut wp, Work::Ref(lt, *m))?;
                        push_w(&mut work, &mut wp, Work::Eval(x))?;
                    }
                    TyA::Ptr(x, m) => {
                        push_w(&mut work, &mut wp, Work::Ptr(*m))?;
                        push_w(&mut work, &mut wp, Work::Eval(x))?;
                    }
                    TyA::Slice(x) => {
                        push_w(&mut work, &mut wp, Work::Slice)?;
                        push_w(&mut work, &mut wp, Work::Eval(x))?;
                    }
                    TyA::Array(x, n) => {
                        push_w(&mut work, &mut wp, Work::Array)?;
                        push_w(&mut work, &mut wp, Work::Eval(n))?;
                        push_w(&mut work, &mut wp, Work::Eval(x))?;
                    }
                    TyA::Path(name, args) => {
                        if args.is_empty() {
                            if let Some(&i) = sc.bound.and_then(|bound| bound.get(name.as_str())) {
                                let idx = u32::try_from(i).map_err(|cause| err(line, format!("bound index overflow: {i}: {cause}")))?;
                                push_v(&mut vals, &mut vp, s.node(TyKind::Bound(0, idx)).map_err(e)?)?;
                                continue;
                            }
                            if let Some(&i) = sc.params.get(name.as_str()) {
                                let idx = u32::try_from(i).map_err(|cause| err(line, format!("param index overflow: {i}: {cause}")))?;
                                push_v(&mut vals, &mut vp, s.node(TyKind::Param(idx)).map_err(e)?)?;
                                continue;
                            }
                        }
                        if let Some(&d) = self.adts.get(name) {
                            push_w(&mut work, &mut wp, Work::Adt(d, args.len()))?;
                            for a in args.iter().rev() {
                                push_w(&mut work, &mut wp, Work::Eval(a))?;
                            }
                        } else if let Some(&d) = self.foreign.get(name) {
                            push_v(&mut vals, &mut vp, s.node(TyKind::Foreign(d)).map_err(e)?)?;
                        } else {
                            return Err(err(line, format!("no type `{name}`")));
                        }
                    }
                    TyA::FnPtr(ins, out) => {
                        push_w(&mut work, &mut wp, Work::FnPtr(ins.len() + 1))?;
                        push_w(&mut work, &mut wp, Work::Eval(out))?;
                        for x in ins.iter().rev() {
                            push_w(&mut work, &mut wp, Work::Eval(x))?;
                        }
                    }
                    TyA::FnItem(name, args) => {
                        let d = *self.fns.get(name).ok_or_else(|| err(line, format!("no fn `{name}`")))?;
                        push_w(&mut work, &mut wp, Work::FnDef(d, args.len()))?;
                        for a in args.iter().rev() {
                            push_w(&mut work, &mut wp, Work::Eval(a))?;
                        }
                    }
                    TyA::Closure(n, kind, sig, ups) => {
                        if let TyA::Tuple(xs) = &**ups {
                            push_w(&mut work, &mut wp, Work::Closure { n: *n, ups_tuple_len: Some(xs.len()) })?;
                            for x in xs.iter().rev() {
                                push_w(&mut work, &mut wp, Work::Eval(x))?;
                            }
                        } else {
                            push_w(&mut work, &mut wp, Work::Closure { n: *n, ups_tuple_len: None })?;
                            push_w(&mut work, &mut wp, Work::Eval(ups))?;
                        }
                        push_w(&mut work, &mut wp, Work::Eval(sig))?;
                        let kind = if let TyA::Var(v) = &**kind { Work::EvalConstVar(v) } else { Work::Eval(kind) };
                        push_w(&mut work, &mut wp, kind)?;
                    }
                    TyA::Dyn(bounds, lt) => {
                        push_w(&mut work, &mut wp, Work::Dyn { bounds, lt })?;
                        for b in bounds.iter().rev() {
                            if !b.assoc_bounds.is_empty() {
                                return Err(err(line, "an associated item constraint with bounds in a `dyn` type"));
                            }
                            let tn = self.trait_(line, &b.trait_)?;
                            if tn.auto {
                                continue;
                            }
                            for (_, v) in b.assoc.iter().rev() {
                                push_w(&mut work, &mut wp, Work::Eval(v))?;
                            }
                            for a in b.args.iter().rev() {
                                push_w(&mut work, &mut wp, Work::Eval(a))?;
                            }
                        }
                    }
                    TyA::Proj { self_ty, trait_, args, name, own, rigid } => {
                        let (item, kind, generics) = self.item(line, trait_, name)?;
                        push_w(
                            &mut work,
                            &mut wp,
                            Work::Proj { item, kind, generics, total_args: 1 + args.len(), own_len: own.len(), rigid: *rigid },
                        )?;
                        for a in own.iter().rev() {
                            push_w(&mut work, &mut wp, Work::Eval(a))?;
                        }
                        for a in args.iter().rev() {
                            push_w(&mut work, &mut wp, Work::Eval(a))?;
                        }
                        push_w(&mut work, &mut wp, Work::Eval(self_ty))?;
                    }
                    TyA::Opaque(name, args, rigid) => {
                        let d = *self.opaques.get(name).ok_or_else(|| err(line, format!("no opaque `{name}`")))?;
                        push_w(&mut work, &mut wp, Work::Opaque(d, *rigid, args.len()))?;
                        for a in args.iter().rev() {
                            push_w(&mut work, &mut wp, Work::Eval(a))?;
                        }
                    }
                    TyA::Var(name) => {
                        let kind = match name.as_bytes() {
                            [b'i', rest @ ..] if !rest.is_empty() && rest.iter().all(u8::is_ascii_digit) => VarKind::Int,
                            [b'f', rest @ ..] if !rest.is_empty() && rest.iter().all(u8::is_ascii_digit) => VarKind::Float,
                            _ => VarKind::Ty,
                        };
                        let ty = s
                            .var(name, kind)
                            .map_err(e)?
                            .ok_or_else(|| err(line, format!("variable ?{name} outside a case")))?;
                        push_v(&mut vals, &mut vp, ty)?;
                    }
                },
                Work::Tuple(n) => {
                    vp = vp.saturating_sub(n);
                    let l = s.list(slice_v(line, &vals, vp, n)?).map_err(e)?;
                    push_v(&mut vals, &mut vp, s.node(TyKind::Tuple(l)).map_err(e)?)?;
                }
                Work::Ref(lt, m) => {
                    let x = pop_v(&vals, &mut vp)?;
                    let r = self.region(s, line, lt)?;
                    push_v(&mut vals, &mut vp, s.node(TyKind::Ref(r, x, m)).map_err(e)?)?;
                }
                Work::Ptr(m) => {
                    let x = pop_v(&vals, &mut vp)?;
                    push_v(&mut vals, &mut vp, s.node(TyKind::RawPtr(x, m)).map_err(e)?)?;
                }
                Work::Slice => {
                    let x = pop_v(&vals, &mut vp)?;
                    push_v(&mut vals, &mut vp, s.node(TyKind::Slice(x)).map_err(e)?)?;
                }
                Work::Array => {
                    let n = pop_v(&vals, &mut vp)?;
                    let x = pop_v(&vals, &mut vp)?;
                    push_v(&mut vals, &mut vp, s.node(TyKind::Array(x, n)).map_err(e)?)?;
                }
                Work::Adt(d, n) => {
                    vp = vp.saturating_sub(n);
                    let l = s.list(slice_v(line, &vals, vp, n)?).map_err(e)?;
                    push_v(&mut vals, &mut vp, s.node(TyKind::Adt(d, l)).map_err(e)?)?;
                }
                Work::FnPtr(n) => {
                    vp = vp.saturating_sub(n);
                    let l = s.list(slice_v(line, &vals, vp, n)?).map_err(e)?;
                    push_v(&mut vals, &mut vp, s.node(TyKind::FnPtr(l, crate::term::FnPtrHeader::RUST)).map_err(e)?)?;
                }
                Work::FnDef(d, n) => {
                    vp = vp.saturating_sub(n);
                    let l = s.list(slice_v(line, &vals, vp, n)?).map_err(e)?;
                    push_v(&mut vals, &mut vp, s.node(TyKind::FnDef(d, l)).map_err(e)?)?;
                }
                Work::Closure { n, ups_tuple_len } => {
                    let ups = match ups_tuple_len {
                        Some(ulen) => {
                            vp = vp.saturating_sub(ulen);
                            let l = s.list(slice_v(line, &vals, vp, ulen)?).map_err(e)?;
                            s.node(TyKind::Tuple(l)).map_err(e)?
                        }
                        None => {
                            let one = pop_v(&vals, &mut vp)?;
                            let l = s.list(&[one]).map_err(e)?;
                            s.node(TyKind::Tuple(l)).map_err(e)?
                        }
                    };
                    let sig = pop_v(&vals, &mut vp)?;
                    let k = pop_v(&vals, &mut vp)?;
                    let l = s.list(&[k, sig, ups]).map_err(e)?;
                    push_v(&mut vals, &mut vp, s.node(TyKind::Closure(def_of("closure", &n.to_string()), l)).map_err(e)?)?;
                }
                Work::Dyn { bounds, lt } => {
                    let mut total = 0usize;
                    for b in bounds {
                        let tn = self.trait_(line, &b.trait_)?;
                        if !tn.auto {
                            total += b.args.len() + b.assoc.len();
                        }
                    }
                    vp = vp.saturating_sub(total);
                    let mut cursor = vp;
                    let mut principal = Vec::new();
                    let mut projs = Vec::new();
                    let mut autos = Vec::new();
                    for b in bounds {
                        let tn = self.trait_(line, &b.trait_)?.clone();
                        if tn.auto {
                            autos.push((tn.def, s.node(TyKind::ExAuto(tn.def)).map_err(e)?));
                            continue;
                        }
                        let args = s.list(slice_v(line, &vals, cursor, b.args.len())?).map_err(e)?;
                        cursor += b.args.len();
                        principal.push(s.node(TyKind::ExTrait(tn.def, args)).map_err(e)?);
                        for (name, _) in &b.assoc {
                            let (item, _, _) = self.item(line, &b.trait_, name)?;
                            let v = vals.get(cursor).copied().ok_or_else(|| err(line, "dyn value stack out of bounds"))?;
                            cursor += 1;
                            projs.push((item, s.node(TyKind::ExProj(item, args, v)).map_err(e)?));
                        }
                    }
                    if principal.len() > 1 {
                        return Err(err(line, "a dyn type with two principal traits"));
                    }
                    projs.sort_by_key(|p| p.0);
                    autos.sort_by_key(|p| p.0);
                    autos.dedup_by_key(|p| p.0);
                    let mut all = principal;
                    all.extend(projs.into_iter().map(|p| p.1));
                    all.extend(autos.into_iter().map(|p| p.1));
                    let l = s.list(&all).map_err(e)?;
                    let r = self.region(s, line, lt)?;
                    push_v(&mut vals, &mut vp, s.node(TyKind::Dynamic(l, r)).map_err(e)?)?;
                }
                Work::Proj { item, kind, generics, total_args, own_len, rigid } => {
                    vp = vp.saturating_sub(total_args + own_len);
                    let keep = total_args.min(usize::try_from(generics).unwrap_or(total_args));
                    let mut buf = [Ty::NONE; 64];
                    let Some(first_dst) = buf.get_mut(..keep) else {
                        return Err(err(line, "too many projection arguments"));
                    };
                    first_dst.copy_from_slice(slice_v(line, &vals, vp, keep)?);
                    let Some(own_dst) = buf.get_mut(keep..keep + own_len) else {
                        return Err(err(line, "too many projection arguments"));
                    };
                    own_dst.copy_from_slice(slice_v(line, &vals, vp + total_args, own_len)?);
                    let all_slice = buf.get(..keep + own_len).ok_or_else(|| err(line, "too many projection arguments"))?;
                    let l = s.list(all_slice).map_err(e)?;
                    let ak = if kind == AssocKind::Const { AliasKind::Const } else { AliasKind::Projection };
                    push_v(&mut vals, &mut vp, s.node(TyKind::Alias(if rigid { Rigid::Yes } else { Rigid::No }, ak, item, l)).map_err(e)?)?;
                }
                Work::Opaque(d, rigid, n) => {
                    vp = vp.saturating_sub(n);
                    let l = s.list(slice_v(line, &vals, vp, n)?).map_err(e)?;
                    push_v(&mut vals, &mut vp, s.node(TyKind::Alias(if rigid { Rigid::Yes } else { Rigid::No }, AliasKind::Opaque, d, l)).map_err(e)?)?;
                }
            }
        }
        vals.first().copied().ok_or_else(|| err(line, "empty type lowering stack".to_string()))
    }

    fn region<S: Sink>(&self, s: &mut S, line: u32, lt: &Lt) -> Parsed<Ty> {
        let k = match lt {
            Lt::Static => TyKind::ReStatic,
            Lt::Erased => TyKind::ReErased,
            Lt::Named(n) => {
                let mut regions = self.regions.borrow_mut();
                let slot = if let Some(&slot) = regions.get(n) {
                    slot
                } else {
                    let next = u32::try_from(regions.len()).map_err(|cause| err(line, format!("too many named lifetimes: {cause}")))?;
                    regions.insert(n.clone(), next);
                    next
                };
                TyKind::ReParam(slot)
            }
        };
        s.node(k).map_err(|x| solve_err(line, x))
    }

    fn tys<S: Sink>(&self, s: &mut S, sc: ScopeLookup<'_>, line: u32, xs: &[TyA]) -> Parsed<List> {
        let mut v = Vec::new();
        for x in xs {
            v.push(self.ty(s, sc, line, x)?);
        }
        s.list(&v).map_err(|x| solve_err(line, x))
    }

    /// `self_ty: b` as predicates: the trait predicate, then one projection per binding.
    fn bound<S: Sink>(&self, s: &mut S, sc: ScopeLookup<'_>, line: u32, self_ty: Ty, b: &BoundA, out: &mut Vec<Pred>) -> Parsed<()> {
        let e = |x: SolveError| solve_err(line, x);
        let mut stack = [(self_ty, b); 64];
        let mut sp = 1usize;
        while sp > 0 {
            sp -= 1;
            let Some(&(self_ty, b)) = stack.get(sp) else { break };
            if b.maybe {
                continue;
            }
            let tn = self.trait_(line, &b.trait_)?.clone();
            let mut v = alloc::vec![self_ty];
            for a in &b.args {
                v.push(self.ty(s, sc, line, a)?);
            }
            let args = s.list(&v).map_err(e)?;
            let polarity = if b.negative { Polarity::Negative } else { Polarity::Positive };
            out.push(Pred::Trait { trait_: tn.def, args, polarity });
            for (name, val) in &b.assoc {
                let (item, kind, generics) = self.item(line, &b.trait_, name)?;
                let g = usize::try_from(generics).unwrap_or(v.len());
                let slice = v.get(..g).ok_or_else(|| err(line, "assoc generics out of range".to_string()))?;
                let l = s.list(slice).map_err(e)?;
                let ak = if kind == AssocKind::Const { AliasKind::Const } else { AliasKind::Projection };
                let alias = s.node(TyKind::Alias(Rigid::No, ak, item, l)).map_err(e)?;
                let term = self.ty(s, sc, line, val)?;
                out.push(Pred::Projection { alias, term });
            }
            // `Name: Bounds` (RFC 2289): `self_ty: Tr<Name: B>` is `self_ty: Tr` and
            // `<self_ty as Tr>::Name: B`, nested as written (`Tr<A: U<B: V>>`).
            let base = sp;
            for (name, list) in &b.assoc_bounds {
                let (item, kind, generics) = self.item(line, &b.trait_, name)?;
                if kind == AssocKind::Const {
                    return Err(err(line, format!("`{name}: ..` bounds an associated const")));
                }
                let g = usize::try_from(generics).unwrap_or(v.len());
                let slice = v.get(..g).ok_or_else(|| err(line, "assoc generics out of range".to_string()))?;
                let l = s.list(slice).map_err(e)?;
                let alias = s.node(TyKind::Alias(Rigid::No, AliasKind::Projection, item, l)).map_err(e)?;
                for nb in list {
                    let Some(slot) = stack.get_mut(sp) else {
                        return Err(err(line, "nested associated-type bound depth exceeded".to_string()));
                    };
                    *slot = (alias, nb);
                    sp += 1;
                }
            }
            if let Some(pushed) = stack.get_mut(base..sp) {
                pushed.reverse();
            }
        }
        Ok(())
    }

    /// A predicate as clauses (a bound with bindings gives several), with its binder count.
    pub fn pred<S: Sink>(&self, s: &mut S, sc: Scope<'_>, line: u32, p: &PredA, out: &mut Vec<Clause>) -> Parsed<()> {
        let bound = (!sc.bound.is_empty()).then(|| name_indices(sc.bound));
        let param_indices = name_indices(sc.params);
        let lookup = ScopeLookup { params: &param_indices, bound: bound.as_ref() };
        self.pred_with_lookup(s, lookup, line, p, out)
    }

    pub(super) fn pred_with_lookup<S: Sink>(&self, s: &mut S, sc: ScopeLookup<'_>, line: u32, p: &PredA, out: &mut Vec<Clause>) -> Parsed<()> {
        let e = |x: SolveError| solve_err(line, x);
        let bound_indices;
        let (sc, bound, p) = match p {
            PredA::ForAll(names, inner) => {
                bound_indices = name_indices(names);
                (ScopeLookup { params: sc.params, bound: Some(&bound_indices) }, names.len().truncate_to::<u32>(), &**inner)
            }
            PredA::Bound(..) | PredA::Eq(..) | PredA::Normalizes(..) | PredA::Wf(_) | PredA::Sub(..)
            | PredA::Const(..) => (sc, 0, p),
        };
        let mut preds = Vec::new();
        match p {
            PredA::Bound(t, b) => {
                let t = self.ty(s, sc, line, t)?;
                self.bound(s, sc, line, t, b, &mut preds)?;
            }
            PredA::Eq(a, b) => {
                let a = self.ty(s, sc, line, a)?;
                let b = self.ty(s, sc, line, b)?;
                if matches!(s.kind_of(a), TyKind::Alias(..)) {
                    preds.push(Pred::Projection { alias: a, term: b });
                } else {
                    preds.push(Pred::Eq { a, b });
                }
            }
            PredA::Normalizes(a, b) => {
                let a = self.ty(s, sc, line, a)?;
                let b = self.ty(s, sc, line, b)?;
                preds.push(Pred::NormalizesTo { alias: a, term: b });
            }
            PredA::Wf(t) => preds.push(Pred::WellFormed(self.ty(s, sc, line, t)?)),
            PredA::Sub(a, b) => {
                let a = self.ty(s, sc, line, a)?;
                let b = self.ty(s, sc, line, b)?;
                preds.push(Pred::Subtype { a, b });
            }
            PredA::Const(name, args) => {
                let mut v = Vec::with_capacity(args.len());
                for a in args {
                    v.push(self.ty(s, sc, line, a)?);
                }
                let args = s.list(&v).map_err(e)?;
                preds.push(Pred::ConstHolds { cond: def_of("const", name), args });
            }
            PredA::ForAll(..) => return Err(err(line, "nested `for<..>`".to_string())),
        }
        out.extend(preds.into_iter().map(|pred| Clause { pred, bound }));
        Ok(())
    }

    /// The where-clauses of generic parameters: their bounds, and `P: Sized` unless `?Sized`.
    fn param_clauses<S: Sink>(&self, s: &mut S, sc: ScopeLookup<'_>, line: u32, first: u32, params: &[ParamA], out: &mut Vec<Pred>) -> Parsed<()> {
        for (i, p) in params.iter().enumerate() {
            let t = s.node(TyKind::Param(first + i.truncate_to::<u32>())).map_err(|x| solve_err(line, x))?;
            self.sized(s, line, t, &p.bounds, out)?;
            for b in &p.bounds {
                self.bound(s, sc, line, t, b, out)?;
            }
        }
        Ok(())
    }

    /// `t: Sized` unless `bounds` has `?Sized`.
    fn sized<S: Sink>(&self, s: &mut S, line: u32, t: Ty, bounds: &[BoundA], out: &mut Vec<Pred>) -> Parsed<()> {
        if bounds.iter().any(|b| b.maybe) {
            return Ok(());
        }
        let sized = self.trait_(line, "Sized")?.def;
        let args = s.list(&[t]).map_err(|x| solve_err(line, x))?;
        out.push(Pred::Trait { trait_: sized, args, polarity: Polarity::Positive });
        Ok(())
    }

    /// `P: Sized` for every case parameter (a case's params are a fn's).
    pub fn case_sized<T: Tys>(&self, s: &mut Arena<'_, T>, line: u32, unsized_: &[bool], out: &mut Vec<Clause>) -> Parsed<()> {
        let mut preds = Vec::new();
        for (i, &u) in unsized_.iter().enumerate() {
            if u {
                continue;
            }
            let t = s.node(TyKind::Param(i.truncate_to::<u32>())).map_err(|x| solve_err(line, x))?;
            self.sized(s, line, t, &[], &mut preds)?;
        }
        out.extend(preds.into_iter().map(|pred| Clause { pred, bound: 0 }));
        Ok(())
    }
}

struct TraitRec {
    flags: TraitFlags,
    generics: u32,
    lang: Option<Lang>,
    supers: Vec<Pred>,
    wheres: Vec<Pred>,
    assoc: Vec<AssocTy>,
    item_bounds: Vec<Pred>,
    digest: u64,
}

struct AdtRec {
    flags: AdtFlags,
    generics: u32,
    fields: Vec<Ty>,
    variants: Vec<(u32, u32)>,
    sized_tail: Option<Ty>,
    wheres: Vec<Pred>,
    digest: u64,
}

struct ImplRec {
    generics: u32,
    polarity: ImplPolarity,
    flags: ImplFlags,
    trait_: Def,
    args: List,
    wheres: Vec<Pred>,
    assoc: Vec<ImplAssoc>,
    digest: u64,
}

struct FnRec {
    generics: u32,
    io: List,
    flags: u16,
    digest: u64,
}

struct OpaqueRec {
    generics: u32,
    bounds: Vec<Pred>,
    hidden: Option<Ty>,
    digest: u64,
}

struct Bucket {
    impls: Vec<Def>,
    columns: cap::Vec<u8>,
    stride: u32,
    digest: u64,
}

impl Drop for Bucket {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.columns, cap::Vec::new()).drop_with(blaze_own::testing::heap().alloc());
    }
}

/// A case's world.
pub struct World {
    pub names: Names,
    table: Table,
    traits: HashMap<Def, TraitRec>,
    adts: HashMap<Def, AdtRec>,
    impls: HashMap<Def, ImplRec>,
    fns: HashMap<Def, FnRec>,
    assocs: HashMap<Def, AssocDef>,
    opaques: HashMap<Def, OpaqueRec>,
    langs: HashMap<Lang, Def>,
    local: HashSet<Def>,
    buckets: HashMap<(Def, Shape), Bucket>,
    /// Facts questions answered (for the cost example).
    pub asked: core::cell::Cell<u64>,
}

fn digest_of(d: &DeclA, salt: Def) -> u64 {
    fnv(&format!("{d:?}"), salt.0.truncate_to::<u64>())
}

impl World {
    /// Lowers `decls`, in order (later names may be used by earlier declarations).
    pub fn build(decls: &[(u32, &DeclA)]) -> Parsed<World> {
        let mut names = Names::default();
        let mut impl_n = 0u32;
        let mut impl_defs = Vec::new();
        // Pass 1: names.
        for &(line, d) in decls {
            match d {
                DeclA::Trait { attrs, name, params, supers, items, .. } => {
                    let def = def_of("trait", name);
                    let tn = TraitName {
                        def,
                        generics: 1 + params.len().truncate_to::<u32>(),
                        auto: attrs.auto,
                        supers: supers.iter().filter(|b| !b.maybe).map(|b| b.trait_.clone()).collect(),
                    };
                    if names.traits.insert(name.clone(), tn).is_some() {
                        return Err(err(line, format!("trait `{name}` declared twice")));
                    }
                    for it in items {
                        let k = if it.is_const { AssocKind::Const } else { AssocKind::Type };
                        names.assoc.insert((def, it.name.clone()), (def_of("assoc", &format!("{name}::{}", it.name)), k));
                    }
                }
                DeclA::Adt { name, .. } => {
                    names.adts.insert(name.clone(), def_of("adt", name));
                }
                DeclA::Foreign { name, .. } => {
                    names.foreign.insert(name.clone(), def_of("foreign", name));
                }
                DeclA::Fn { name, .. } => {
                    names.fns.insert(name.clone(), def_of("fn", name));
                }
                DeclA::Opaque { name, .. } => {
                    names.opaques.insert(name.clone(), def_of("opaque", name));
                }
                DeclA::Impl { label, .. } => {
                    let key = match label {
                        Some(l) => l.clone(),
                        None => format!("#{impl_n}"),
                    };
                    impl_n += 1;
                    let def = def_of("impl", &key);
                    if names.impls.insert(key.clone(), def).is_some() {
                        return Err(err(line, format!("impl label @{key} used twice")));
                    }
                    impl_defs.push(def);
                }
            }
        }
        let mut w = World {
            names,
            table: Table::default(),
            traits: HashMap::new(),
            adts: HashMap::new(),
            impls: HashMap::new(),
            fns: HashMap::new(),
            assocs: HashMap::new(),
            opaques: HashMap::new(),
            langs: HashMap::new(),
            local: HashSet::new(),
            buckets: HashMap::new(),
            asked: core::cell::Cell::new(0),
        };
        let mut impl_i = 0usize;
        for &(line, d) in decls {
            w.lower_decl(line, d, &impl_defs, &mut impl_i)?;
        }
        // The case's rigid lifetime names share one scope across goals.
        w.names.regions.get_mut().clear();
        w.finish();
        Ok(w)
    }

    fn lower_decl(&mut self, line: u32, d: &DeclA, impl_defs: &[Def], impl_i: &mut usize) -> Parsed<()> {
        self.names.regions.get_mut().clear();
        let names = &self.names;
        let t = &mut self.table;
        let e = |x: SolveError| solve_err(line, x);
        match d {
            DeclA::Trait { attrs, name, params, supers, wheres: written_wheres, items } => {
                let def = names.trait_(line, name)?.def;
                let mut pn: Vec<String> = alloc::vec!["Self".to_string()];
                pn.extend(params.iter().map(|p| p.name.clone()));
                let param_indices = name_indices(&pn);
                let sc = ScopeLookup { params: &param_indices, bound: None };
                let self_ty = t.node(TyKind::Param(0)).map_err(e)?;
                let mut sup = Vec::new();
                for b in supers {
                    names.bound(t, sc, line, self_ty, b, &mut sup)?;
                }
                let mut wheres = Vec::new();
                names.param_clauses(t, sc, line, 1, params, &mut wheres)?;
                // The `where` list: the trait's where-clauses, not elaborated by `X: Trait` (the
                // Reference, "Traits", "Supertraits": only bounds on `Self` are supertraits;
                // rustc's `explicit_implied_clauses_of` keeps a where-clause only when its
                // bounded type is `Self`). A `where Self: ..` is not written in a case: it would
                // be a supertrait, written `trait T: ..`.
                for p in written_wheres {
                    let mut cl = Vec::new();
                    names.pred_with_lookup(t, sc, line, p, &mut cl)?;
                    for c in cl {
                        if c.bound != 0 {
                            return Err(err(line, "a trait where-clause under `for<..>`".to_string()));
                        }
                        wheres.push(c.pred);
                    }
                }
                let generics = pn.len().truncate_to::<u32>();
                let mut assoc = Vec::new();
                let mut item_bounds = Vec::new();
                for it in items {
                    let (idef, kind) = names.assoc[&(def, it.name.clone())];
                    let mut ipn = pn.clone();
                    ipn.extend(it.params.iter().map(|p| p.name.clone()));
                    let item_param_indices = name_indices(&ipn);
                    let isc = ScopeLookup { params: &item_param_indices, bound: None };
                    let mut a = Vec::new();
                    for i in 0..ipn.len().truncate_to::<u32>() {
                        a.push(t.node(TyKind::Param(i)).map_err(e)?);
                    }
                    let al = t.list(&a).map_err(e)?;
                    let ak = if kind == AssocKind::Const { AliasKind::Const } else { AliasKind::Projection };
                    let alias = t.node(TyKind::Alias(Rigid::No, ak, idef, al)).map_err(e)?;
                    let start = item_bounds.len().truncate_to::<u32>();
                    if kind == AssocKind::Type {
                        names.sized(t, line, alias, &it.bounds, &mut item_bounds)?;
                        for b in &it.bounds {
                            names.bound(t, isc, line, alias, b, &mut item_bounds)?;
                        }
                    }
                    let default = match &it.default {
                        Some(v) => Some(names.ty(t, isc, line, v)?),
                        None => None,
                    };
                    assoc.push(AssocTy {
                        def: idef,
                        own_generics: it.params.len().truncate_to::<u32>(),
                        bounds_start: start,
                        bounds_len: item_bounds.len().truncate_to::<u32>() - start,
                        default,
                    });
                    self.assocs.insert(
                        idef,
                        AssocDef {
                            container: def,
                            trait_: Some(def),
                            kind,
                            parent_generics: generics,
                            own_generics: it.params.len().truncate_to::<u32>(),
                            digest: fnv(&format!("{it:?}"), idef.0.truncate_to::<u64>()),
                        },
                    );
                    if let Some(l) = &it.lang {
                        let l = lang_of(l).ok_or_else(|| err(line, format!("no lang item `{l}`")))?;
                        self.langs.insert(l, idef);
                    }
                }
                let mut flags = if attrs.dyn_undecided { TraitFlags::DYN_UNDECIDED } else { TraitFlags::DYN_COMPATIBLE };
                for (on, bit) in [
                    (attrs.auto, TraitFlags::AUTO),
                    (attrs.marker, TraitFlags::MARKER),
                    (attrs.coinductive, TraitFlags::COINDUCTIVE),
                    (attrs.fundamental, TraitFlags::FUNDAMENTAL),
                    (attrs.const_, TraitFlags::CONST),
                    (attrs.unsafe_, TraitFlags::UNSAFE),
                    (attrs.coherent, TraitFlags::COHERENT),
                ] {
                    if on {
                        flags |= bit;
                    }
                }
                let lang = match &attrs.lang {
                    Some(l) => Some(lang_of(l).ok_or_else(|| err(line, format!("no lang item `{l}`")))?),
                    None => None,
                };
                if let Some(l) = lang {
                    self.langs.insert(l, def);
                }
                if !attrs.extern_ {
                    self.local.insert(def);
                }
                self.traits.insert(
                    def,
                    TraitRec {
                        flags: TraitFlags(flags),
                        generics,
                        lang,
                        supers: sup,
                        wheres,
                        assoc,
                        item_bounds,
                        digest: digest_of(d, def),
                    },
                );
            }
            DeclA::Adt { attrs, name, params, is_enum, variants } => {
                let def = names.adts[name];
                let pn: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                let param_indices = name_indices(&pn);
                let sc = ScopeLookup { params: &param_indices, bound: None };
                let mut fields = Vec::new();
                let mut vs = Vec::new();
                for v in variants {
                    let start = fields.len().truncate_to::<u32>();
                    for f in v {
                        fields.push(names.ty(t, sc, line, f)?);
                    }
                    vs.push((start, v.len().truncate_to::<u32>()));
                }
                let mut wheres = Vec::new();
                names.param_clauses(t, sc, line, 0, params, &mut wheres)?;
                let mut flags = if *is_enum { AdtFlags::ENUM } else { AdtFlags::STRUCT };
                if attrs.fundamental {
                    flags |= AdtFlags::FUNDAMENTAL;
                }
                if attrs.auto_copy_pub {
                    flags |= AdtFlags::AUTO_COPY_PUB | AdtFlags::AUTO_STRUCTURAL_PUB;
                }
                if attrs.auto_structural_pub {
                    flags |= AdtFlags::AUTO_STRUCTURAL_PUB;
                }
                for name in &attrs.no_auto {
                    flags |= match name.as_str() {
                        "Debug" => AdtFlags::NO_AUTO_DEBUG,
                        "PartialEq" => AdtFlags::NO_AUTO_PARTIAL_EQ,
                        "Eq" => AdtFlags::NO_AUTO_EQ,
                        "Hash" => AdtFlags::NO_AUTO_HASH,
                        "Clone" => AdtFlags::NO_AUTO_CLONE,
                        "Copy" => AdtFlags::NO_AUTO_COPY,
                        "all" => {
                            AdtFlags::NO_AUTO_DEBUG
                                | AdtFlags::NO_AUTO_PARTIAL_EQ
                                | AdtFlags::NO_AUTO_EQ
                                | AdtFlags::NO_AUTO_HASH
                                | AdtFlags::NO_AUTO_CLONE
                                | AdtFlags::NO_AUTO_COPY
                        }
                        other => return Err(err(line, format!("unknown `no_auto` trait `{other}`"))),
                    };
                }
                if let Some(l) = &attrs.lang {
                    let l = lang_of(l).ok_or_else(|| err(line, format!("no lang item `{l}`")))?;
                    if l == Lang::OwnedBox {
                        flags |= AdtFlags::BOX;
                    } else if l == Lang::PhantomData {
                        flags |= AdtFlags::PHANTOM_DATA;
                    } else if l == Lang::ManuallyDrop {
                        flags |= AdtFlags::MANUALLY_DROP;
                    }
                    self.langs.insert(l, def);
                }
                if !attrs.extern_ {
                    self.local.insert(def);
                }
                let sized_tail = if *is_enum { None } else { fields.last().copied() };
                self.adts.insert(
                    def,
                    AdtRec {
                        flags: AdtFlags(flags),
                        generics: pn.len().truncate_to::<u32>(),
                        fields,
                        variants: vs,
                        sized_tail,
                        wheres,
                        digest: digest_of(d, def),
                    },
                );
            }
            DeclA::Impl { attrs, params, negative, trait_, args, self_ty, wheres, items, .. } => {
                let def = impl_defs[*impl_i];
                *impl_i += 1;
                let pn: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                let param_indices = name_indices(&pn);
                let sc = ScopeLookup { params: &param_indices, bound: None };
                let tdef = names.trait_(line, trait_)?.def;
                let mut v = alloc::vec![names.ty(t, sc, line, self_ty)?];
                for a in args {
                    v.push(names.ty(t, sc, line, a)?);
                }
                let al = t.list(&v).map_err(e)?;
                let mut wc = Vec::new();
                names.param_clauses(t, sc, line, 0, params, &mut wc)?;
                for p in wheres {
                    let mut cl = Vec::new();
                    names.pred_with_lookup(t, sc, line, p, &mut cl)?;
                    for c in cl {
                        if c.bound != 0 {
                            return Err(err(line, "an impl where-clause under `for<..>`".to_string()));
                        }
                        wc.push(c.pred);
                    }
                }
                let mut assoc = Vec::new();
                let mut fl = 0u16;
                for it in items {
                    let (item, _, _) = names.item(line, trait_, &it.name)?;
                    let mut ipn = pn.clone();
                    ipn.extend(it.params.iter().map(|p| p.name.clone()));
                    let item_param_indices = name_indices(&ipn);
                    let isc = ScopeLookup { params: &item_param_indices, bound: None };
                    let value = names.ty(t, isc, line, &it.value)?;
                    if it.is_default {
                        fl |= ImplFlags::DEFAULT;
                    }
                    assoc.push(ImplAssoc { trait_item: item, value, own_generics: it.params.len().truncate_to::<u32>(), is_default: it.is_default });
                }
                if attrs.const_ {
                    fl |= ImplFlags::CONST;
                }
                if attrs.scoped_impl {
                    fl |= ImplFlags::SCOPED;
                }
                let polarity = if attrs.reservation {
                    ImplPolarity::Reservation
                } else if *negative {
                    ImplPolarity::Negative
                } else {
                    ImplPolarity::Positive
                };
                if !attrs.extern_ {
                    self.local.insert(def);
                }
                // Parameter indices are local to their sort. Instantiation
                // puts these region slots before the type/const slots.
                let total = pn.len().checked_add(names.regions.borrow().len())
                    .ok_or_else(|| err(line, "too many impl parameters"))?;
                let generics = u32::try_from(total).map_err(|cause| err(line, format!("impl parameters exceed u32: {cause}")))?;
                self.impls.insert(
                    def,
                    ImplRec {
                        generics,
                        polarity,
                        flags: ImplFlags(fl),
                        trait_: tdef,
                        args: al,
                        wheres: wc,
                        assoc,
                        digest: digest_of(d, def),
                    },
                );
            }
            DeclA::Fn { attrs, name, params, inputs, output } => {
                let def = names.fns[name];
                let pn: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                let param_indices = name_indices(&pn);
                let sc = ScopeLookup { params: &param_indices, bound: None };
                let mut v = Vec::new();
                for x in inputs {
                    v.push(names.ty(t, sc, line, x)?);
                }
                v.push(names.ty(t, sc, line, output)?);
                let io = t.list(&v).map_err(e)?;
                let mut flags = 0;
                if attrs.unsafe_ {
                    flags |= FnSigDef::UNSAFE;
                }
                if attrs.const_ {
                    flags |= FnSigDef::CONST;
                }
                if !attrs.extern_ {
                    self.local.insert(def);
                }
                self.fns.insert(def, FnRec { generics: pn.len().truncate_to::<u32>(), io, flags, digest: digest_of(d, def) });
            }
            DeclA::Opaque { name, params, bounds, hidden } => {
                let def = names.opaques[name];
                let pn: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                let param_indices = name_indices(&pn);
                let sc = ScopeLookup { params: &param_indices, bound: None };
                let mut a = Vec::new();
                for i in 0..pn.len().truncate_to::<u32>() {
                    a.push(t.node(TyKind::Param(i)).map_err(e)?);
                }
                let al = t.list(&a).map_err(e)?;
                let self_ty = t.node(TyKind::Alias(Rigid::No, AliasKind::Opaque, def, al)).map_err(e)?;
                let mut bs = Vec::new();
                for b in bounds {
                    names.bound(t, sc, line, self_ty, b, &mut bs)?;
                }
                let hidden = match hidden {
                    Some(h) => Some(names.ty(t, sc, line, h)?),
                    None => None,
                };
                self.local.insert(def);
                self.opaques.insert(def, OpaqueRec { generics: pn.len().truncate_to::<u32>(), bounds: bs, hidden, digest: digest_of(d, def) });
            }
            DeclA::Foreign { attrs, name } => {
                let def = names.foreign[name];
                if !attrs.extern_ {
                    self.local.insert(def);
                }
            }
        }
        Ok(())
    }

    /// `HAS_DROP` and the impl buckets, once every declaration is lowered.
    fn finish(&mut self) {
        let drop_trait = self.langs.get(&Lang::Drop).copied();
        // Impls in a fixed order (by key), then bucketed per trait and shape.
        let mut order: Vec<Def> = self.impls.keys().copied().collect();
        order.sort();
        let mut by_trait: BTreeMap<Def, Vec<(Def, Shape)>> = BTreeMap::new();
        for d in order {
            let i = &self.impls[&d];
            let self_ty = self.table.lists[crate::index(i.args.start)];
            let kind = self.table.nodes[crate::index(self_ty.0)];
            if drop_trait == Some(i.trait_) {
                if let TyKind::Adt(adt, _) = kind {
                    if let Some(a) = self.adts.get_mut(&adt) {
                        a.flags.0 |= AdtFlags::HAS_DROP;
                    }
                }
            }
            // Filed as the solver asks (object_shape.rs): an object by its principal.
            let (nodes, lists) = (&self.table.nodes, &self.table.lists);
            let first = |l: List| if l.len > 0 { Some(nodes[crate::index(lists[crate::index(l.start)].0)]) } else { None };
            let shape = crate::object_shape::shape_with_principal(kind, first).unwrap_or(Shape::Blanket);
            by_trait.entry(i.trait_).or_default().push((d, shape));
        }
        for (tr, impls) in by_trait {
            // Append each impl in key order to its exact and numeric family buckets.
            // No pass over all impls per distinct head. Blanket candidates stay last.
            let mut groups: BTreeMap<Shape, Vec<Def>> = BTreeMap::new();
            let mut blanket = Vec::new();
            for s in [Shape::Blanket, Shape::AnyInt, Shape::AnyFloat] {
                groups.insert(s, Vec::new());
            }
            for (d, s) in impls {
                if s == Shape::Blanket {
                    blanket.push(d);
                } else {
                    groups.entry(s).or_default().push(d);
                    if matches!(s, Shape::Int(_) | Shape::Uint(_)) {
                        groups.entry(Shape::AnyInt).or_default().push(d);
                    } else if matches!(s, Shape::Float(_)) {
                        groups.entry(Shape::AnyFloat).or_default().push(d);
                    }
                }
            }
            for (s, mut list) in groups {
                list.extend_from_slice(&blanket);
                let portable = Portable { nodes: &self.table.nodes, lists: &self.table.lists };
                let fps: Vec<prefilter::Fingerprint> =
                    list.iter().map(|d| prefilter::fingerprint_impl(portable, self.impls[d].args)).collect();
                let digest = prefilter::bucket_digest(list.iter().zip(&fps).map(|(&d, fp)| (d, self.impls[&d].digest, fp)));
                let mut bucket = Bucket { impls: list, columns: cap::Vec::new(), stride: 0, digest };
                bucket.stride = with alloc = blaze_own::testing::heap().alloc() {
                    prefilter::columns_into(&fps, &mut bucket.columns)
                };
                self.buckets.insert((tr, s), bucket);
            }
        }
    }

    pub fn portable(&self) -> Portable<'_> {
        Portable { nodes: &self.table.nodes, lists: &self.table.lists }
    }

    /// Drops `item` from the members `trait_`'s facts hold, keeping its own `assoc` record:
    /// the state of a dependency trait whose members were not filed while a name still
    /// resolves to one of them (tests/member_not_filed.rs). Whether it was there.
    pub fn forget_member(&mut self, trait_: Def, item: Def) -> bool {
        let Some(t) = self.traits.get_mut(&trait_) else { return false };
        let before = t.assoc.len();
        t.assoc.retain(|a| a.def != item);
        t.assoc.len() != before && self.assocs.contains_key(&item)
    }

    fn ask(&self) {
        self.asked.set(self.asked.get() + 1);
    }
}

#[cfg(test)]
#[test]
fn named_lifetimes_use_dense_slots_per_impl_and_rigid_names_per_case() -> Parsed<()> {
    let file = super::parse::parse_file(
        "trait T<X: ?Sized>\nimpl @A<X: ?Sized> T<&'b X> for &'a X\nimpl @B T<&'b u16> for &'b u16\n",
    )?;
    let decls: Vec<_> = file.decls.iter().map(|(line, decl)| (*line, decl)).collect();
    let world = World::build(&decls)?;
    let slot = |label: &str, index: u32| {
        let args = world.impls[&def_of("impl", label)].args;
        let t = world.table.lists[crate::index(args.start + index)];
        let TyKind::Ref(r, ..) = world.table.kind_of(t) else { panic!("expected a reference") };
        world.table.kind_of(r)
    };
    assert_eq!(slot("A", 0), TyKind::ReParam(0));
    assert_eq!(slot("A", 1), TyKind::ReParam(1));
    assert_eq!(slot("B", 0), TyKind::ReParam(0));
    assert_eq!(slot("B", 1), TyKind::ReParam(0));
    assert_eq!(world.impls[&def_of("impl", "A")].generics, 3);
    assert_eq!(world.impls[&def_of("impl", "B")].generics, 1);

    let mut tys = TestTys::new();
    let mut vars = HashMap::new();
    let mut arena = Arena { tys: &mut tys, vars: &mut vars };
    let mut named = |name: &str| world.names.region(&mut arena, 1, &Lt::Named(name.to_string()));
    let first = named("a")?;
    assert_eq!(first, named("a")?);
    assert_ne!(first, named("b")?);
    Ok(())
}

#[cfg(test)]
#[test]
fn family_buckets_merge_numeric_heads_in_key_order_then_blankets() -> Parsed<()> {
    let file = super::parse::parse_file(
        "trait T\nimpl @U T for u8\nimpl @F T for f32\nimpl @I T for i32\nimpl @B<X: ?Sized> T for X\n",
    )?;
    let decls: Vec<_> = file.decls.iter().map(|(line, decl)| (*line, decl)).collect();
    let world = World::build(&decls)?;
    let tr = def_of("trait", "T");
    let id = |name| def_of("impl", name);
    let mut ints = [id("U"), id("I")];
    ints.sort();
    assert_eq!(world.buckets[&(tr, Shape::AnyInt)].impls.as_slice(), &[ints[0], ints[1], id("B")]);
    assert_eq!(world.buckets[&(tr, Shape::AnyFloat)].impls.as_slice(), &[id("F"), id("B")]);
    assert_eq!(world.buckets[&(tr, Shape::Blanket)].impls.as_slice(), &[id("B")]);
    Ok(())
}

impl Facts for World {
    fn trait_def(&self, _: Seal, t: Def) -> Fetch<TraitDef<'_>> {
        self.ask();
        let r = self.traits.get(&t).ok_or(Missing)?;
        Ok(TraitDef {
            flags: r.flags,
            generics: r.generics,
            lang: r.lang,
            supertraits: &r.supers,
            where_clauses: &r.wheres,
            assoc: &r.assoc,
            item_bounds: &r.item_bounds,
            portable: self.portable(),
            digest: r.digest,
        })
    }

    fn impls(&self, _: Seal, t: Def, shape: Shape) -> Fetch<ImplSet<'_>> {
        self.ask();
        static NONE: [Def; 0] = [];
        let b = match self.buckets.get(&(t, shape)) {
            Some(b) => b,
            None => match self.buckets.get(&(t, Shape::Blanket)) {
                Some(b) => b,
                None => {
                    if !self.traits.contains_key(&t) {
                        return Err(Missing);
                    }
                    return Ok(ImplSet { impls: &NONE, columns: Columns::EMPTY, digest: 0 });
                }
            },
        };
        Ok(ImplSet {
            impls: &b.impls,
            columns: Columns { bytes: &b.columns, stride: b.stride, len: b.impls.len().truncate_to::<u32>() },
            digest: b.digest,
        })
    }

    fn impl_header(&self, _: Seal, i: Def) -> Fetch<ImplHeader<'_>> {
        self.ask();
        let r = self.impls.get(&i).ok_or(Missing)?;
        Ok(ImplHeader {
            generics: r.generics,
            polarity: r.polarity,
            flags: r.flags,
            trait_: r.trait_,
            args: r.args,
            where_clauses: &r.wheres,
            where_clause_bounds: &[],
            assoc: &r.assoc,
            portable: self.portable(),
            digest: r.digest,
        })
    }

    fn adt(&self, _: Seal, d: Def) -> Fetch<AdtDef<'_>> {
        self.ask();
        let r = self.adts.get(&d).ok_or(Missing)?;
        Ok(AdtDef {
            flags: r.flags,
            generics: r.generics,
            fields: &r.fields,
            variants: &r.variants,
            sized_tail: r.sized_tail,
            // The test language writes no `repr`: an enum has the default one.
            discr: if r.flags.has(AdtFlags::ENUM) {
                crate::facts::Discr::Int(crate::term::IntTy::Isize)
            } else {
                crate::facts::Discr::Unread
            },
            where_clauses: &r.wheres,
            portable: self.portable(),
            digest: r.digest,
        })
    }

    fn fn_sig(&self, _: Seal, d: Def) -> Fetch<FnSigDef<'_>> {
        self.ask();
        let r = self.fns.get(&d).ok_or(Missing)?;
        Ok(FnSigDef { generics: r.generics, inputs_output: r.io, flags: r.flags, portable: self.portable(), digest: r.digest })
    }

    fn assoc(&self, _: Seal, d: Def) -> Fetch<AssocDef> {
        self.ask();
        self.assocs.get(&d).copied().ok_or(Missing)
    }

    fn opaque(&self, _: Seal, d: Def) -> Fetch<OpaqueDef<'_>> {
        self.ask();
        let r = self.opaques.get(&d).ok_or(Missing)?;
        Ok(OpaqueDef { generics: r.generics, bounds: &r.bounds, hidden: r.hidden, portable: self.portable(), digest: r.digest })
    }

    fn lang(&self, _: Seal, l: Lang) -> Fetch<Option<Def>> {
        self.ask();
        Ok(self.langs.get(&l).copied())
    }

    fn is_local(&self, _: Seal, d: Def) -> Fetch<bool> {
        self.ask();
        Ok(self.local.contains(&d))
    }

    /// The test world writes no specializing impls: two impls that both apply overlap.
    fn specializes(&self, _: Seal, _: Def, _: Def) -> Fetch<bool> {
        self.ask();
        Ok(false)
    }

    /// By the condition's name (`PredA::Const`), whatever the arguments.
    fn const_holds(&self, _: Seal, cond: Def, _: &[Ty]) -> Fetch<crate::facts::ConstHolds> {
        self.ask();
        use crate::facts::ConstHolds;
        [("yes", ConstHolds::True), ("no", ConstHolds::False), ("err", ConstHolds::Error)]
            .into_iter()
            .find(|&(name, _)| def_of("const", name) == cond)
            .map(|(_, v)| v)
            .ok_or(Missing)
    }
}
