//! Closures (docs/plan/design/codegen.md, "Closures and the Fn traits"): a child module of
//! walk.rs, so it reads the walk's own state.
//!
//! The Reference, "Closure types": "A closure expression produces a closure value with a unique,
//! anonymous type that cannot be written out. A closure type is approximately equivalent to a
//! struct which contains the captured values." Here that struct is the ENVIRONMENT, a tuple with
//! one field per capture in the checker's order (`Checked::captures`, sorted by binding): `&T`
//! for `ByRef`, `&mut T` for `ByMutRef`, `T` for `ByValue`. "Capture precision" says a closure
//! captures the place it uses (a single field, `x.a`); the checker records whole bindings only
//! (rules/closure.rs `walk_captures`), so the environment holds whole bindings: a gap named, not
//! a guess, since a whole binding is a superset of the place and no program reads the difference
//! but a borrow check's.
//!
//! The ground form of a closure type carries what its layout and its identity need, so any body
//! reads it from the type alone: `Closure(ordinal, (sig, env, FnDef(owner, owner_args), kind))`,
//! named by (owner, ORDINAL, owner's arguments) as the checker names it (typeck.md, "A closure's
//! identity"); the expression id stays inside the one body's walk.
//!
//! The body is the instance of the kind's `Fn*` method at `[C, (A..)]`; core's
//! library/core/src/ops/function.rs: `extern "rust-call" fn call(&self, args: Args) ->
//! Self::Output;`, `extern "rust-call" fn call_mut(&mut self, args: Args) -> Self::Output;`,
//! `extern "rust-call" fn call_once(self, args: Args) -> Self::Output;`. Its tuple's fields
//! cross as separate parameters (lib.rs `Abi::RustCall`), so the body takes `(env, a..)`.

use blaze_typeck::{CaptureKind, EnvField};

use super::*;
use crate::FnTrait;

#[derive(Clone, Copy)]
struct WitnessEnumPayload {
    size: u32,
    align: u8,
    concrete_offset: i32,
}

/// The two views of a by-value multipayload enum at the concrete call boundary.
#[derive(Clone, Copy)]
struct WitnessEnumBridge {
    id: LayoutId,
    payloads: [WitnessEnumPayload; 2],
    offset: i32,
    size: u32,
    align: u8,
}

#[derive(Clone, Copy)]
enum WitnessTrampolinePass {
    Unchanged,
    Indirect,
    EnumBridge(WitnessEnumBridge),
}

impl WitnessTrampolinePass {
    fn body_pass(self, concrete: Pass) -> Pass {
        match self {
            Self::Unchanged => concrete,
            Self::Indirect | Self::EnumBridge(_) => Pass::Ref,
        }
    }
}

// The other function the language makes with no text: a tuple struct's or variant's ctor.
#[path = "ctor_fn.rs"]
mod ctor_fn;
pub(crate) use ctor_fn::build_ctor_fn;

// And the `Clone::clone` it gives a tuple, a closure, a fn item and a fn pointer.
#[path = "clone_fn.rs"]
mod clone_fn;
pub(crate) use clone_fn::{build_builtin_clone, build_builtin_fn_ptr, build_builtin_from};

/// The closures of `body` with their ORDINALS: a closure's position among its owner body's
/// closures in expression order (typeck.md, "A closure's identity"). The one place the builder
/// derives an ordinal, as the checker will record it; the expression id is a fact local to one
/// body's walk and never leaves it (no key, no ground type holds it).
pub(crate) fn closures_in<'b>(body: &'b BodyView<'_>) -> impl Iterator<Item = (u32, ExprId)> + 'b {
    // An `ExprId` is a `u32`, so every index of `exprs` fits one.
    let ids = body.exprs.iter().enumerate().filter(|(_, x)| matches!(x, Expr::Closure { .. })).map(|(i, _)| ExprId(i as u32));
    (0u32..).zip(ids)
}

/// A ground closure's parts: its identity from its type, its facts from the seam, grounded at
/// the owner's arguments.
#[derive(Clone, Copy)]
pub(crate) struct Parts {
    /// Its position among its owner body's closures ([`closures_in`]).
    pub(crate) ordinal: u32,
    /// Its signature, a `FnPtr`: the inputs, then the output.
    pub(crate) sig: PTy,
    /// Its environment, a tuple.
    pub(crate) env: PTy,
    pub(crate) owner: ItemKey,
    pub(crate) owner_args: List,
    pub(crate) kind: FnTrait,
}


/// The method of trait `which`, for a refusal's name.
fn method_name(which: FnTrait) -> &'static str {
    match which {
        FnTrait::Fn => "call",
        FnTrait::FnMut => "call_mut",
        FnTrait::FnOnce => "call_once",
    }
}

impl<A: Allocator + Copy> Walk<'_, '_, '_, '_, A> {
    /// Whether the checker resolved call `e` through a `Fn*` trait (its callee row names
    /// `call`, `call_mut` or `call_once`): a callee of a type parameter `F: Fn*(..)`, which an
    /// instance may ground to a closure. The Reference, "Call expressions": "for closures and
    /// other types implementing the `Fn*` traits, the call is resolved to the trait's method":
    /// the trait the bound names, not the closure's kind, so an `Fn` closure called through `F:
    /// FnOnce` takes its `call_once` entry (its environment consumed and dropped by the call).
    pub(super) fn through_fn_trait(&self, e: ExprId) -> bool {
        let Some(at) = self.checked.callees.column::<0>().iter().position(|&x| x == e) else {
            return false;
        };
        let item = self.checked.callees.column::<1>()[at];
        [FnTrait::Fn, FnTrait::FnMut, FnTrait::FnOnce].into_iter().any(|w| self.adts.fn_trait_method(w) == Some(item))
    }

    /// Ground closure type `g` read: its identity (owner, ordinal, the owner's arguments) from
    /// the type, its kind, signature and environment from the seam ([`LayoutFacts::closure`],
    /// the owner's check record) grounded at those arguments, as an ADT's fields are.
    pub(super) fn closure_parts(&mut self, g: PTy) -> Result<Parts, TyErr> {
        let PNode::Closure { owner, ordinal, args } = self.ground_node(g)? else {
            return Err(TyErr::Malformed("a closure's parts asked of another type"));
        };
        let facts = self.adts.facts();
        let c = facts.closure(owner, ordinal).ok_or(TyErr::Other(BuildError::ClosureOwnerUnchecked { owner, ordinal }))?;
        let mut a: Vec<PTy, A> = Vec::new_in(self.alloc);
        a.extend_from_slice(self.ground.view().list(args).map_err(|_| TyErr::Malformed("a list past the ground table"))?);
        let sig = crate::instance::ground(c.types, c.sig, &a, self.ground, self.scratch, facts).map_err(TyErr::Other)?;
        let env = crate::instance::ground(c.types, c.env, &a, self.ground, self.scratch, facts).map_err(TyErr::Other)?;
        Ok(Parts { ordinal, sig, env, owner, owner_args: args, kind: c.kind })
    }

    /// The parts of ground closure type `g`, met at `e`.
    fn parts_at(&mut self, e: ExprId, g: PTy) -> Result<Parts, BuildError> {
        self.closure_parts(g).map_err(|error| Self::ty_err(e, error))
    }

    /// The offset of field `j` (by declaration index) of the struct or tuple laid out as row
    /// `l`: walk.rs `decl_field`, the one lookup walk/moves/env_places.rs `env_field_offset`
    /// shares.
    pub(super) fn field_offset(&self, l: u32, j: usize) -> Result<u32, BuildError> {
        let Shape::Fields { .. } = self.layouts.0[l as usize].shape else {
            return Err(malformed("a closure's environment not laid out as a struct"));
        };
        let j = u32::try_from(j).map_err(|_| malformed("a capture past its environment's fields"))?;
        Ok(self.decl_field(l, 0, j)?.0)
    }

    /// The invariant of `layout::captures`, checked where the walk reads an environment: ground
    /// environment `env` of closure or `async` block `e` has exactly `n` fields, one per capture
    /// row. A world whose facts came from another record of the owner breaks it; a debug build
    /// stops naming the block, its owner and both counts, a release one refuses it by name.
    pub(super) fn env_holds(&self, e: ExprId, env: PTy, n: usize) -> Result<(), BuildError> {
        let fields = match self.ground_node(env) {
            Ok(PNode::Tuple(l)) => self.ground.view().list(l).map(<[PTy]>::len).map_err(|_| malformed("a list past the ground table"))?,
            _ => return Err(malformed("an environment that is not a tuple")),
        };
        debug_assert_eq!(
            fields, n,
            "closure or async block {e:?} of {:?}: its environment has {fields} fields, its capture list (`Checked::captures`) {n} rows",
            self.body.owner
        );
        if fields != n {
            return Err(BuildError::Unsupported {
                expr: e,
                what: "an environment whose field count is not its capture list's (the world's facts and the walk read two records of the owner)",
            });
        }
        Ok(())
    }

    /// Where each capture's field is inside a value of closure type `g` (its one field, the
    /// environment, then the capture's field in it), in capture order.
    fn capture_offsets(&mut self, e: ExprId, g: PTy, n: usize, out: &mut Vec<u32, A>) -> Result<(), BuildError> {
        out.clear();
        if n == 0 {
            return Ok(());
        }
        let parts = self.parts_at(e, g)?;
        let lc = self.layout(g).map_err(|error| Self::ty_err(e, error))?;
        let le = self.layout(parts.env).map_err(|error| Self::ty_err(e, error))?;
        self.env_holds(e, parts.env, n)?;
        let base = self.field_offset(lc, 0).map_err(|_| malformed("a closure type's layout without its one field, the environment"))?;
        for j in 0..n {
            out.push(base + self.field_offset(le, j)?);
        }
        Ok(())
    }

    /// `|..| body`: its environment, each by-reference capture the address of the binding's
    /// home, each by-value capture its value moved in (the Reference, "Closure types",
    /// "Capture modes"). A field holding a place below its binding (`x.a`, RFC 2229) is the
    /// place's address or value (walk/moves/env_places.rs `store_env_place`).
    pub(super) fn closure_value(&mut self, e: ExprId) -> Result<(), BuildError> {
        let t = self.expr_ty(e)?;
        let g = self.ground_ty(t).map_err(|error| Self::ty_err(e, error))?;
        let repr = self.repr(g).map_err(|error| Self::ty_err(e, error))?;
        let mut fields = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        for f in self.checked.env_fields_by::<crate::layout::BuildEnv>(e) {
            with alloc = self.cap_alloc {
                fields.0.push(f);
            }
        }
        if let Repr::None = repr {
            for &f in fields.0.iter() {
                if !f.is_whole() {
                    let zst = self.temp(Repr::None);
                    self.store_env_place(e, f, zst)?;
                }
            }
            self.push_val(V::None, None);
            return Ok(());
        }
        let mut offs = Vec::new_in(self.alloc);
        self.capture_offsets(e, g, fields.0.len(), &mut offs)?;
        let at = self.temp(repr);
        for (j, &f) in fields.0.iter().enumerate() {
            let dst = (at.0, at.1 + offs[j] as i32);
            if !f.is_whole() {
                self.store_env_place(e, f, dst)?;
                continue;
            }
            let (p, by) = (f.base, f.how);
            let (home, prepr) = self.pat_state.slots().get(p.ix()).copied().flatten().ok_or(malformed("a binding captured before its binding"))?;
            let src = self.home(home);
            match by {
                CaptureKind::ByRef | CaptureKind::ByMutRef => {
                    let a = self.address(src);
                    self.store(V::Scalar(a), Repr::Ptr, dst)?;
                }
                CaptureKind::ByValue => {
                    self.moved(e, p)?;
                    let v = self.load(prepr, src);
                    self.store(v, prepr, dst)?;
                }
            }
        }
        self.push_val(V::Place(at.0, at.1), None);
        Ok(())
    }

    /// `f(a..)` with `f` a closure: the environment as its kind's `self` (a place for `Fn` and
    /// `FnMut`, whose address is passed; the value, moved, for `FnOnce`), then the arguments,
    /// then the call (`closure_call`).
    pub(super) fn push_closure_call(&mut self, e: ExprId, callee: ExprId, args: &[ExprId]) -> Result<(), BuildError> {
        let t = self.adjusted_ty(callee)?;
        let g = self.ground_ty(t).map_err(|error| Self::ty_err(callee, error))?;
        let kind = self.parts_at(callee, g)?.kind;
        with alloc = self.cap_alloc {
            self.work.0.push(Task::Call(e));
        }
        for &a in args.iter().rev() {
            if let Repr::Agg(_) = self.adjusted_repr(a)? {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::ArgCopy(a));
                }
            }
            with alloc = self.cap_alloc {
                self.work.0.push(Task::Eval(a));
            }
        }
        match kind {
            FnTrait::Fn | FnTrait::FnMut => with alloc = self.cap_alloc { self.work.0.push(Task::Place(callee)) },
            FnTrait::FnOnce => {
                if let Repr::Agg(_) = self.adjusted_repr(callee)? {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::ArgCopy(callee));
                    }
                }
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Eval(callee));
                }
            }
        }
        Ok(())
    }

    /// The tuple of the arguments of ground closure signature `sig`, and its output.
    fn args_tuple(&mut self, e: ExprId, sig: PTy) -> Result<(PTy, PTy), BuildError> {
        let full = |_| malformed("the ground table is full");
        let PNode::FnPtr(l, _) = self.ground_node(sig).map_err(|error| Self::ty_err(e, error))? else {
            return Err(malformed("a closure's signature that is not a fn pointer"));
        };
        let all = self.ground.view().list(l).map_err(|_| malformed("a list past the ground table"))?;
        let (&output, inputs) = all.split_last().ok_or(malformed("a closure's signature without its output"))?;
        let mut own = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            own.0.extend_from_slice(inputs);
        }
        let list = self.ground.intern_list(&own.0).map_err(full)?;
        Ok((self.ground.intern(PNode::Tuple(list)).map_err(full)?, output))
    }

    /// The instance of closure type `g`'s body: its kind's method at `[g, (A..)]`.
    fn body_instance(&mut self, e: ExprId, g: PTy, parts: Parts) -> Result<Instance, BuildError> {
        let item = self.adts.fn_trait_method(parts.kind).ok_or(BuildError::NoLangFn { expr: Some(e), name: method_name(parts.kind) })?;
        let (tuple, _) = self.args_tuple(e, parts.sig)?;
        let args = self.ground.intern_list(&[g, tuple]).map_err(|_| malformed("the ground table is full"))?;
        Ok(Instance { item, args })
    }

    /// The call `push_closure_call` set up: the environment (its address for `Fn`/`FnMut`) and
    /// the arguments on the stack, each crossing as a Rust parameter of its own.
    /// The fn pointer a closure that captures nothing coerces to (`AdjustKind::ClosureFnPointer`;
    /// the Reference, "Type coercions": "Non capturing closures to `fn` pointers"): the address
    /// of its `call_once` at `[C, (A..)]`, `before` its type. Its environment is zero-sized (the
    /// checker coerces only a closure with no capture), so `self` crosses as nothing and that
    /// function's parameters are the pointer's own: one function per closure, the same one an
    /// `FnOnce` call of it reaches (its body when the kind is `FnOnce`, else its entry).
    pub(super) fn closure_fn_addr(&mut self, e: ExprId, before: PTy) -> Result<Value, BuildError> {
        let g = self.ground_ty(before).map_err(|error| Self::ty_err(e, error))?;
        let parts = self.parts_at(e, g)?;
        let lc = self.layout(g).map_err(|error| Self::ty_err(e, error))?;
        if self.layouts.0[lc as usize].size != 0 {
            return Err(BuildError::UnsupportedType { expr: e, what: "a closure with captures coerced to a fn pointer" });
        }
        let instance = self.body_instance(e, g, Parts { kind: FnTrait::FnOnce, ..parts })?;
        Ok(self.fn_addr(instance))
    }

    pub(super) fn closure_call(&mut self, e: ExprId, callee: ExprId, written: &[ExprId]) -> Result<(), BuildError> {
        let t = self.adjusted_ty(callee)?;
        let g = self.ground_ty(t).map_err(|error| Self::ty_err(callee, error))?;
        let parts = self.parts_at(callee, g)?;
        let instance = self.body_instance(e, g, parts)?;
        let n = written.len() + 1;
        let base = self.vals.0.len().checked_sub(n).ok_or(malformed("a closure call's arguments missing from the value stack (a build bug)"))?;
        let mut reprs = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n), self.cap_alloc)
        };
        let mut passes = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n), self.cap_alloc)
        };
        match parts.kind {
            FnTrait::Fn | FnTrait::FnMut => {
                let V::Place(p, off) = self.vals.0[base] else {
                    return Err(malformed("a closure called by reference that is not a place"));
                };
                self.vals.0[base] = V::Scalar(self.address((p, off)));
                with alloc = self.cap_alloc {
                    reprs.0.push(Repr::Ptr);
                }
                with alloc = self.cap_alloc {
                    passes.0.push(self.rust_pass(Repr::Ptr)?);
                }
            }
            FnTrait::FnOnce => {
                let repr = self.repr(g).map_err(|error| Self::ty_err(callee, error))?;
                with alloc = self.cap_alloc {
                    reprs.0.push(repr);
                }
                with alloc = self.cap_alloc {
                    passes.0.push(self.pass(g, repr, Abi::Rust, None)?);
                }
            }
        }
        for &a in written {
            let t = self.adjusted_ty(a)?;
            let ga = self.ground_ty(t).map_err(|error| Self::ty_err(a, error))?;
            let repr = self.repr_at(a, t)?;
            with alloc = self.cap_alloc {
                reprs.0.push(repr);
            }
            with alloc = self.cap_alloc {
                passes.0.push(self.pass(ga, repr, Abi::Rust, None)?);
            }
        }
        let ty = self.expr_ty(e)?;
        let gr = self.ground_ty(ty).map_err(|error| Self::ty_err(e, error))?;
        let rrepr = self.repr_at(e, ty)?;
        let rpass = self.pass(gr, rrepr, Abi::Rust, None)?;
        self.call_instance(Some(e), instance, &reprs.0, &passes.0, None, rrepr, rpass)?;
        if let PNode::Never = self.node_at(e, ty)? {
            self.pop_val();
            self.unreachable_of(TrapKind::AfterDivergingCall, Some(e));
            self.dead_block();
            self.push_val(V::None, None);
        }
        Ok(())
    }

    /// The body of `closure` as its kind's method: `(env by kind, a..)`. Each captured binding
    /// lives at its field, through the field's pointer for a by-reference capture; a by-value
    /// capture of an `FnOnce` body is the body's to drop.
    ///
    /// Asked as a weaker trait's method (`which` past the kind: `call_mut` or `call_once` on an
    /// `Fn` closure, `call_once` on an `FnMut` one), it is the thin ENTRY instead
    /// (`run_entry`); asked as a stronger one it is refused: core's `Fn: FnMut: FnOnce` gives a
    /// closure only its kind's method and the weaker ones.
    pub(super) fn run_closure(&mut self, closure: ExprId, which: FnTrait) -> Result<(), BuildError> {
        let t = self.expr_ty(closure)?;
        let g = self.ground_ty(t).map_err(|error| Self::ty_err(closure, error))?;
        let parts = self.parts_at(closure, g)?;
        if which < parts.kind {
            return Err(BuildError::UnsupportedType { expr: closure, what: "a closure called through a trait stronger than its kind" });
        }
        if matches!(self.expr(closure)?, Expr::Closure { is_async: true, .. }) {
            return self.run_async_closure(closure, g, parts, which);
        }
        if which > parts.kind {
            return self.run_entry(closure, g, parts, which);
        }
        self.mark_owner_bound(closure)?;
        let (tuple, output) = self.args_tuple(closure, parts.sig)?;
        let PNode::Tuple(l) = self.ground_node(tuple).map_err(|error| Self::ty_err(closure, error))? else {
            return Err(malformed("a closure's arguments not a tuple"));
        };
        let mut inputs = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            inputs.0.extend_from_slice(self.ground.view().list(l).map_err(|_| malformed("a list past the ground table"))?);
        }
        if inputs.0.len() != self.body.params.len() {
            return Err(malformed("a closure whose signature and parameters differ in number"));
        }
        let env_repr = match parts.kind {
            FnTrait::Fn | FnTrait::FnMut => Repr::Ptr,
            FnTrait::FnOnce => self.repr(g).map_err(|error| Self::ty_err(closure, error))?,
        };
        let mut reprs = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(inputs.0.len() + 1), self.cap_alloc)
        };
        let mut passes = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(inputs.0.len() + 1), self.cap_alloc)
        };
        with alloc = self.cap_alloc {
            reprs.0.push(env_repr);
        }
        with alloc = self.cap_alloc {
            passes.0.push(match parts.kind {
                FnTrait::Fn | FnTrait::FnMut => self.rust_pass(Repr::Ptr)?,
                FnTrait::FnOnce => self.pass(g, env_repr, Abi::Rust, None)?,
            });
        }
        for &gi in inputs.0.iter() {
            let repr = self.repr(gi).map_err(|error| Self::ty_err(closure, error))?;
            with alloc = self.cap_alloc {
                reprs.0.push(repr);
            }
            with alloc = self.cap_alloc {
                passes.0.push(self.pass(gi, repr, Abi::Rust, None)?);
            }
        }
        self.ret = self.repr(output).map_err(|error| Self::ty_err(closure, error))?;
        self.ret_pass = self.pass(output, self.ret, Abi::Rust, None)?;
        let (params, rets) = self.sig_of(&passes.0, self.ret_pass);
        let own = self.b.sig(Conv::C, Variadic::No, &params.0, &rets.0);
        self.b.set_signature(own);
        let entry = self.create();
        self.reached.0[entry.index()] = true;
        self.begin(entry);
        let mut values = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(params.0.len()), self.cap_alloc)
        };
        for p in params.0.iter() {
            with alloc = self.cap_alloc {
                values.0.push(self.b.param(p.ty));
            }
        }
        let mut next = values.0.iter().copied();
        if let Pass::Ref | Pass::Memory { .. } = self.ret_pass {
            self.sret = Some(next.next().ok_or(malformed("a result pointer without its value"))?);
        }
        with alloc = self.cap_alloc {
            self.scope_marks.0.push(0);
        }
        // The environment: a pointer to it, or its value (the caller's copy, the body's own).
        let env = match self.take_passed(env_repr, passes.0[0], &mut next)? {
            V::Scalar(p) => Some((p, 0)),
            V::Place(p, off) => Some((p, off)),
            V::None => None,
            V::Unsized(..) => return Err(malformed("a closure's environment as an unsized place")),
        };
        let mut fields = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        for f in self.checked.env_fields_by::<crate::layout::BuildEnv>(closure) {
            with alloc = self.cap_alloc {
                fields.0.push(f);
            }
        }
        let mut offs = Vec::new_in(self.alloc);
        self.capture_offsets(closure, g, fields.0.len(), &mut offs)?;
        for (j, &f) in fields.0.iter().enumerate() {
            // A place below its binding (`x.a`): its uses read the field (walk/moves/env_places.rs).
            if !f.is_whole() {
                let at = env.map(|(base, off)| (base, off + offs[j] as i32));
                self.bind_env_place(closure, f, at, parts.kind)?;
                continue;
            }
            self.note_env_whole(f);
            let (p, by) = (f.base, f.how);
            // A zero-sized environment passed by value (an `FnOnce` body; the environment is
            // its captures, so each is a by-value capture of a zero-sized value: `move ||
            // marker` with `marker: PhantomData<T>` or a unit struct, as libc-adjacent
            // `OrErrno::true_val_or_errno` writes) is passed as nothing: each capture is
            // bound to its own zero-sized slot, owned as any by-value capture (its `Drop`, if
            // any, runs at the body's end). A by-reference capture is a pointer, never in a
            // zero-sized environment.
            let Some((base, off)) = env else {
                if by != CaptureKind::ByValue {
                    return Err(malformed("a by-reference capture in a zero-sized closure environment"));
                }
                self.bind(p)?;
                if parts.kind == FnTrait::FnOnce {
                    self.own(p, true)?;
                }
                continue;
            };
            let at = (base, off + offs[j] as i32);
            match by {
                CaptureKind::ByRef | CaptureKind::ByMutRef => {
                    let V::Scalar(ptr) = self.load(Repr::Ptr, at) else {
                        return Err(malformed("a capture's pointer not a scalar"));
                    };
                    self.bind_capture_at(p, (ptr, 0))?;
                }
                CaptureKind::ByValue => {
                    self.bind_capture_at(p, at)?;
                    // The variable alone (not its subpattern's bindings: each is its own capture).
                    if parts.kind == FnTrait::FnOnce {
                        self.own(p, true)?;
                    }
                }
            }
        }
        self.settle_env_places(closure)?;
        for (i, &repr) in reprs.0.iter().enumerate().skip(1) {
            let p = self.body.params[i - 1];
            match self.take_passed(repr, passes.0[i], &mut next)? {
                V::Place(at, off) if matches!(self.pat(p)?, Pat::Bind { .. }) => {
                    self.bind_at(p, (at, off))?;
                    self.own_pat(p)?;
                }
                // The parameter's own type (`|Foo { a }: &Foo| ..` is recorded at the peeled
                // one); bound and owned as a fn's parameter is (walk/matches/irrefutable.rs
                // `bind_param`: `|_: String| ..` holds its argument to the closure's end).
                v => self.bind_param(p, v, inputs.0[i - 1])?,
            }
        }
        self.walk_root()
    }

    /// Calls an `async` closure (`Expr::Closure { is_async: true, .. }`): constructs and returns
    /// its coroutine state (`PNode::Coroutine { owner, ordinal: CLOSURE_BASE + k, args }`) with
    /// the closure's captures and call arguments packed into the coroutine's unpolled `env`
    /// prefix and its tag set to `UNRESUMED`.
    ///
    /// - `FnTrait::FnOnce`: receives the closure environment BY VALUE (never delegating through
    ///   `run_entry` -> `&env`, which would drop the captures before the returned future is
    ///   polled!) and moves each capture into the coroutine state.
    /// - `FnTrait::Fn` / `FnTrait::FnMut`: receives `&env` / `&mut env` and copies the capture
    ///   pointers when every capture is held by reference; refuses by-value captures called by
    ///   reference (`CallRefFuture`).
    fn run_async_closure(&mut self, closure: ExprId, g: PTy, parts: Parts, which: FnTrait) -> Result<(), BuildError> {
        let err = |error| Self::ty_err(closure, error);
        let (tuple, output) = self.args_tuple(closure, parts.sig)?;
        let PNode::Tuple(l) = self.ground_node(tuple).map_err(err)? else {
            return Err(malformed("a closure's arguments not a tuple"));
        };
        let mut inputs = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            inputs.0.extend_from_slice(self.ground.view().list(l).map_err(|_| malformed("a list past the ground table"))?);
        }
        if inputs.0.len() != self.body.params.len() {
            return Err(malformed("a closure whose signature and parameters differ in number"));
        }
        let mut fields = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        for f in self.checked.env_fields_by::<crate::layout::BuildEnv>(closure) {
            with alloc = self.cap_alloc {
                fields.0.push(f);
            }
        }
        if which != FnTrait::FnOnce && fields.0.iter().any(|f| f.how == CaptureKind::ByValue) {
            // An `Fn` async move closure whose by-value captures are drop-free and `Freeze`
            // (zero `UnsafeCell`, never mutated, never double-dropped — e.g. a small `Copy`-like
            // enum) can soundly copy each capture from `&env` into the coroutine
            // state when the closure environment and coroutine environment hold the same type.
            let mut copyable_ref_call = parts.kind == FnTrait::Fn;
            if copyable_ref_call {
                let co_parts = self.coroutine_parts(output).map_err(err)?;
                let PNode::Tuple(co_el) = self.ground_node(co_parts.env).map_err(err)? else {
                    return Err(malformed("a coroutine environment that is not a tuple"));
                };
                let PNode::Tuple(cl_el) = self.ground_node(parts.env).map_err(err)? else {
                    return Err(malformed("a closure environment that is not a tuple"));
                };
                let mut co_tys = with alloc = self.cap_alloc {
                    crate::guarded::guard(blaze_own::cap::Vec::with_capacity(fields.0.len()), self.cap_alloc)
                };
                let mut cl_tys = with alloc = self.cap_alloc {
                    crate::guarded::guard(blaze_own::cap::Vec::with_capacity(fields.0.len()), self.cap_alloc)
                };
                let view = self.ground.view();
                let co_list = view.list(co_el).map_err(|_| malformed("a list past the ground table"))?;
                let cl_list = view.list(cl_el).map_err(|_| malformed("a list past the ground table"))?;
                if let (Some(co_slice), Some(cl_slice)) = (co_list.get(..fields.0.len()), cl_list.get(..fields.0.len())) {
                    with alloc = self.cap_alloc {
                        co_tys.0.extend_from_slice(co_slice);
                        cl_tys.0.extend_from_slice(cl_slice);
                    }
                    for (field, (&ty, &cl_ty)) in fields.0.iter().zip(co_tys.0.iter().zip(cl_tys.0.iter())) {
                        if field.how != CaptureKind::ByValue {
                            continue;
                        }
                        if cl_ty != ty || self.needs_drop(ty).map_err(err)? {
                            copyable_ref_call = false;
                            break;
                        }
                        let adts = self.adts;
                        let mut cx = LayoutCx { ground: &mut *self.ground, facts: adts.facts(), scratch: self.scratch };
                        let has_interior_mut = self.ls.interior_mut(ty, &mut cx).map_err(layout_err).map_err(err)?;
                        if has_interior_mut {
                            copyable_ref_call = false;
                            break;
                        }
                    }
                } else {
                    copyable_ref_call = false;
                }
            }
            if !copyable_ref_call {
                return Err(BuildError::Unsupported {
                    expr: closure,
                    what: "an async move closure with by-value captures called by reference (CallRefFuture)",
                });
            }
        }
        let of = crate::coroutine_of(self.ground.view(), output).ok_or(malformed("an async closure whose output is not a coroutine"))?;
        let shape = self.state_shape(closure, of)?;
        let env_repr = match which {
            FnTrait::Fn | FnTrait::FnMut => Repr::Ptr,
            FnTrait::FnOnce => self.repr(g).map_err(err)?,
        };
        let mut reprs = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(inputs.0.len() + 1), self.cap_alloc)
        };
        let mut passes = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(inputs.0.len() + 1), self.cap_alloc)
        };
        with alloc = self.cap_alloc {
            reprs.0.push(env_repr);
        }
        with alloc = self.cap_alloc {
            passes.0.push(match which {
                FnTrait::Fn | FnTrait::FnMut => self.rust_pass(Repr::Ptr)?,
                FnTrait::FnOnce => self.pass(g, env_repr, Abi::Rust, None)?,
            });
        }
        for &gi in inputs.0.iter() {
            let repr = self.repr(gi).map_err(err)?;
            with alloc = self.cap_alloc {
                reprs.0.push(repr);
            }
            with alloc = self.cap_alloc {
                passes.0.push(self.pass(gi, repr, Abi::Rust, None)?);
            }
        }
        self.ret = self.repr(output).map_err(err)?;
        let Repr::Agg(ret_l) = self.ret else {
            return Err(malformed("an async closure's coroutine state of no size"));
        };
        self.ret_pass = self.pass(output, self.ret, Abi::Rust, None)?;
        let (params, rets) = self.sig_of(&passes.0, self.ret_pass);
        let own = self.b.sig(Conv::C, Variadic::No, &params.0, &rets.0);
        self.b.set_signature(own);
        let entry = self.create();
        self.reached.0[entry.index()] = true;
        self.begin(entry);
        let mut values = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(params.0.len()), self.cap_alloc)
        };
        for p in params.0.iter() {
            with alloc = self.cap_alloc {
                values.0.push(self.b.param(p.ty));
            }
        }
        let mut next = values.0.iter().copied();
        if let Pass::Ref | Pass::Memory { .. } = self.ret_pass {
            self.sret = Some(next.next().ok_or(malformed("a result pointer without its value"))?);
        }
        with alloc = self.cap_alloc {
            self.scope_marks.0.push(0);
        }
        // The closure environment: a pointer for `Fn`/`FnMut`, or by value for `FnOnce` (spilled
        // to a temp when passed in scalar/pair registers so capture offsets can be read uniformly).
        let env = match (which, self.take_passed(env_repr, passes.0[0], &mut next)?) {
            (_, V::Unsized(..)) => return Err(malformed("a closure's environment as an unsized place")),
            (_, V::None) => None,
            (_, V::Place(p, off)) => Some((p, off)),
            (FnTrait::FnOnce, v) => {
                let tmp = self.temp(env_repr);
                self.store(v, env_repr, tmp)?;
                Some(tmp)
            }
            (_, V::Scalar(p)) => Some((p, 0)),
        };
        let at = self.temp(self.ret);
        if !fields.0.is_empty() || !inputs.0.is_empty() {
            let co_parts = self.coroutine_parts(output).map_err(err)?;
            let le = self.layout(co_parts.env).map_err(err)?;
            self.env_holds(closure, co_parts.env, fields.0.len() + inputs.0.len())?;
            let base = self.field_offset(ret_l, 0)?;
            let PNode::Tuple(el) = self.ground_node(co_parts.env).map_err(err)? else {
                return Err(malformed("a coroutine environment that is not a tuple"));
            };
            let mut co_env_tys = with alloc = self.cap_alloc {
                crate::guarded::guard(blaze_own::cap::Vec::with_capacity(fields.0.len() + inputs.0.len()), self.cap_alloc)
            };
            with alloc = self.cap_alloc {
                co_env_tys.0.extend_from_slice(self.ground.view().list(el).map_err(|_| malformed("a list past the ground table"))?);
            }
            if !fields.0.is_empty() {
                let mut offs = Vec::new_in(self.alloc);
                self.capture_offsets(closure, g, fields.0.len(), &mut offs)?;
                if let Some((env_base, env_off)) = env {
                    for j in 0..fields.0.len() {
                        let cap_repr = self.repr(co_env_tys.0[j]).map_err(err)?;
                        let src = (env_base, env_off + offs[j] as i32);
                        let dst = (at.0, at.1 + (base + self.field_offset(le, j)?) as i32);
                        let v = self.load(cap_repr, src);
                        self.store(v, cap_repr, dst)?;
                    }
                }
            }
            for k in 0..inputs.0.len() {
                let arg_v = self.take_passed(reprs.0[k + 1], passes.0[k + 1], &mut next)?;
                let dst = (at.0, at.1 + (base + self.field_offset(le, fields.0.len() + k)?) as i32);
                self.store(arg_v, reprs.0[k + 1], dst)?;
            }
        }
        let tag = self.b.iconst(shape.tag_ty, u128::from(blaze_lir::coroutine::UNRESUMED));
        self.b.store(Flags::NONE, tag, at.0, at.1 + shape.tag_offset as i32, MemAttrs::aligned(0));
        self.ret_value(V::Place(at.0, at.1))?;
        if let Some(error) = self.b.error() {
            return Err(BuildError::Lir(error.clone()));
        }
        Ok(())
    }

    /// The thin ENTRY of closure `g` as trait method `which`, weaker than its kind (codegen.md,
    /// "Closures and the Fn traits", ENTRIES): core's `trait Fn<Args>: FnMut<Args>` and `trait
    /// FnMut<Args>: FnOnce<Args>` make every `Fn` closure `FnMut` and `FnOnce` too.
    /// `call_mut(&mut self, args)` on an `Fn` closure passes its pointer on to the body;
    /// `call_once(self, args)` takes the environment by value, calls the body with its address
    /// and drops the environment after (the Reference, "Closure types", "Drop order": the
    /// captures are dropped when the closure value is). Its own instance, its own key.
    fn run_entry(&mut self, closure: ExprId, g: PTy, parts: Parts, which: FnTrait) -> Result<(), BuildError> {
        let (tuple, output) = self.args_tuple(closure, parts.sig)?;
        let PNode::Tuple(l) = self.ground_node(tuple).map_err(|error| Self::ty_err(closure, error))? else {
            return Err(malformed("a closure's arguments not a tuple"));
        };
        let mut inputs = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            inputs.0.extend_from_slice(self.ground.view().list(l).map_err(|_| malformed("a list past the ground table"))?);
        }
        let env_repr = self.repr(g).map_err(|error| Self::ty_err(closure, error))?;
        let n = inputs.0.len() + 1;
        let mut reprs = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n), self.cap_alloc)
        };
        let mut passes = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n), self.cap_alloc)
        };
        match which {
            FnTrait::Fn | FnTrait::FnMut => {
                with alloc = self.cap_alloc {
                    reprs.0.push(Repr::Ptr);
                }
                with alloc = self.cap_alloc {
                    passes.0.push(self.rust_pass(Repr::Ptr)?);
                }
            }
            FnTrait::FnOnce => {
                with alloc = self.cap_alloc {
                    reprs.0.push(env_repr);
                }
                with alloc = self.cap_alloc {
                    passes.0.push(self.pass(g, env_repr, Abi::Rust, None)?);
                }
            }
        }
        for &gi in inputs.0.iter() {
            let repr = self.repr(gi).map_err(|error| Self::ty_err(closure, error))?;
            with alloc = self.cap_alloc {
                reprs.0.push(repr);
            }
            with alloc = self.cap_alloc {
                passes.0.push(self.pass(gi, repr, Abi::Rust, None)?);
            }
        }
        self.ret = self.repr(output).map_err(|error| Self::ty_err(closure, error))?;
        self.ret_pass = self.pass(output, self.ret, Abi::Rust, None)?;
        let (params, rets) = self.sig_of(&passes.0, self.ret_pass);
        let own = self.b.sig(Conv::C, Variadic::No, &params.0, &rets.0);
        self.b.set_signature(own);
        let entry = self.create();
        self.reached.0[entry.index()] = true;
        self.begin(entry);
        let mut values = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(params.0.len()), self.cap_alloc)
        };
        for p in params.0.iter() {
            with alloc = self.cap_alloc {
                values.0.push(self.b.param(p.ty));
            }
        }
        let mut next = values.0.iter().copied();
        if let Pass::Ref | Pass::Memory { .. } = self.ret_pass {
            self.sret = Some(next.next().ok_or(malformed("a result pointer without its value"))?);
        }
        with alloc = self.cap_alloc {
            self.scope_marks.0.push(0);
        }
        // The environment: its pointer passed on, or the value taken (the caller's copy is the
        // entry's own) and its address passed.
        let owned = match (which, self.take_passed(reprs.0[0], passes.0[0], &mut next)?) {
            (_, V::Unsized(..)) => return Err(malformed("a closure's environment as an unsized place")),
            (FnTrait::FnOnce, V::Place(p, off)) => Some((p, off)),
            (FnTrait::FnOnce, v) => {
                let at = self.temp(env_repr);
                self.store(v, env_repr, at)?;
                Some(at)
            }
            (_, v) => {
                self.push_val(v, None);
                None
            }
        };
        if let Some(at) = owned {
            // Own the moved closure environment in the entry's drop scope BEFORE the call so
            // it is dropped on unwind if the inner `call`/`call_mut` panics as well as on normal
            // return (the Reference, "Closure types", "Drop order").
            if self.needs_drop(g).map_err(|error| Self::ty_err(closure, error))? {
                let l = self.layout(g).map_err(|error| Self::ty_err(closure, error))?;
                with alloc = self.cap_alloc {
                    self.scope_pats.0.push(Held::Rest { at, l, variant: None, moved: crate::walk::moves::FieldBits::EMPTY });
                }
            }
            let a = self.address(at);
            self.push_val(V::Scalar(a), None);
        }
        for i in 1..n {
            let v = self.take_passed(reprs.0[i], passes.0[i], &mut next)?;
            self.push_val(v, None);
        }
        reprs.0[0] = Repr::Ptr;
        passes.0[0] = self.rust_pass(Repr::Ptr)?;
        let instance = self.body_instance(closure, g, parts)?;
        let place = self.ref_place(instance);
        let reference = self.b.reference(RefKind::Func, place);
        let (rrepr, rpass) = (self.ret, self.ret_pass);
        self.emit_call(Callee::Direct(reference), &reprs.0, &passes.0, rrepr, rpass)?;
        let v = self.pop()?;
        if let PNode::Never = self.ground_node(output).map_err(|error| Self::ty_err(closure, error))? {
            self.unreachable_of(TrapKind::AfterDivergingCall, Some(closure));
        } else {
            // `ret_value` stores/passes `v` and then runs `drop_from(0)`, dropping `owned`.
            self.ret_value(v)?;
        }
        if let Some(error) = self.b.error() {
            return Err(BuildError::Lir(error.clone()));
        }
        Ok(())
    }

    /// The SHIM of a fn item or fn pointer `callee` as `Fn*` method `which` at `[callee,
    /// tuple]` (lib.rs `build_fn_shim`): `self` taken as `which` takes it (a pointer for `call`
    /// and `call_mut`, the value for `call_once`), then the tuple's fields, each a Rust parameter
    /// of its own (lib.rs `Abi::RustCall`). A fn item's `self` is zero-sized and ignored, and
    /// the item is called directly; a fn pointer's is loaded (through `self` for `call` and
    /// `call_mut`) and called INDIRECTLY. The fields cross to the callee as its own ABI passes
    /// its parameters, so an `extern "C"` fn item or pointer is called as C.
    fn run_fn_shim(&mut self, callee: PTy, tuple: PTy, which: FnTrait, sig: Option<&FnSig<'_>>) -> Result<(), BuildError> {
        let sig_err = |error: TyErr| match error {
            TyErr::Unsupported(what) => BuildError::UnsupportedSig { what },
            TyErr::Malformed(what) => malformed(what),
            TyErr::Other(error) => error,
        };
        let past = |_| malformed("a list past the ground table");
        let PNode::Tuple(l) = self.ground_node(tuple).map_err(sig_err)? else {
            return Err(malformed("a fn shim's arguments not a tuple"));
        };
        let mut inputs = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            inputs.0.extend_from_slice(self.ground.view().list(l).map_err(past)?);
        }
        // The direct callee (a fn item's instance) or none (a pointer), the callee's ABI, the
        // item a C refusal names, and the output.
        let (target, abi, item, output) = match self.ground_node(callee).map_err(sig_err)? {
            PNode::FnDef(item, args) => {
                let sig = sig.ok_or(malformed("a fn item's shim built without the item's signature"))?;
                if self.ground.view().list(args).map_err(past)? != self.args {
                    return Err(malformed("a fn item's shim whose instance arguments are not the item's"));
                }
                if sig.inputs.len() != inputs.0.len() {
                    return Err(malformed("a fn item's shim whose tuple and signature differ in number"));
                }
                let output = self.ground_in(sig.types, sig.output).map_err(sig_err)?;
                let abi = self.adts.abi(item).ok_or(BuildError::NoAbi { item })?;
                (Some(Instance { item, args }), abi, Some(item), output)
            }
            PNode::FnPtr(fl, header) => {
                let all = self.ground.view().list(fl).map_err(past)?;
                let (&output, ins) = all.split_last().ok_or(malformed("a fn pointer type without its output"))?;
                if ins.len() != inputs.0.len() {
                    return Err(malformed("a fn pointer's shim whose tuple and signature differ in number"));
                }
                let abi = pointer_abi(header.abi).ok_or(BuildError::UnsupportedSig {
                    what: "a fn pointer outside the Rust, rust-call and C-family calling conventions used as an `Fn*` value",
                })?;
                (None, abi, None, output)
            }
            _ => return Err(malformed("a fn shim asked of a type that is neither a fn item nor a fn pointer")),
        };
        // core's function.rs: "rust-call" is not `Fn*`-compatible; the checker never makes this.
        if abi == Abi::RustCall {
            return Err(BuildError::UnsupportedSig { what: "a \"rust-call\" function used as an `Fn*` value" });
        }
        let self_repr = match which {
            FnTrait::Fn | FnTrait::FnMut => Repr::Ptr,
            FnTrait::FnOnce => self.repr(callee).map_err(sig_err)?,
        };
        let n = inputs.0.len() + 1;
        let mut reprs = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n), self.cap_alloc)
        };
        let mut passes = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n), self.cap_alloc)
        };
        with alloc = self.cap_alloc {
            reprs.0.push(self_repr);
        }
        with alloc = self.cap_alloc {
            passes.0.push(self.rust_pass(self_repr)?);
        }
        for &gi in inputs.0.iter() {
            let repr = self.repr(gi).map_err(sig_err)?;
            with alloc = self.cap_alloc {
                reprs.0.push(repr);
            }
            with alloc = self.cap_alloc {
                passes.0.push(self.rust_pass(repr)?);
            }
        }
        self.ret = self.repr(output).map_err(sig_err)?;
        self.ret_pass = self.rust_pass(self.ret)?;
        let (params, rets) = self.sig_of(&passes.0, self.ret_pass);
        let own = self.b.sig(Conv::C, Variadic::No, &params.0, &rets.0);
        self.b.set_signature(own);
        let entry = self.create();
        self.reached.0[entry.index()] = true;
        self.begin(entry);
        let mut values = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(params.0.len()), self.cap_alloc)
        };
        for p in params.0.iter() {
            with alloc = self.cap_alloc {
                values.0.push(self.b.param(p.ty));
            }
        }
        let mut next = values.0.iter().copied();
        if let Pass::Ref | Pass::Memory { .. } = self.ret_pass {
            self.sret = Some(next.next().ok_or(malformed("a result pointer without its value"))?);
        }
        with alloc = self.cap_alloc {
            self.scope_marks.0.push(0);
        }
        // `self`: nothing to read for a fn item; the pointer's value for a fn pointer.
        let me = self.take_passed(reprs.0[0], passes.0[0], &mut next)?;
        // A tracked fn item's hidden last argument: a row of this shim's `Fn*` method's
        // definition site (walk/track_caller.rs `shim_caller_arg`). A fn pointer's target is
        // never tracked directly (reifying a tracked fn points to its `ReifyShim`, which has
        // the plain fn pointer ABI).
        let mut loc = None;
        let callee_ref = match target {
            Some(instance) => {
                loc = self.shim_caller_arg(instance)?;
                let place = self.ref_place(instance);
                Callee::Direct(self.b.reference(RefKind::Func, place))
            }
            None => {
                let p = match (which, me) {
                    (FnTrait::Fn | FnTrait::FnMut, V::Scalar(at)) => match self.load(Repr::Ptr, (at, 0)) {
                        V::Scalar(p) => p,
                        _ => return Err(malformed("a fn pointer loaded as other than a scalar")),
                    },
                    (FnTrait::FnOnce, V::Scalar(p)) => p,
                    _ => return Err(malformed("a fn pointer's `self` not passed as a pointer")),
                };
                Callee::Pointer(p)
            }
        };
        let mut treprs = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n - 1), self.cap_alloc)
        };
        let mut tpasses = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n - 1), self.cap_alloc)
        };
        for i in 1..n {
            let v = self.take_passed(reprs.0[i], passes.0[i], &mut next)?;
            self.push_val(v, None);
            with alloc = self.cap_alloc {
                treprs.0.push(reprs.0[i]);
            }
            with alloc = self.cap_alloc {
                tpasses.0.push(self.pass(inputs.0[i - 1], reprs.0[i], abi, item)?);
            }
        }
        if let Some(loc) = loc {
            // As `Walk::call_instance` passes it: one pointer, last.
            self.push_val(V::Scalar(loc), None);
            with alloc = self.cap_alloc {
                treprs.0.push(Repr::Ptr);
            }
            with alloc = self.cap_alloc {
                tpasses.0.push(track_caller::PASS);
            }
        }
        let rrepr = self.ret;
        let rpass = self.pass(output, rrepr, abi, item)?;
        self.emit_call(callee_ref, &treprs.0, &tpasses.0, rrepr, rpass)?;
        let v = self.pop()?;
        if let PNode::Never = self.ground_node(output).map_err(sig_err)? {
            self.unreachable_of(TrapKind::AfterDivergingCall, None);
        } else {
            self.ret_value(v)?;
        }
        self.check_lir_error()
    }

    fn check_lir_error(&self) -> Result<(), BuildError> {
        if let Some(error) = self.b.error() {
            return Err(BuildError::Lir(error.clone()));
        }
        Ok(())
    }

    /// The `ReifyShim` of a `#[track_caller]` fn `callee` at `self.args` (lib.rs
    /// `build_reify_shim`): takes the plain fn pointer ABI (no hidden `&Location` parameter),
    /// materializes a `Location` row for `callee`'s own definition site (`Adts::def_site`), and
    /// calls `callee` directly with that location passed last.
    fn run_reify_shim(&mut self, callee: ItemKey, sig: &FnSig<'_>) -> Result<(), BuildError> {
        let sig_err = |error: TyErr| match error {
            TyErr::Unsupported(what) => BuildError::UnsupportedSig { what },
            TyErr::Malformed(what) => malformed(what),
            TyErr::Other(error) => error,
        };
        let generics = sig.parent_count.checked_add(sig.own_count).ok_or(malformed("a generic count past u32"))?;
        if u32::try_from(self.args.len()).ok() != Some(generics) {
            return Err(malformed("a reify shim whose argument count is not its fn's generic count"));
        }
        let abi = self.adts.abi(callee).ok_or(BuildError::NoAbi { item: callee })?;
        if abi == Abi::RustCall {
            return Err(BuildError::UnsupportedSig { what: "a \"rust-call\" function taken as a fn pointer" });
        }
        let n = sig.inputs.len();
        let mut reprs = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n), self.cap_alloc)
        };
        let mut passes = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n), self.cap_alloc)
        };
        for &t in sig.inputs.iter() {
            let g = self.ground_in(sig.types, t).map_err(sig_err)?;
            let repr = self.repr(g).map_err(sig_err)?;
            let pass = self.pass(g, repr, abi, Some(callee))?;
            with alloc = self.cap_alloc {
                reprs.0.push(repr);
                passes.0.push(pass);
            }
        }
        let output = self.ground_in(sig.types, sig.output).map_err(sig_err)?;
        self.ret = self.repr(output).map_err(sig_err)?;
        self.ret_pass = self.pass(output, self.ret, abi, Some(callee))?;
        let (params, rets) = self.sig_of(&passes.0, self.ret_pass);
        let own = self.b.sig(Conv::C, Variadic::No, &params.0, &rets.0);
        self.b.set_signature(own);
        let entry = self.create();
        if let Some(slot) = self.reached.0.get_mut(entry.index()) {
            *slot = true;
        }
        self.begin(entry);
        let mut values = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(params.0.len()), self.cap_alloc)
        };
        for p in params.0.iter() {
            with alloc = self.cap_alloc {
                values.0.push(self.b.param(p.ty));
            }
        }
        let mut next = values.0.iter().copied();
        if let Pass::Ref | Pass::Memory { .. } = self.ret_pass {
            self.sret = Some(next.next().ok_or(malformed("a result pointer without its value"))?);
        }
        with alloc = self.cap_alloc {
            self.scope_marks.0.push(0);
        }
        let args = self.ground.intern_list(self.args).map_err(|_| malformed("the ground table is full"))?;
        let target = Instance { item: callee, args };
        let loc = self.reify_caller_arg(target)?;
        let callee_nounwind = self.adts.nounwind(callee) == Some(true);
        let place = self.ref_place(target);
        let callee_ref = Callee::Direct(self.b.reference(RefKind::Func, place));
        let mut treprs = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n + usize::from(loc.is_some())), self.cap_alloc)
        };
        let mut tpasses = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n + usize::from(loc.is_some())), self.cap_alloc)
        };
        for (&repr, &pass) in reprs.0.iter().zip(passes.0.iter()) {
            let v = self.take_passed(repr, pass, &mut next)?;
            self.push_val(v, None);
            with alloc = self.cap_alloc {
                treprs.0.push(repr);
                tpasses.0.push(pass);
            }
        }
        if let Some(loc) = loc {
            self.push_val(V::Scalar(loc), None);
            with alloc = self.cap_alloc {
                treprs.0.push(Repr::Ptr);
                tpasses.0.push(track_caller::PASS);
            }
        }
        let rrepr = self.ret;
        let rpass = self.ret_pass;
        self.emit_call_from(callee_ref, &treprs.0, &tpasses.0, None, callee_nounwind, rrepr, rpass)?;
        let v = self.pop()?;
        if let PNode::Never = self.ground_node(output).map_err(sig_err)? {
            self.unreachable_of(TrapKind::AfterDivergingCall, None);
        } else {
            self.ret_value(v)?;
        }
        self.check_lir_error()
    }

    /// The by-value `self` `VTableShim` for `target` (lib.rs `build_vtable_shim`): receives
    /// `(data_ptr: *mut Self, args..)` from a dynamic call (e.g. `Box<dyn FnOnce>::call_once`),
    /// reads/moves the concrete `Self` by value from `data_ptr`, and calls `target` directly.
    fn run_vtable_shim(&mut self, target: Instance, sig: Option<&FnSig<'_>>) -> Result<(), BuildError> {
        let sig_err = |error: TyErr| match error {
            TyErr::Unsupported(what) => BuildError::UnsupportedSig { what },
            TyErr::Malformed(what) => malformed(what),
            TyErr::Other(error) => error,
        };
        let past = |_| malformed("a list past the ground table");
        let is_fn_once_method = self.adts.fn_trait_method(FnTrait::FnOnce) == Some(target.item);
        let target_args = self.ground.view().list(target.args).map_err(past)?;
        let builtin_fn_once = if is_fn_once_method
            && let &[callee_ty, tuple_ty] = target_args
        {
            match self.ground_node(callee_ty).map_err(sig_err)? {
                PNode::Closure { .. } | PNode::FnDef(..) | PNode::FnPtr(..) => Some((callee_ty, tuple_ty)),
                _ => None,
            }
        } else {
            None
        };

        let mut arg_tys = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        let (self_ty, output, callee_abi, callee_item) = if let Some((callee_ty, tuple_ty)) = builtin_fn_once {
            let PNode::Tuple(tl) = self.ground_node(tuple_ty).map_err(sig_err)? else {
                return Err(malformed("a `FnOnce` vtable shim's arguments not a tuple"));
            };
            with alloc = self.cap_alloc {
                arg_tys.0.extend_from_slice(self.ground.view().list(tl).map_err(past)?);
            }
            let output = match self.ground_node(callee_ty).map_err(sig_err)? {
                PNode::Closure { .. } => {
                    let parts = self.closure_parts(callee_ty).map_err(sig_err)?;
                    let PNode::FnPtr(fl, _) = self.ground_node(parts.sig).map_err(sig_err)? else {
                        return Err(malformed("a closure's signature that is not a fn pointer"));
                    };
                    *self.ground.view().list(fl).map_err(past)?.last().ok_or(malformed("a closure's signature without its output"))?
                }
                PNode::FnDef(_, fn_args) => {
                    let sig = sig.ok_or(malformed("a fn item's vtable shim built without the item's signature"))?;
                    if self.ground.view().list(fn_args).map_err(past)? != self.args {
                        return Err(malformed("a fn item's vtable shim whose instance arguments are not the item's"));
                    }
                    self.ground_in(sig.types, sig.output).map_err(sig_err)?
                }
                PNode::FnPtr(fl, _) => {
                    *self.ground.view().list(fl).map_err(past)?.last().ok_or(malformed("a fn pointer type without its output"))?
                }
                _ => return Err(malformed("a built-in `FnOnce` vtable shim on an unexpected receiver type")),
            };
            (callee_ty, output, Abi::RustCall, None)
        } else {
            let sig = sig.ok_or(malformed("a vtable shim built without its target's signature"))?;
            let abi = self.adts.abi(target.item).ok_or(BuildError::NoAbi { item: target.item })?;
            let (&first, rest) = sig.inputs.split_first().ok_or(malformed("a by-value vtable shim target without a `self` parameter"))?;
            let self_ty = self.ground_in(sig.types, first).map_err(sig_err)?;
            let output = self.ground_in(sig.types, sig.output).map_err(sig_err)?;
            if abi == Abi::RustCall {
                let (&last, mid) = rest.split_last().ok_or(malformed("a \"rust-call\" vtable shim target without its tuple parameter"))?;
                for &t in mid {
                    with alloc = self.cap_alloc {
                        arg_tys.0.push(self.ground_in(sig.types, t).map_err(sig_err)?);
                    }
                }
                let tuple_ty = self.ground_in(sig.types, last).map_err(sig_err)?;
                let PNode::Tuple(tl) = self.ground_node(tuple_ty).map_err(sig_err)? else {
                    return Err(malformed("a \"rust-call\" vtable shim target's last parameter is not a tuple"));
                };
                with alloc = self.cap_alloc {
                    arg_tys.0.extend_from_slice(self.ground.view().list(tl).map_err(past)?);
                }
            } else {
                for &t in rest {
                    with alloc = self.cap_alloc {
                        arg_tys.0.push(self.ground_in(sig.types, t).map_err(sig_err)?);
                    }
                }
            }
            (self_ty, output, abi, Some(target.item))
        };

        let n_args = arg_tys.0.len();
        let mut arg_reprs = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n_args), self.cap_alloc)
        };
        let mut shim_passes = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(1 + n_args), self.cap_alloc)
        };
        with alloc = self.cap_alloc {
            shim_passes.0.push(self.rust_pass(Repr::Ptr)?);
        }
        for &gi in arg_tys.0.iter() {
            let repr = self.repr(gi).map_err(sig_err)?;
            let pass = self.pass(gi, repr, callee_abi, callee_item)?;
            with alloc = self.cap_alloc {
                arg_reprs.0.push(repr);
                shim_passes.0.push(pass);
            }
        }
        self.ret = self.repr(output).map_err(sig_err)?;
        self.ret_pass = self.pass(output, self.ret, callee_abi, callee_item)?;
        let (params, rets) = self.sig_of(&shim_passes.0, self.ret_pass);
        let own = self.b.sig(Conv::C, Variadic::No, &params.0, &rets.0);
        self.b.set_signature(own);
        let entry = self.create();
        if let Some(slot) = self.reached.0.get_mut(entry.index()) {
            *slot = true;
        }
        self.begin(entry);
        let mut values = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(params.0.len()), self.cap_alloc)
        };
        for p in params.0.iter() {
            with alloc = self.cap_alloc {
                values.0.push(self.b.param(p.ty));
            }
        }
        let mut next = values.0.iter().copied();
        if let Pass::Ref | Pass::Memory { .. } = self.ret_pass {
            self.sret = Some(next.next().ok_or(malformed("a result pointer without its value"))?);
        }
        with alloc = self.cap_alloc {
            self.scope_marks.0.push(0);
        }

        let V::Scalar(data_ptr) = self.take_passed(Repr::Ptr, shim_passes.0[0], &mut next)? else {
            return Err(malformed("a vtable shim's data pointer not passed as a scalar"));
        };
        let self_repr = self.repr(self_ty).map_err(sig_err)?;
        let self_pass = self.pass(self_ty, self_repr, callee_abi, callee_item)?;
        match self_repr {
            Repr::None => self.push_val(V::None, None),
            Repr::Agg(_) => self.push_val(V::Place(data_ptr, 0), None),
            scalar => {
                let v = self.load(scalar, (data_ptr, 0));
                self.push_val(v, None);
            }
        }
        for (&repr, &pass) in arg_reprs.0.iter().zip(shim_passes.0.iter().skip(1)) {
            let v = self.take_passed(repr, pass, &mut next)?;
            self.push_val(v, None);
        }
        let loc = match callee_item {
            Some(_) => self.reify_caller_arg(target)?,
            None => None,
        };
        let extra = usize::from(loc.is_some());
        let mut treprs = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(1 + n_args + extra), self.cap_alloc)
        };
        let mut tpasses = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(1 + n_args + extra), self.cap_alloc)
        };
        with alloc = self.cap_alloc {
            treprs.0.push(self_repr);
            tpasses.0.push(self_pass);
            treprs.0.extend_from_slice(&arg_reprs.0);
            tpasses.0.extend_from_slice(&shim_passes.0[1..]);
        }
        if let Some(loc) = loc {
            self.push_val(V::Scalar(loc), None);
            with alloc = self.cap_alloc {
                treprs.0.push(Repr::Ptr);
                tpasses.0.push(track_caller::PASS);
            }
        }
        let callee_nounwind = callee_item.is_some_and(|item| self.adts.nounwind(item) == Some(true));
        let place = self.ref_place(target);
        let reference = self.b.reference(RefKind::Func, place);
        let (rrepr, rpass) = (self.ret, self.ret_pass);
        self.emit_call_from(Callee::Direct(reference), &treprs.0, &tpasses.0, None, callee_nounwind, rrepr, rpass)?;
        let v = self.pop()?;
        if let PNode::Never = self.ground_node(output).map_err(sig_err)? {
            self.unreachable_of(TrapKind::AfterDivergingCall, None);
        } else {
            self.ret_value(v)?;
        }
        self.check_lir_error()
    }

    /// The test report shim of `#[test]` fn `test` (docs/plan/design/test.md, piece 8;
        /// lib.rs `build_test_report_shim`): has C `main`'s signature
    /// `extern "C" fn(argc: i32, argv: *const *const c_char) -> i32`, ignores `argc`/`argv`,
    /// calls `test()` -> `r: R`, calls `<R as Termination>::report(r)` -> `ExitCode`, and
    /// returns the status byte zero-extended to `i32` (`0` = success, non-zero = failure).
    fn run_test_report_shim(&mut self, test: ItemKey, test_sig: &FnSig<'_>, report_fn: ItemKey, report_sig: &FnSig<'_>) -> Result<(), BuildError> {
        let sig_err = |error: TyErr| match error {
            TyErr::Unsupported(what) => BuildError::UnsupportedSig { what },
            TyErr::Malformed(what) => malformed(what),
            TyErr::Other(error) => error,
        };
        let generics = test_sig.parent_count.checked_add(test_sig.own_count).ok_or(malformed("a generic count past u32"))?;
        if generics != 0 || !self.args.is_empty() {
            return Err(malformed("a test report shim whose test fn has generic parameters"));
        }
        if !test_sig.inputs.is_empty() {
            return Err(malformed("a test report shim whose test fn takes parameters"));
        }
        let test_abi = self.adts.abi(test).ok_or(BuildError::NoAbi { item: test })?;
        let output = self.ground_in(test_sig.types, test_sig.output).map_err(sig_err)?;
        let output_repr = self.repr(output).map_err(sig_err)?;
        let output_pass = self.pass(output, output_repr, test_abi, Some(test))?;

        let own = self.b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32), Param::of(Ty::PTR)], &[Param::of(Ty::I32)]);
        self.b.set_signature(own);
        self.ret = Repr::Int { ty: Ty::I32, signed: true };
        self.ret_pass = self.rust_pass(self.ret)?;

        let entry = self.create();
        if let Some(slot) = self.reached.0.get_mut(entry.index()) {
            *slot = true;
        }
        self.begin(entry);
        let _argc = self.b.param(Ty::I32);
        let _argv = self.b.param(Ty::PTR);
        with alloc = self.cap_alloc {
            self.scope_marks.0.push(0);
        }

        let test_inst = Instance { item: test, args: List::EMPTY };
        let test_loc = self.reify_caller_arg(test_inst)?;
        let test_nounwind = self.adts.nounwind(test) == Some(true);
        let test_place = self.ref_place(test_inst);
        let test_ref = Callee::Direct(self.b.reference(RefKind::Func, test_place));
        if let Some(loc) = test_loc {
            self.push_val(V::Scalar(loc), None);
            self.emit_call_from(test_ref, &[Repr::Ptr], &[track_caller::PASS], None, test_nounwind, output_repr, output_pass)?;
        } else {
            self.emit_call_from(test_ref, &[], &[], None, test_nounwind, output_repr, output_pass)?;
        }
        let r_val = self.pop()?;
        if let PNode::Never = self.ground_node(output).map_err(sig_err)? {
            self.unreachable_of(TrapKind::AfterDivergingCall, None);
            return self.check_lir_error();
        }

        let report_abi = self.adts.abi(report_fn).ok_or(BuildError::NoAbi { item: report_fn })?;
        let report_self_pass = self.pass(output, output_repr, report_abi, Some(report_fn))?;
        let exit_ty = crate::instance::ground(report_sig.types, report_sig.output, &[output], self.ground, self.scratch, self.adts.facts())
            .map_err(ground_err)
            .map_err(sig_err)?;
        let exit_repr = self.repr(exit_ty).map_err(sig_err)?;
        let exit_pass = self.pass(exit_ty, exit_repr, report_abi, Some(report_fn))?;

        let report_args = self.ground.intern_list(&[output]).map_err(|_| malformed("the ground table is full"))?;
        let report_inst = Instance { item: report_fn, args: report_args };
        let report_loc = self.reify_caller_arg(report_inst)?;
        let report_nounwind = self.adts.nounwind(report_fn) == Some(true);
        let report_place = self.ref_place(report_inst);
        let report_ref = Callee::Direct(self.b.reference(RefKind::Func, report_place));
        self.push_val(r_val, None);
        if let Some(loc) = report_loc {
            self.push_val(V::Scalar(loc), None);
            self.emit_call_from(
                report_ref,
                &[output_repr, Repr::Ptr],
                &[report_self_pass, track_caller::PASS],
                None,
                report_nounwind,
                exit_repr,
                exit_pass,
            )?;
        } else {
            self.emit_call_from(report_ref, &[output_repr], &[report_self_pass], None, report_nounwind, exit_repr, exit_pass)?;
        }
        let exit_val = self.pop()?;
        if let PNode::Never = self.ground_node(exit_ty).map_err(sig_err)? {
            self.unreachable_of(TrapKind::AfterDivergingCall, None);
            return self.check_lir_error();
        }

        let status = match (exit_val, exit_repr) {
            (V::Place(ptr, off), Repr::Agg(row)) => {
                let row_idx = usize::try_from(row).map_err(|_| malformed("a layout row past usize"))?;
                let layout_id = self.layouts.0.get(row_idx).ok_or(malformed("a layout row past the table"))?.id;
                match self.ls.get(layout_id).size {
                    1 => {
                        let V::Scalar(byte) = self.load(Repr::Int { ty: Ty::I8, signed: false }, (ptr, off)) else {
                            return Err(malformed("loading 1-byte `ExitCode` did not yield a scalar"));
                        };
                        self.b.convert(Op::Zext, Flags::NONE, Ty::I32, byte)
                    }
                    4 => {
                        let V::Scalar(word) = self.load(Repr::Int { ty: Ty::I32, signed: true }, (ptr, off)) else {
                            return Err(malformed("loading 4-byte `ExitCode` did not yield a scalar"));
                        };
                        word
                    }
                    _ => return Err(BuildError::UnsupportedSig { what: "a `Termination::report` return type whose size is neither 1 nor 4 bytes" }),
                }
            }
            (V::Scalar(val), Repr::Int { ty: Ty::I8, .. } | Repr::Bool) => self.b.convert(Op::Zext, Flags::NONE, Ty::I32, val),
            (V::Scalar(val), Repr::Int { ty: Ty::I32, .. }) => val,
            (V::None, Repr::None) => self.b.iconst(Ty::I32, 0),
            _ => return Err(BuildError::UnsupportedSig { what: "a `Termination::report` return type that is neither `ExitCode`, `u8`, nor `i32`" }),
        };
        self.b.ret(&[status]);
        self.check_lir_error()
    }

    fn witness_trampoline_pass(
        &mut self,
        from: PTys<'_>,
        sig_ty: PTy,
        concrete: PTy,
        erased_args: &[PTy],
    ) -> Result<WitnessTrampolinePass, BuildError> {
        if let Ok(PNode::Param(p)) = from.node(sig_ty) {
            return Ok(match erased_args.get(p as usize).and_then(|&arg| self.ground.view().node(arg).ok()) {
                Some(PNode::Foreign(key)) if crate::vtable::witness_byval_param_index(key).is_some() => WitnessTrampolinePass::Indirect,
                _ => WitnessTrampolinePass::Unchanged,
            });
        }
        let PNode::Adt(key, _) = self.ground_node(concrete).map_err(signature_error)? else {
            return Ok(WitnessTrampolinePass::Unchanged);
        };
        if !self.adts.adt(key).is_some_and(|adt| adt.kind == AdtKind::Enum) {
            return Ok(WitnessTrampolinePass::Unchanged);
        }
        let erased = crate::instance::ground(from, sig_ty, erased_args, self.ground, self.scratch, self.adts.facts())
            .map_err(|error| signature_error(ground_err(error)))?;
        if erased == concrete {
            return Ok(WitnessTrampolinePass::Unchanged);
        }
        let Repr::Agg(row) = self.repr(erased).map_err(signature_error)? else {
            return Ok(WitnessTrampolinePass::Unchanged);
        };
        Ok(match self.layouts.0[row as usize].shape {
            Shape::WitnessSinglePayloadEnum { .. } => WitnessTrampolinePass::Indirect,
            Shape::WitnessMultiPayloadEnum { .. } => WitnessTrampolinePass::EnumBridge(self.witness_enum_bridge(concrete)?),
            _ => WitnessTrampolinePass::Unchanged,
        })
    }

    fn witness_enum_bridge(&mut self, concrete: PTy) -> Result<WitnessEnumBridge, BuildError> {
        let PNode::Adt(key, args_list) = self.ground_node(concrete).map_err(signature_error)? else {
            return Err(malformed("a multipayload witness enum without a concrete ADT"));
        };
        let adt = self.adts.adt(key).ok_or(BuildError::NoAdt { adt: key })?;
        let mut args = Vec::new_in(self.alloc);
        args.extend_from_slice(
            self.ground.view().list(args_list).map_err(|_| malformed("a concrete enum's arguments past the type table"))?,
        );
        let id = self.ls_of(concrete).map_err(signature_error)?;
        let mut payload = |index: u32| -> Result<WitnessEnumPayload, BuildError> {
            let variant = adt.variants.get(index as usize).ok_or(malformed("a multipayload enum variant past its ADT"))?;
            let Some([field]) = adt.fields.get(variant.fields.range()) else {
                return Err(malformed("a multipayload witness enum variant without exactly one field"));
            };
            let g = crate::instance::ground(adt.types, field.ty, &args, self.ground, self.scratch, self.adts.facts())
                .map_err(|error| signature_error(ground_err(error)))?;
            let field_id = self.ls_of(g).map_err(signature_error)?;
            let field_layout = self.ls.get(field_id);
            let size = u32::try_from(field_layout.size).map_err(|_| malformed("a multipayload enum field past 4 GiB"))?;
            let concrete_offset = if size == 0 {
                0
            } else {
                let offset = self.ls.variant(id, index).and_then(|v| self.ls.field_offset(v, 0))
                    .ok_or(malformed("a multipayload enum field missing from its concrete layout"))?;
                i32::try_from(offset).map_err(|_| malformed("a concrete enum field past 2 GiB"))?
            };
            Ok(WitnessEnumPayload { size, align: field_layout.align, concrete_offset })
        };
        let payloads = [payload(0)?, payload(1)?];
        let align = payloads[0].align.max(payloads[1].align);
        let offset = 1u32.checked_shl(u32::from(align)).ok_or(malformed("a multipayload enum alignment past 4 GiB"))?;
        let size = payloads[0].size.max(payloads[1].size)
            .checked_add(offset).and_then(|size| size.checked_next_multiple_of(offset))
            .ok_or(malformed("a multipayload enum's witness layout past 4 GiB"))?;
        let offset = i32::try_from(offset).map_err(|_| malformed("a multipayload enum's witness payload past 2 GiB"))?;
        Ok(WitnessEnumBridge { id, payloads, offset, size, align })
    }

    /// Move only the active field. Concrete tag reads and writes use the layout's existing
    /// direct/niche encoding, while the witness body always uses the variant index at byte 0.
    fn bridge_witness_enum(
        &mut self,
        bridge: WitnessEnumBridge,
        concrete: Value,
        witness: Value,
        into_witness: bool,
    ) -> Result<(), BuildError> {
        let is_first = if into_witness {
            let tag = self.read_discriminant(bridge.id, (concrete, 0))?;
            let first = self.discriminant_case(bridge.id, 0)?;
            let first = self.b.iconst(Ty::I64, first);
            self.b.icmp(IntCond::Eq, tag, first)
        } else {
            let tag = self.b.load(Ty::I8, Flags::NONE, witness, 0, MemAttrs::aligned(0));
            let first = self.b.iconst(Ty::I8, 0);
            self.b.icmp(IntCond::Eq, tag, first)
        };
        let variants = [self.create(), self.create()];
        let done = self.create();
        self.br(is_first, (variants[0], &[]), (variants[1], &[]));
        for (index, (block, field)) in variants.into_iter().zip(bridge.payloads).enumerate() {
            self.begin(block);
            if field.size != 0 {
                let concrete_field = self.address((concrete, field.concrete_offset));
                let witness_field = self.address((witness, bridge.offset));
                let (dst, src) = if into_witness { (witness_field, concrete_field) } else { (concrete_field, witness_field) };
                let size = self.b.iconst(Ty::I64, u128::from(field.size));
                let mut attrs = MemAttrs::aligned(field.align);
                attrs.src_align = field.align;
                self.b.bulk(Op::Memcpy, Flags::NONE, dst, src, size, attrs);
            }
            if into_witness {
                let tag = self.b.iconst(Ty::I8, index as u128);
                self.b.store(Flags::NONE, tag, witness, 0, MemAttrs::aligned(0));
            } else {
                self.write_tag(Some(bridge.id), index as u32, (concrete, 0));
            }
            self.jump(done, &[]);
        }
        self.begin(done);
        Ok(())
    }

    fn witness_concrete_slot(&mut self, g: PTy) -> Result<Value, BuildError> {
        let id = self.ls_of(g).map_err(signature_error)?;
        let layout = self.ls.get(id);
        let size = u32::try_from(layout.size).map_err(|_| malformed("a concrete witness slot past 4 GiB"))?;
        let slot = self.b.slot(size, layout.align, SlotKind::Temp);
        Ok(self.b.slot_addr(slot))
    }

    fn witness_enum_slot(&mut self, bridge: WitnessEnumBridge) -> Value {
        let slot = self.b.slot(bridge.size, bridge.align, SlotKind::Temp);
        self.b.slot_addr(slot)
    }

    /// Spill register-passed values into the witness body's indirect ABI and append the
    /// concrete witness tables. Single-payload enums use their concrete bytes throughout.
    fn run_witness_trampoline(
        &mut self,
        owner: ItemKey,
        sig: &FnSig<'_>,
        witness_target: Instance,
        tables: &[crate::vtable::VtableRef],
    ) -> Result<(), BuildError> {
        let target = crate::witness_body_of(witness_target, self.ground.view())
            .ok_or(malformed("a witness trampoline whose target is not a WITNESS_BODY_ITEM"))?;
        let mut erased_args = Vec::new_in(self.alloc);
        erased_args.extend_from_slice(
            self.ground.view().list(target.erased_args).map_err(|_| malformed("a witness target's erased args past the ground table"))?,
        );
        with alloc = self.cap_alloc {
            self.witness_bounds_spec.0.extend_from_slice(target.bounds());
        }
        let abi = self.adts.abi(owner).ok_or(BuildError::NoAbi { item: owner })?;
        let mut concrete_inputs = Vec::with_capacity_in(sig.inputs.len(), self.alloc);
        let mut passes = Vec::with_capacity_in(sig.inputs.len(), self.alloc);
        let mut callee_passes = Vec::with_capacity_in(sig.inputs.len() + tables.len(), self.alloc);
        for &t in sig.inputs {
            let g = self.ground_in(sig.types, t).map_err(signature_error)?;
            let repr = self.repr(g).map_err(signature_error)?;
            let pass = self.pass(g, repr, abi, Some(owner))?;
            let adapt = self.witness_trampoline_pass(sig.types, t, g, &erased_args)?;
            concrete_inputs.push((g, repr, adapt));
            passes.push(pass);
            callee_passes.push(adapt.body_pass(pass));
        }
        let out_g = self.ground_in(sig.types, sig.output).map_err(signature_error)?;
        self.ret = self.repr(out_g).map_err(signature_error)?;
        self.ret_pass = self.pass(out_g, self.ret, abi, Some(owner))?;
        let out_adapt = self.witness_trampoline_pass(sig.types, sig.output, out_g, &erased_args)?;
        let callee_ret_pass = out_adapt.body_pass(self.ret_pass);
        for _ in tables {
            callee_passes.push(self.rust_pass(Repr::Ptr)?);
        }

        let (params, rets) = self.sig_of(&passes, self.ret_pass);
        let (callee_params, callee_rets) = self.sig_of(&callee_passes, callee_ret_pass);
        let own = self.b.sig(Conv::C, Variadic::No, &params.0, &rets.0);
        self.b.set_signature(own);
        self.mark_nounwind(owner, abi, true)?;
        let entry = self.create();
        self.reached.0[entry.index()] = true;
        self.begin(entry);

        let mut own_vals = Vec::with_capacity_in(params.0.len(), self.alloc);
        for p in params.0.iter() {
            own_vals.push(self.b.param(p.ty));
        }
        let mut next = own_vals.iter().copied();
        let mut call_args = Vec::with_capacity_in(callee_params.0.len(), self.alloc);
        let mut needs_call_frame = false;

        // The concrete caller's return pointer has the concrete layout. Share it directly when
        // possible and allocate a second slot only for the explicit-tag witness representation.
        let caller_sret = if matches!(self.ret_pass, Pass::Ref | Pass::Memory { .. }) {
            Some(next.next().ok_or(malformed("witness trampoline missing concrete sret param"))?)
        } else {
            None
        };
        let concrete_result = match out_adapt {
            WitnessTrampolinePass::Unchanged => caller_sret,
            _ => Some(match caller_sret {
                Some(addr) => addr,
                None => self.witness_concrete_slot(out_g)?,
            }),
        };
        let witness_result = match out_adapt {
            WitnessTrampolinePass::EnumBridge(bridge) => Some(self.witness_enum_slot(bridge)),
            _ => concrete_result,
        };
        if let Some(addr) = witness_result {
            call_args.push(addr);
        }
        needs_call_frame |= witness_result != caller_sret;

        for ((g, repr, adapt), pass) in concrete_inputs.into_iter().zip(passes.into_iter()) {
            if matches!(adapt, WitnessTrampolinePass::Unchanged) {
                let n_words = match pass {
                    Pass::Ignore => 0,
                    Pass::Scalar { .. } | Pass::Ref | Pass::Memory { .. } => 1,
                    Pass::Wide { .. } => 2,
                    Pass::Words { size } => usize::from(size > 8) + 1,
                    Pass::Hfa { count, .. } => usize::from(count),
                };
                for _ in 0..n_words {
                    call_args.push(next.next().ok_or(malformed("witness trampoline missing passthrough arg"))?);
                }
                continue;
            }
            let concrete = match pass {
                Pass::Ignore => self.witness_concrete_slot(g)?,
                _ => match self.take_passed(repr, pass, &mut next)? {
                    V::Place(ptr, 0) => ptr,
                    val => {
                        let ptr = self.witness_concrete_slot(g)?;
                        self.store(val, repr, (ptr, 0))?;
                        ptr
                    }
                },
            };
            let witness = if let WitnessTrampolinePass::EnumBridge(bridge) = adapt {
                let witness = self.witness_enum_slot(bridge);
                self.bridge_witness_enum(bridge, concrete, witness, true)?;
                witness
            } else {
                concrete
            };
            call_args.push(witness);
            needs_call_frame |= !matches!(pass, Pass::Ref | Pass::Memory { .. }) || witness != concrete;
        }

        for &table in tables {
            let vt_ptr = self.vtable_addr(table)?;
            call_args.push(vt_ptr);
        }
        let callee_sig = self.b.sig(Conv::C, Variadic::No, &callee_params.0, &callee_rets.0);
        let callee_place = self.ref_place(witness_target);
        let callee_ref = self.b.reference(RefKind::Func, callee_place);

        // Count AAPCS64/SysV GPR & FP register slots (skipping `sret` which lives in x8).
        let mut gpr_slots: usize = 0;
        let mut fp_slots: usize = 0;
        let mut has_byval = false;
        for p in callee_params.0.iter() {
            match p.kind {
                blaze_lir::func::ParamKind::Sret => continue,
                blaze_lir::func::ParamKind::Byval => {
                    has_byval = true;
                    break;
                }
                blaze_lir::func::ParamKind::Value => {}
            }
            match p.ty {
                Ty::I128 => gpr_slots += 2,
                Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64 | Ty::PTR => gpr_slots += 1,
                Ty::F16 | Ty::F32 | Ty::F64 | Ty::F128 => fp_slots += 1,
                _ => {
                    has_byval = true;
                    break;
                }
            }
        }
        if !needs_call_frame && !has_byval && gpr_slots <= 8 && fp_slots <= 8 {
            self.b.tail_call(Flags::NONE, callee_ref, callee_sig, &call_args);
        } else {
            let res = self.b.call(Flags::NONE, callee_ref, callee_sig, &call_args);
            if !matches!(out_adapt, WitnessTrampolinePass::Unchanged) {
                let concrete = concrete_result.ok_or(malformed("a witness result without its concrete buffer"))?;
                if let WitnessTrampolinePass::EnumBridge(bridge) = out_adapt {
                    let witness = witness_result.ok_or(malformed("a witness enum result without its witness buffer"))?;
                    self.bridge_witness_enum(bridge, concrete, witness, false)?;
                }
                let mut values = Vec::with_capacity_in(rets.0.len(), self.alloc);
                if caller_sret.is_none() && self.ret_pass != Pass::Ignore {
                    let value = self.load(self.ret, (concrete, 0));
                    self.pass_arg_into(value, self.ret, self.ret_pass, |v| values.push(v))?;
                }
                self.b.ret(&values);
            } else {
                match rets.0.len() {
                    0 => self.b.ret(&[]),
                    1 => self.b.ret(&[res]),
                    n => {
                        let mut rv = Vec::with_capacity_in(n, self.alloc);
                        for i in 0..n {
                            rv.push(self.b.project(res, i as u32));
                        }
                        self.b.ret(&rv);
                    }
                }
            }
        }
        self.check_lir_error()
    }
}

/// An empty check record: a shim has no body of its own, and its walk reads none.
pub(crate) fn empty_record(a: Alloc<'_>) -> Checked<'_> {
    Checked {
        types: PortableTys::new_in(a),
        expr_ty: blaze_own::Vec::new_in(a),
        pat_ty: blaze_own::Vec::new_in(a),
        local_ty: blaze_own::Vec::new_in(a),
        adjusts: blaze_own::Soa::new_in(a),
        callees: blaze_own::Soa::new_in(a),
        expr_defs: blaze_own::Soa::new_in(a),
        const_args: blaze_own::Soa::new_in(a),
        pat_const_args: blaze_own::Soa::new_in(a),
        pat_defs: blaze_own::Soa::new_in(a),
        union_pats: blaze_own::Soa::new_in(a),
        fields: blaze_own::Soa::new_in(a),
        captures: blaze_own::Soa::new_in(a),
        capture_places: blaze_own::Soa::new_in(a),
        capture_projs: blaze_own::Soa::new_in(a),
        closures: blaze_own::Soa::new_in(a),
        diags: blaze_own::Vec::new_in(a),
        why: blaze_own::Vec::new_in(a),
        reads: blaze_typeck::ReadList { rows: blaze_own::Soa::new_in(a) },
        needs: blaze_typeck::Needs::new_in(a),
        suggests: blaze_typeck::suggest::Suggests::new_in(a),
        hidden: blaze_own::Vec::new_in(a),
        promoted: blaze_own::Vec::new_in(a),
        stalled: blaze_own::Vec::new_in(a),
        coroutine_witnesses: blaze_own::Vec::new_in(a),
        awaited: blaze_own::Vec::new_in(a),
        selected: blaze_own::Vec::new_in(a),
        fru_fields: blaze_own::Soa::new_in(a),
        default_fields: blaze_own::Soa::new_in(a),
        index_mut: blaze_own::Vec::new_in(a),
        bounds_elided: blaze_own::Vec::new_in(a),
        findings: blaze_own::Vec::new_in(a),
        undecided: blaze_own::Vec::new_in(a),
        inferred_output: None,
        suspends: false,
        call_using_args: blaze_own::Vec::new_in(a),
        local_region_owners: blaze_own::Vec::new_in(a),
    }
}

/// Builds the shim of fn item or fn pointer `callee` as `Fn*` method `which` at `[callee,
/// tuple]` (lib.rs `build_fn_shim`, `Walk::run_fn_shim`). Its walk is given an empty body,
/// named by the trait method, and an empty check record: neither is read.
pub(crate) fn build_fn_shim<A: Allocator + Copy>(
    callee: PTy,
    tuple: PTy,
    which: FnTrait,
    sig: Option<&FnSig<'_>>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let owner = adts.fn_trait_method(which).ok_or(BuildError::NoLangFn { expr: None, name: method_name(which) })?;
    let checked = empty_record(subst.scratch);
    let body = empty_view(owner, checked.types.view());
    with_brand(|brand| {
        let erased = blaze_own::Erased::new(alloc);
        let balloc = BrandedAlloc::new(alloc, brand);
        let mut w = LinearGuard::new(
            Walk::new(&body, &checked, subst, adts, alloc, erased.handle(), &balloc),
            move |w| w.free(&balloc),
        );
        w.run_fn_shim(callee, tuple, which, sig)?;
        LinearGuard::dismiss(w).into_built(&balloc)
    })
}

/// Builds the `ReifyShim` of `#[track_caller]` fn `callee` (lib.rs `build_reify_shim`,
/// `Walk::run_reify_shim`). Its walk is given an empty body named by `callee` and an empty check
/// record: neither is read.
pub(crate) fn build_reify_shim<A: Allocator + Copy>(
    callee: ItemKey,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let checked = empty_record(subst.scratch);
    let body = empty_view(callee, checked.types.view());
    with_brand(|brand| {
        let erased = blaze_own::Erased::new(alloc);
        let balloc = BrandedAlloc::new(alloc, brand);
        let mut w = LinearGuard::new(
            Walk::new(&body, &checked, subst, adts, alloc, erased.handle(), &balloc),
            move |w| w.free(&balloc),
        );
        w.run_reify_shim(callee, sig)?;
        LinearGuard::dismiss(w).into_built(&balloc)
    })
}

/// Builds the by-value `self` `VTableShim` for `target` (lib.rs `build_vtable_shim`,
/// `Walk::run_vtable_shim`). Its walk is given an empty body named by `target.item` and an empty
/// check record: neither is read.
pub(crate) fn build_vtable_shim<A: Allocator + Copy>(
    target: Instance,
    sig: Option<&FnSig<'_>>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let checked = empty_record(subst.scratch);
    let body = empty_view(target.item, checked.types.view());
    with_brand(|brand| {
        let erased = blaze_own::Erased::new(alloc);
        let balloc = BrandedAlloc::new(alloc, brand);
        let mut w = LinearGuard::new(
            Walk::new(&body, &checked, subst, adts, alloc, erased.handle(), &balloc),
            move |w| w.free(&balloc),
        );
        w.run_vtable_shim(target, sig)?;
        LinearGuard::dismiss(w).into_built(&balloc)
    })
}

/// Builds the test report shim of `#[test]` fn `test` (lib.rs `build_test_report_shim`,
/// `Walk::run_test_report_shim`). Its walk is given an empty body named by `test` and an empty
/// check record: neither is read.
pub(crate) fn build_test_report_shim<A: Allocator + Copy>(
    test: ItemKey,
    test_sig: &FnSig<'_>,
    report_fn: ItemKey,
    report_sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let checked = empty_record(subst.scratch);
    let body = empty_view(test, checked.types.view());
    with_brand(|brand| {
        let erased = blaze_own::Erased::new(alloc);
        let balloc = BrandedAlloc::new(alloc, brand);
        let mut w = LinearGuard::new(
            Walk::new(&body, &checked, subst, adts, alloc, erased.handle(), &balloc),
            move |w| w.free(&balloc),
        );
        w.run_test_report_shim(test, test_sig, report_fn, report_sig)?;
        LinearGuard::dismiss(w).into_built(&balloc)
    })
}

/// Builds the 2-instruction cold witness trampoline for concrete generic `(owner, concrete_args)`
/// (Phase 2 ref/Box witness-table generics): forwards all incoming Rust ABI parameters unchanged,
/// loads `DataAddr(RefKind::Vtable, table)` for each bound in `tables`, and tail-calls the 1×
/// compiled [`crate::WITNESS_BODY_ITEM`] `witness_target` via `Op::TailCall` (falling back to
/// `Op::Call` + `Op::Return` only when total register arguments exceed 8 GPR/FP slots).
pub(crate) fn build_witness_trampoline<A: Allocator + Copy>(
    owner: ItemKey,
    sig: &FnSig<'_>,
    witness_target: Instance,
    tables: &[crate::vtable::VtableRef],
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let checked = empty_record(subst.scratch);
    let body = empty_view(owner, checked.types.view());
    with_brand(|brand| {
        let erased = blaze_own::Erased::new(alloc);
        let balloc = BrandedAlloc::new(alloc, brand);
        let mut w = LinearGuard::new(
            Walk::new(&body, &checked, subst, adts, alloc, erased.handle(), &balloc),
            move |w| w.free(&balloc),
        );
        w.run_witness_trampoline(owner, sig, witness_target, tables)?;
        LinearGuard::dismiss(w).into_built(&balloc)
    })
}

/// The body of a function the language makes, with no text of its own (a fn shim, a ctor's fn:
/// ctor_fn.rs), named by `owner`: nothing in it, so its walk reads none of it.
pub(crate) fn empty_view(owner: ItemKey, types: PTys<'_>) -> BodyView<'_> {
    BodyView {
        owner,
        edition: Edition::E2024,
        params: &[],
        root: ExprId(0),
        exprs: &[],
        expr_ranges: &[],
        pats: &[],
        pat_ranges: &[],
        stmts: &[],
        expr_lists: &[],
        pat_lists: &[],
        stmt_lists: &[],
        arms: &[],
        field_inits: &[],
        field_pats: &[],
        paths: &[],
        segments: &[],
        segment_ranges: &[],
        types,
        type_lists: &[],
        type_list_ranges: &[],
        method_name_ranges: &[],
        opt_types: &[],
        fmt_uses: &[],
        coroutine: None,
        super_lets: &[],
        asm_pieces: &[],
        asm_operands: &[],
        asm_clobbers: &[],
        asm_text: "",
        call_arg_ints: &[],
        legacy_args: &[],
        unsafe_blocks: &[],
        expr_editions: &[],
        pat_editions: &[],
        record_expr_schemas: &[],
        closure_param_regions: &[],
        loop_marks: &[],
        for_indices_loops: &[],
        mut_method_bases: &[],
        requires: &[],
        ensures: &[],
        ensures_ret: None,
        region_stmts: &[],
        with_stmts: &[],
        with_blocks: &[],
        pat_regions: &[],
        expr_regions: &[],
    }
}
