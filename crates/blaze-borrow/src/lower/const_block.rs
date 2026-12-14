//! An inline `const { .. }` block's body as a flow of its own, as a closure's body is one
//! (closure.rs), checked by the caller beside its owner's (front2 borrows_nested.rs `FlowOf`).
//!
//! THE RULE. The Reference, "Const blocks": "A const block is a variant of a block expression
//! whose body evaluates at compile-time instead of at runtime", and it "is a constant item":
//! an anonymous `const` whose initializer is the block. So, as for an item's initializer:
//!
//! - it names none of the owner's locals ("Generic parameters ... are in scope", locals are
//!   not: a use of one is the resolver's error), so its flow has NO argument and nothing of the
//!   owner's places: its locals and temporaries are its own, its moves, borrows and drops
//!   checked by the ordinary rules (a move after a move inside it is E0382);
//! - its temporaries follow the constant-initializer rules (rustc region.rs `resolve_body`: a
//!   body that is not a fn's or closure's, an inline const's included, has "temporaries in
//!   constant initializers ... extended to have 'static lifetimes, using the same syntactical
//!   rules used for let initializers"): the block's tail is an extending expression whose
//!   borrowed temporaries live for `'static` (lib.rs `STATIC_EXTENDED`), and shared borrows of
//!   promotable temporaries are promoted (`Lower::const_init`, RFC 3027): `const { &1 }` and
//!   `const { &[0u8; 4] }` are clean, `const { g(&f()) }`'s temporary still dies in the block;
//! - ITS RESULT'S REGIONS. The value is computed once, before the program runs, and interned:
//!   a reference in it points to data that lives for the whole program (an extended temporary,
//!   a promoted constant, a `static`), never to a local or temporary of the owner's or of the
//!   block's (that is the block's own finding: the temporary dies at the block's end while the
//!   result still borrows it). So each region position of the block's type is laid `'static`
//!   in the block's flow (the return place's placeholders known equal to `'static`, as a
//!   closure signature's written `'static` slot is), and the OWNER takes the value as a
//!   constant (`At::Const`, positions free: lib.rs `eval`), as a path to a `const` item.
//!   rustc lays the result's regions as external regions of the inline const (its type is part
//!   of its generic arguments, `DefiningTy::InlineConst`) and propagates what the body needs of
//!   them to the owner as closure requirements; laying them `'static` asks the same wherever
//!   only `'static` data can reach them, and MORE only where a lifetime parameter or a type
//!   parameter's placeholder of the enclosing item met in the flow may flow into a position.
//!   That case is named STRICTER ([`Form::ConstBlockResultStatic`], `Lowered::coarse`): a
//!   region finding of such a flow refuses the body by that name, never a false finding;
//! - the expression's adjustments (an autoref of the block as a method receiver, an unsize)
//!   are the owner's: the block's flow computes the unadjusted value into its return place.
//!
//! A closure inside the block is a closure of THIS flow (it may capture the block's locals,
//! never the owner's): its body is checked as its own flow (`nested_inner_first` lists it) and
//! its value made here (`closure_value`), its requirements emitted here. A const block inside
//! this one is a constant here and a flow of its own. std's `thread_local!`
//! (`LocalKey::new(const { if needs_drop::<T>() { |init| .. } else { |init| .. } })`),
//! `[const { AtomicUsize::new(0) }; N]` and `const { assert!(N.is_power_of_two()) }` (a method
//! call on a const parameter, `format_args!` in `panic!`) all lower here.
//!
//! The linearity check (linear.rs) asks for a const block's flow with its tables kept by
//! [`lower_const_block_linear`], as for a closure's (closure.rs `lower_closure_linear`).

use blaze_air::borrow::{BorrowAirBuilder, Local};
use blaze_typeck::{BodyView, Checked, Expr, ExprId, ItemKey, List};
use core::alloc::Allocator;

use crate::lower::{Facts, Form, Lower, LowerFacts, Lowered, Refusal, Region, Task, TyD, range_of};

/// The body of inline const block `block` (an `Expr::ConstBlock` of `body`) as its own flow:
/// no argument, its return place the block's type with each position `'static` (module doc).
/// The owner's flow takes the block's value as a constant only under facts that say every such
/// body is checked ([`Facts::const_block_bodies_checked`]); this is the check.
pub fn lower_const_block<A: Allocator + Copy, F: LowerFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    block: ExprId,
    facts: &F,
    alloc: A,
) -> Result<Lowered<A>, Refusal> {
    let range = range_of(body, block);
    let mut l = const_block_walk::<A, F, crate::lower::one_call::Production>(body, ck, block, facts, facts.from_trait(), false, alloc)?;
    let stats = l.stats;
    let b = core::mem::replace(&mut l.b, BorrowAirBuilder::new_in(1, 0, alloc));
    let flow = b.finish().map_err(|_| Refusal { form: Form::Builder, range })?;
    l.verify_copy_unknown(&flow)?;
    let params = core::mem::replace(&mut l.param_origs, blaze_own::Vec::new_in(alloc));
    Ok(Lowered { flow, stats, params, coarse: l.coarse.get() })
}

/// Const block `block`'s body lowered as [`lower_const_block`] lowers it, with the linearity
/// check's tables kept (linear.rs `check_linear`, as closure.rs `lower_closure_linear` keeps a
/// closure's): the lowering and its flow.
pub(crate) fn lower_const_block_linear<'b, 'c, A: Allocator + Copy, F: Facts>(
    body: &'b BodyView<'b>,
    ck: &'c Checked<'c>,
    block: ExprId,
    facts: &'b F,
    alloc: A,
) -> Result<(blaze_own::Box<Lower<'b, 'c, F, A, crate::lower::one_call::Production>, A>, blaze_air::borrow::BorrowAir<A>), Refusal> {
    let range = range_of(body, block);
    let mut l = const_block_walk::<A, F, crate::lower::one_call::Production>(body, ck, block, facts, None, true, alloc)?;
    let b = core::mem::replace(&mut l.b, BorrowAirBuilder::new_in(1, 0, alloc));
    let flow = b.finish().map_err(|_| Refusal { form: Form::Builder, range })?;
    Ok((l, flow))
}

/// The walk of const block `block`'s body (`Lower::run_const_block`), the lowering kept with its
/// flow still in its builder. `lin`: the linearity check's tables on (`Lower::lin`).
fn const_block_walk<'b, 'c, A: Allocator + Copy, F: Facts, R: crate::lower::one_call::CallRule>(
    body: &'b BodyView<'b>,
    ck: &'c Checked<'c>,
    block: ExprId,
    facts: &'b F,
    from_trait: Option<ItemKey>,
    lin: bool,
    alloc: A,
) -> Result<blaze_own::Box<Lower<'b, 'c, F, A, R>, A>, Refusal> {
    let range = range_of(body, block);
    let (stmts, tail) = match body.exprs.get(block.ix()) {
        Some(Expr::ConstBlock { stmts, tail, .. }) => (*stmts, *tail),
        _ => return Err(Refusal { form: Form::Malformed, range }),
    };
    let mut l: blaze_own::Box<Lower<'b, 'c, F, A, R>, A> = Lower::new_nested(body, ck, facts, block, alloc);
    l.from_trait = from_trait;
    if lin {
        l.lin = Some(crate::lower::linear::Hooks::new_in(alloc));
    }
    l.run_const_block(block, stmts, tail)?;
    Ok(l)
}

impl<F: Facts, A: Allocator + Copy, R: crate::lower::one_call::CallRule> Lower<'_, '_, F, A, R> {
    /// The flow of const block `block` (`stmts`, then `tail`): entry, the return place of the
    /// block's own (unadjusted) type with every position `'static`, the constant-initializer
    /// temporary rules on, the block lowered as a block, its value assigned to the return place
    /// (`RootEnd`). The module doc says why each.
    fn run_const_block(&mut self, block: ExprId, stmts: List, tail: Option<ExprId>) -> Result<(), Refusal> {
        let entry = self.b.block();
        self.ret_block = self.b.block();
        self.b.start(entry);
        self.scope_marks.push(0);
        self.scope_temps.push((self.temps.len() as u32, self.temp_marks.len() as u32));
        let rt = TyD::of(self.expr_ty(block)?);
        self.new_local_with(rt, true, Some(Local(0)), block)?;
        let (start, n) = self.local_origs[0];
        if n > 0 {
            let st = self.universal(Region::Static);
            for k in start..start + n {
                let o = self.origs[k as usize];
                self.b.known(o, st);
                self.b.known(st, o);
            }
        }
        // rustc region.rs `resolve_body` for a body that is no fn's: the initializer (here the
        // block, so its tail) is an extending expression, its borrowed temporaries `'static`.
        self.const_init = true;
        if let Some(t) = tail {
            self.mark_extended(t, crate::lower::STATIC_EXTENDED)?;
        }
        self.tasks.push(Task::RootEnd(block));
        self.eval_block(block, stmts, tail)?;
        let body = self.body;
        let fuel = 32 * (body.exprs.len() + body.pats.len() + body.stmts.len()) as u64 + 256;
        let mut steps = 0u64;
        while let Some(t) = self.tasks.pop() {
            steps += 1;
            if steps > fuel {
                return self.refuse(Form::Bound, block);
            }
            self.step(t)?;
        }
        // A placeholder of the enclosing item met in the flow (a lifetime parameter, a type
        // parameter's `ρ_P`) may flow into a `'static` result position where Rust would ask
        // only what the owner chooses: the stricter reading, named (module doc).
        let owner_placeholder = self.uni.iter().any(|&(r, _)| matches!(r, Region::Param(_))) || !self.param_origs.is_empty();
        if n > 0 && owner_placeholder {
            self.coarse_step(Form::ConstBlockResultStatic, block);
        }
        Ok(())
    }
}
