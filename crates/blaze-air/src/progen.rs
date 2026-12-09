//! Shrinkable Stage B programs and differential pipeline checks.
#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::fmt;

use blaze_lir::builder::{Builder, MemAttrs, Param, Variadic};
use blaze_lir::func::{BlockKind, Conv, FnAttrs, RefId, RefKind, RefRec};
use blaze_lir::{Flags, Func, IntCond, Op, Scalar, Ty, Value, View, verify_in};
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::interp::{EvalMem, EvalOutcome, EvalReport, SimVal, eval_stage_b, outcomes_equivalent};
use crate::opt::{
    AffineAccess, CalleeInfo, CalleeProvider, DependenceVerdict, LoopDependenceOracle,
    OutlinedHelper, SliceCalleeProvider, StageBOptConfig, StageBOptError, StageBOptStats,
    StageBPassToggles, drop_outlined_helpers, optimize_stage_b_observed,
};

pub trait ProgenSource {
    /// Select a value in `0..upper`, where `upper` is positive.
    fn choose(&mut self, upper: u64, label: &'static str) -> u64;
}

#[derive(Clone, Copy, Debug)]
pub struct SeededSource(pub u64);

impl ProgenSource for SeededSource {
    fn choose(&mut self, upper: u64, _label: &'static str) -> u64 {
        // SplitMix64, including a usable stream when seeded with zero.
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut bits = self.0;
        bits = (bits ^ (bits >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        bits = (bits ^ (bits >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (bits ^ (bits >> 31)) % upper
    }
}

#[cfg(test)]
pub struct TapeSource<'a>(pub &'a blaze_sim::Tape);

#[cfg(test)]
impl ProgenSource for TapeSource<'_> {
    fn choose(&mut self, upper: u64, label: &'static str) -> u64 {
        self.0.range(0..upper, label)
    }
}

pub struct GeneratedCase<F> {
    pub caller: F,
    pub callee: Option<F>,
    args: [SimVal; 3],
    arg_count: usize,
    buffers: [[u8; 64]; 2],
    buffer_count: usize,
}

impl<A: core::alloc::Allocator> GeneratedCase<Func<A>> {
    pub fn args(&self) -> &[SimVal] {
        &self.args[..self.arg_count]
    }

    pub fn buffers(&self) -> &[[u8; 64]] {
        &self.buffers[..self.buffer_count]
    }

    pub fn callee_entry(&self) -> Option<(RefId, CalleeInfo<'_>)> {
        self.callee.as_ref().map(|callee| {
            (RefId(0), CalleeInfo {
                name: "generated_helper",
                is_cold: false,
                is_panic: false,
                view: callee.view(),
            })
        })
    }

    /// Run the differential pipeline with this case's arguments, memory and callee directory.
    #[expect(clippy::result_large_err, reason = "a differential failure retains both fixed-size reports")]
    pub fn diff_check<D: LoopDependenceOracle, C: CalleeProvider>(
        &self,
        config: &StageBOptConfig<'_, D, C>,
        toggles: StageBPassToggles,
        alloc: Alloc<'_>,
    ) -> Result<DiffVerdict, DiffMismatch> {
        let entry = self.callee_entry();
        let oracle = &config.dependence_oracle;
        let config = StageBOptConfig {
            opt_level: config.opt_level,
            simd_width: config.simd_width,
            egraph_fuel: config.egraph_fuel,
            autovec_fuel: config.autovec_fuel,
            pgo_config: config.pgo_config,
            rust_mem_config: config.rust_mem_config,
            pgo_profile: config.pgo_profile,
            dependence_oracle: BorrowOracle(oracle),
            callees: SliceCalleeProvider { entries: entry.as_slice() },
        };
        let buffers = self.buffers.each_ref().map(|buf| buf.as_slice());
        diff_check_pipeline(self.caller.view(), self.args(), &buffers[..self.buffer_count], &config, toggles, alloc)
    }
}

struct BorrowOracle<'a, D>(&'a D);

impl<D: LoopDependenceOracle> LoopDependenceOracle for BorrowOracle<'_, D> {
    fn analyze_loop_dependence(
        &self,
        accesses: &[AffineAccess],
        vector_factor: u32,
        known_trip_count: Option<u64>,
        ptr_bits: u32,
    ) -> DependenceVerdict using alloc: Alloc<'_> {
        self.0.analyze_loop_dependence(accesses, vector_factor, known_trip_count, ptr_bits)
    }
}

impl<'a, A: core::alloc::Allocator> DropWith<Alloc<'a>> for GeneratedCase<Func<A>> {
    fn drop_with(self, _alloc: Alloc<'a>) {
        // LIR columns own their allocator.
        drop(self);
    }
}

fn finish<'a>(builder: Builder<Alloc<'a>>, alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let func = builder.finish().expect("well-formed generated Stage B");
    verify_in(func.view(), alloc).expect("verified generated Stage B");
    func
}

/// Generate one callable Stage B case. All choices, including the program shape, are tape draws.
pub fn generate_case<'a, S: ProgenSource>(src: &mut S, alloc: Alloc<'a>) -> GeneratedCase<Func<Alloc<'a>>> {
    let family = src.choose(10, "program family");
    let operand = u128::from(src.choose(256, "operand"));
    let bias = u128::from(1 + src.choose(127, "bias"));
    let algebra = [Op::Add, Op::Xor, Op::Or, Op::And, Op::Mul, Op::Sub]
        [src.choose(6, "algebra operation") as usize];
    let mut args = [SimVal::Scalar(operand), SimVal::Scalar(bias), SimVal::Uninit];
    let mut arg_count = 2;
    let mut buffers = [[0; 64]; 2];
    let mut buffer_count = 0;
    let mut callee = None;
    let mut b: Builder<Alloc<'a>> = Builder::new_in(64, alloc);
    let entry = b.create_block(BlockKind::Normal);
    let ints = [Param::of(Ty::I64); 2];
    let pointers = [Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)];
    let reduction = [Param::of(Ty::PTR), Param::of(Ty::I64)];
    let params = match family {
        1 | 2 => &reduction[..],
        3 | 4 => &pointers[..],
        _ => &ints[..],
    };
    let caller_sig = b.sig(Conv::C, Variadic::No, params, &[Param::of(Ty::I64)]);
    b.set_signature(caller_sig);
    b.begin(entry);
    let result = match family {
        0 => {
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let left = b.create_block(BlockKind::Normal);
            let right = b.create_block(BlockKind::Normal);
            let nested_yes = b.create_block(BlockKind::Normal);
            let nested_no = b.create_block(BlockKind::Normal);
            let nested_join = b.create_block(BlockKind::Normal);
            let join = b.create_block(BlockKind::Normal);
            let pred = b.icmp(IntCond::Ult, x, y);
            b.br(Flags::NONE, pred, (left, &[x]), (right, &[y]));
            b.begin(left);
            let x_left = b.param(Ty::I64);
            let sum = b.binary(Op::Add, Flags::NONE, x_left, y);
            let bits = b.binary(algebra, Flags::NONE, sum, x_left);
            let test = b.icmp(IntCond::Ne, sum, bits);
            b.br(Flags::NONE, test, (nested_yes, &[]), (nested_no, &[]));
            b.begin(nested_yes);
            let mix = b.binary(Op::Xor, Flags::NONE, bits, y);
            b.jump((nested_join, &[mix]));
            b.begin(nested_no);
            b.jump((nested_join, &[sum]));
            b.begin(nested_join);
            let left_result = b.param(Ty::I64);
            b.jump((join, &[left_result]));
            b.begin(right);
            let y_right = b.param(Ty::I64);
            let result = b.binary(Op::Add, Flags::NONE, x, y_right);
            b.jump((join, &[result]));
            b.begin(join);
            b.param(Ty::I64)
        }
        1..=4 => {
            let writes = matches!(family, 3 | 4);
            let src_ptr = b.param(Ty::PTR);
            let dst_ptr = writes.then(|| b.param(Ty::PTR));
            let len = b.param(Ty::I64);
            let count = if family == 3 {
                2 + src.choose(6, "slice length")
            } else {
                src.choose(9, "slice length")
            };
            args[0] = SimVal::Ptr { alloc: 0, offset: 0 };
            if writes {
                let (alloc_id, offset) = if family == 3 { (0, 8) } else { (1, 0) };
                args[1] = SimVal::Ptr { alloc: alloc_id, offset };
                args[2] = SimVal::Scalar(u128::from(count));
                arg_count = 3;
            } else {
                args[1] = SimVal::Scalar(u128::from(count));
            }
            buffer_count = if family == 4 { 2 } else { 1 };
            for bytes in &mut buffers[..buffer_count] {
                for elem in bytes.chunks_exact_mut(8) {
                    elem.copy_from_slice(&src.choose(256, "slice element").to_le_bytes());
                }
            }
            let capacity = if family == 3 { 7 } else { 8 };
            slice_loop(&mut b, src_ptr, dst_ptr, len, family == 1, bias, capacity)
        }
        5 => {
            let tag = b.param(Ty::I64);
            let payload = b.param(Ty::I64);
            args[0] = SimVal::Scalar(u128::from(src.choose(3, "enum tag")));
            let first = b.create_block(BlockKind::Normal);
            let second = b.create_block(BlockKind::Normal);
            let other = b.create_block(BlockKind::Normal);
            let join = b.create_block(BlockKind::Normal);
            b.switch(tag, (other, &[]), &[(0, (first, &[payload])), (1, (second, &[payload]))]);
            b.begin(first);
            let x = b.param(Ty::I64);
            let v = b.binary(Op::Add, Flags::NONE, x, tag);
            b.jump((join, &[v]));
            b.begin(second);
            let x = b.param(Ty::I64);
            let v = b.binary(Op::Mul, Flags::NONE, x, x);
            b.jump((join, &[v]));
            b.begin(other);
            let v = b.binary(Op::Xor, Flags::NONE, payload, tag);
            b.jump((join, &[v]));
            b.begin(join);
            b.param(Ty::I64)
        }
        6..=8 => {
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let (elem, lanes) = match family {
                6 => (Scalar::I32, 4),
                7 => (Scalar::I64, 2),
                _ => (Scalar::I32, 8),
            };
            let ty = Ty::vector(elem, lanes).expect("generated SIMD shape");
            let lane = src.choose(u64::from(lanes), "SIMD lane") as u32;
            let (x, y) = if elem == Scalar::I32 {
                (b.convert(Op::Trunc, Flags::NONE, Ty::I32, x),
                 b.convert(Op::Trunc, Flags::NONE, Ty::I32, y))
            } else {
                (x, y)
            };
            let a = b.convert(Op::Splat, Flags::NONE, ty, x);
            let rhs = b.convert(Op::Splat, Flags::NONE, ty, y);
            let a = b.insert(a, y, lane);
            let mixed = b.binary(algebra, Flags::NONE, a, rhs);
            let extracted = b.extract(mixed, lane);
            let sum = b.convert(Op::ReduceAdd, Flags::NONE, ty.lane(), mixed);
            let sum = b.binary(Op::Add, Flags::NONE, sum, extracted);
            if elem == Scalar::I32 { b.convert(Op::Zext, Flags::NONE, Ty::I64, sum) } else { sum }
        }
        _ => {
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let mut helper: Builder<Alloc<'a>> = Builder::new_in(64, alloc);
            let sig = helper.sig(Conv::C, Variadic::No, &ints, &[Param::of(Ty::I64)]);
            helper.set_signature(sig);
            helper.set_attrs(FnAttrs::default().with_pure());
            let entry = helper.create_block(BlockKind::Normal);
            helper.begin(entry);
            let p0 = helper.param(Ty::I64);
            let p1 = helper.param(Ty::I64);
            let payload = helper.binary(algebra, Flags::NONE, p0, p1);
            helper.ret(&[payload]);
            callee = Some(finish(helper, alloc));
            let reference = b.reference(RefKind::Func, 0);
            b.call(Flags::PURE, reference, caller_sig, &[x, y])
        }
    };
    b.ret(&[result]);
    GeneratedCase { caller: finish(b, alloc), callee, args, arg_count, buffers, buffer_count }
}

fn slice_loop(
    b: &mut Builder<Alloc<'_>>, src: Value, dst: Option<Value>, len: Value, bce: bool, bias: u128,
    capacity: u128,
) -> Value {
    let header = b.create_block(BlockKind::Normal);
    let check = b.create_block(BlockKind::Normal);
    let body = b.create_block(BlockKind::Normal);
    let trap = bce.then(|| b.create_block(BlockKind::Cold));
    let exit = b.create_block(BlockKind::Normal);
    let zero = b.iconst(Ty::I64, 0);
    let one = b.iconst(Ty::I64, 1);
    let stride = b.iconst(Ty::I64, 8);
    let bias = b.iconst(Ty::I64, bias);
    let capacity = b.iconst(Ty::I64, capacity);
    let len = b.binary(Op::Umin, Flags::NONE, len, capacity);
    b.jump((header, &[zero, zero]));
    b.begin(header);
    let index = b.param(Ty::I64);
    let sum = b.param(Ty::I64);
    let cond = b.icmp(IntCond::Ult, index, len);
    b.br(Flags::NONE, cond, (check, &[]), (exit, &[sum]));
    b.begin(check);
    if let Some(trap) = trap {
        let in_range = b.icmp(IntCond::Ult, index, len);
        b.br(Flags::NONE, in_range, (body, &[]), (trap, &[]));
        b.begin(trap);
        b.trap(101);
    } else {
        b.jump((body, &[]));
    }
    b.begin(body);
    let off = b.binary(Op::Mul, Flags::NONE, index, stride);
    let address = b.ptr_add(Flags::NONE, src, off);
    let value = b.load(Ty::I64, Flags::NONE, address, 0, MemAttrs::aligned(0));
    if let Some(dst) = dst {
        let address = b.ptr_add(Flags::NONE, dst, off);
        let value = b.binary(Op::Add, Flags::NONE, value, bias);
        b.store(Flags::NONE, value, address, 0, MemAttrs::aligned(0));
    }
    let next = b.binary(Op::Add, Flags::NONE, index, one);
    let sum = b.binary(Op::Add, Flags::NONE, sum, value);
    b.jump((header, &[next, sum]));
    b.begin(exit);
    b.param(Ty::I64)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DiffVerdict {
    pub before: EvalReport,
    pub after: EvalReport,
    pub stats: StageBOptStats,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[expect(clippy::large_enum_variant, reason = "a differential failure retains both fixed-size reports")]
pub enum DiffMismatch {
    InvalidIr(StageBOptError),
    InconclusiveInput(EvalOutcome),
    Diverged { pass: &'static str, before: EvalReport, after: EvalReport },
}

impl From<StageBOptError> for DiffMismatch {
    fn from(error: StageBOptError) -> Self {
        Self::InvalidIr(error)
    }
}

impl fmt::Display for DiffMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidIr(error) => write!(f, "{error}"),
            Self::InconclusiveInput(outcome) => write!(f, "Stage B input could not be evaluated: {outcome:?}"),
            Self::Diverged { pass, before, after } => {
                write!(f, "{pass} changed Stage B execution: {before:?} -> {after:?}")
            }
        }
    }
}

struct OutlinedCalleeProvider<'s, 'h, C> {
    helpers: &'s [OutlinedHelper<'h>],
    root_refs: &'s [RefRec],
    base: &'s C,
}

impl<C> OutlinedCalleeProvider<'_, '_, C> {
    fn helper(&self, ref_id: RefId) -> Option<CalleeInfo<'_>> {
        let helper = self.helpers.iter().find(|helper| helper.ref_id == ref_id)?;
        Some(CalleeInfo {
            name: "outlined_helper",
            is_cold: true,
            is_panic: false,
            view: helper.func.view(),
        })
    }
}

impl<C: CalleeProvider> CalleeProvider for OutlinedCalleeProvider<'_, '_, C> {
    fn lookup_callee(&self, ref_id: RefId) -> Option<CalleeInfo<'_>> {
        self.helper(ref_id).or_else(|| self.base.lookup_callee(ref_id))
    }

    fn lookup_callee_from(&self, caller: View<'_>, ref_id: RefId) -> Option<CalleeInfo<'_>> {
        if core::ptr::eq(caller.refs, self.root_refs) && let Some(helper) = self.helper(ref_id) {
            return Some(helper);
        }
        self.base.lookup_callee_from(caller, ref_id)
    }

    fn models_rust_allocators(&self) -> bool {
        self.base.models_rust_allocators()
    }
}

fn run<C: CalleeProvider>(
    view: View<'_>, args: &[SimVal], init_bufs: &[&[u8]], callees: &C, alloc: Alloc<'_>,
) -> EvalReport {
    let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
    for bytes in init_bufs {
        mem.alloc_bytes(bytes, false, 16, alloc);
    }
    eval_stage_b(view, args, &mut mem, callees, alloc)
}

#[expect(clippy::result_large_err, reason = "a differential failure retains both fixed-size reports")]
fn compare(pass: &'static str, before: EvalReport, after: EvalReport) -> Result<(), DiffMismatch> {
    if outcomes_equivalent(&before, &after) {
        Ok(())
    } else {
        Err(DiffMismatch::Diverged { pass, before, after })
    }
}

/// The invariant: an enabled Stage B pass preserves the outcome and observable memory.
/// The refinement: in per-pass mode, the first divergent checkpoint names the pass.
#[expect(clippy::result_large_err, reason = "a differential failure retains both fixed-size reports")]
pub fn diff_check_pipeline<D: LoopDependenceOracle, C: CalleeProvider>(
    view: View<'_>,
    args: &[SimVal],
    init_bufs: &[&[u8]],
    config: &StageBOptConfig<'_, D, C>,
    toggles: StageBPassToggles,
    alloc: Alloc<'_>,
) -> Result<DiffVerdict, DiffMismatch> {
    diff_check_pipeline_with(view, config, toggles, alloc, |_, view, helpers| {
        let callees = OutlinedCalleeProvider { helpers, root_refs: view.refs, base: &config.callees };
        run(view, args, init_bufs, &callees, alloc)
    })
}

#[expect(clippy::result_large_err, reason = "a differential failure retains both fixed-size reports")]
fn diff_check_pipeline_with<'a, D: LoopDependenceOracle, C: CalleeProvider>(
    view: View<'_>,
    config: &StageBOptConfig<'_, D, C>,
    toggles: StageBPassToggles,
    alloc: Alloc<'a>,
    mut evaluate: impl for<'v> FnMut(&'static str, View<'v>, &'v [OutlinedHelper<'a>]) -> EvalReport,
) -> Result<DiffVerdict, DiffMismatch> {
    verify_in(view, alloc).map_err(|error| StageBOptError::Verify { pass: "input", error })?;
    let before = evaluate("input", view, &[]);
    if matches!(
        before.outcome,
        EvalOutcome::OutOfBounds
            | EvalOutcome::OutOfFuel
            | EvalOutcome::EvalFailed(_)
            | EvalOutcome::UndefinedBehavior(_)
    ) {
        return Err(DiffMismatch::InconclusiveInput(before.outcome));
    }
    let optimized = optimize_stage_b_observed(view, config, toggles, alloc, |pass, view, helpers| {
        let after = evaluate(pass, view, helpers);
        compare(pass, before, after)
    })?;
    let helpers = LinearGuard::new(optimized.outlined_helpers, |helpers| {
        drop_outlined_helpers(helpers, alloc);
    });
    let after = evaluate("stage_b_pipeline", optimized.func.view(), helpers.as_slice());
    compare("stage_b_pipeline", before, after)?;
    Ok(DiffVerdict { before, after, stats: optimized.stats })
}

/// Structurally valid planted fault for the differential oracle.
pub struct CorruptAddToSub;

impl CorruptAddToSub {
    /// Apply the plant only when enabled.
    pub fn apply<A: core::alloc::Allocator>(func: &mut Func<A>, planted: bool) {
        if planted {
            for op in &mut func.ops {
                if *op == Op::Add as u8 {
                    *op = Op::Sub as u8;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::testing::heap;
    use blaze_sim::{Broken, Config, Planted, Tape};
    use blaze_tier::Arch;
    use crate::opt::{NoCallees, OptLevel};

    #[test]
    fn stage_b_pass_toggles_decode_environment() {
        assert_eq!(
            StageBPassToggles::from_env_values(Some("1"), Some("egraph_bce,cpu_autovec")),
            StageBPassToggles {
                verify_each_pass: true,
                disable_egraph_bce: true,
                disable_autovec: true,
                ..StageBPassToggles::default()
            },
        );
    }

    #[test]
    fn generated_stage_b_pipeline_equivalence_dst() {
        let alloc = heap().alloc();
        blaze_sim::check(Config::cases(128), |tape: &Tape| {
            let case = LinearGuard::new(generate_case(&mut TapeSource(tape), alloc), |case| {
                case.drop_with(alloc);
            });
            let toggles = StageBPassToggles { verify_each_pass: true, ..StageBPassToggles::default() };
            for arch in [Arch::Arm64, Arch::X86_64] {
                case.diff_check(&StageBOptConfig::for_arch(arch, OptLevel::O3), toggles, alloc)
                    .map_err(Broken::Oracle)?;
            }
            Ok::<(), Broken<DiffMismatch>>(())
        });
    }

    blaze_sim::plants! {
        enum ArithmeticPlant breaks DiffMismatch {
            None,
            RewriteAdd => DiffMismatch::Diverged { pass: "pgo_inline", .. },
        }
    }

    struct ArithmeticSource<'a>(TapeSource<'a>);

    impl ProgenSource for ArithmeticSource<'_> {
        fn choose(&mut self, upper: u64, label: &'static str) -> u64 {
            match label {
                "program family" => 0,
                // Force the right arm, whose result is x + y and whose y is always positive.
                "operand" => 128 + self.0.choose(upper - 128, label),
                _ => self.0.choose(upper, label),
            }
        }
    }

    /// The invariant: a verified body still has to compute the original result.
    /// The refinement: changing a reachable add to sub is attributed to the planted pass.
    #[test]
    fn the_oracle_catches_corrupt_add_to_sub() {
        let alloc = heap().alloc();
        blaze_sim::controls(Config::cases(32), |tape: &Tape, plant: ArithmeticPlant| {
            let case = LinearGuard::new(
                generate_case(&mut ArithmeticSource(TapeSource(tape)), alloc),
                |case| case.drop_with(alloc),
            );
            let toggles = StageBPassToggles { verify_each_pass: true, ..StageBPassToggles::default() };
            diff_check_pipeline_with(
                case.caller.view(), &StageBOptConfig::default(), toggles, alloc, |pass, view, helpers| {
                    if pass == "pgo_inline" && plant.has(ArithmeticPlant::RewriteAdd) {
                        let mut candidate = view.to_func_in(alloc);
                        CorruptAddToSub::apply(&mut candidate, true);
                        verify_in(candidate.view(), alloc).expect("the plant preserves structural validity");
                        let view = candidate.view();
                        let callees = OutlinedCalleeProvider { helpers, root_refs: view.refs, base: &NoCallees };
                        run(view, case.args(), &[], &callees, alloc)
                    } else {
                        let callees = OutlinedCalleeProvider { helpers, root_refs: view.refs, base: &NoCallees };
                        run(view, case.args(), &[], &callees, alloc)
                    }
                },
            ).map(|_| ()).map_err(Broken::Oracle)
        });
    }
}
