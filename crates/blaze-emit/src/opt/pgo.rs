//! Automatic per-function effort from Pareto membership and LIR control flow.
//! Profile decoding and ranking stay outside the bootstrap emitter. The CFG
//! walk and tier mapping use only LIR, core and blaze_own. Pipeline construction
//! stays with the emitter in the separate OptTier::optimizer implementation.

use core::alloc::Allocator;

use blaze_lir::View;
use blaze_own::Vec;

/// Explicit compilation effort profile for AArch64 / x86-64 `Optimizer` / `misel` emission
/// (Rule 3: never a silent fallback; callers and PGO select the tier explicitly).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EmitProfile {
    /// **Fast-tier (default for cold / unprofiled loop-free functions, `docs/plan/design/bottom.md`):**
    /// Skips all expensive LIR mid-end optimization passes (SROA/jump-threading, `aegraph`
    /// GVN/LICM/strength-reduction, auto-vectorization, GEMM/AMAC/SLP, unrolling, modulo
    /// scheduling, mach-egraph, superopt, DAG scheduling, cold splitting), uses `O(V + E)` RPO
    /// block layout (skipping Ext-TSP on both AArch64 and x86-64), skips pre-RA & post-RA `mopt`
    /// and `msched` (AArch64) and multi-instruction ISLE pattern fusion (x86-64).
    /// AArch64 and x86-64 stream eligible bodies directly to machine code. Other AArch64
    /// functions use single-pass bitmask linear-scan `mra_fast`.
    ///
    /// Preserves **100% identical runtime semantics**, AAPCS64 / SysV64 / Win64 / `InternalFast` /
    /// `ColdPreserveAll` ABI, IPRA `CallClobbers`, unwind frames, call/import sites, trap rows,
    /// and source positions.
    Fast,
    /// **Lean mid-end optimizing tier (for unprofiled static loop-bearing functions):**
    /// Runs ONLY lean linear mid-end passes (`aegraph` + LICM + BCE, plus minimal pre-`aegraph`
    /// SROA only when local slots or bulk memops exist) and full coalescing `mra` — skipping heavy
    /// PGO-only loop/vector/superopt passes (`optimize_gemm_loops`, `rewrite_local_aos_to_soa`,
    /// `interleave_amac_loops`, `swing_modulo_schedule`, 1024-enode `optimize_mach_egraph_hot`,
    /// multi-round `superopt_a64`, 8-round `auto_vectorize`/`unroll`/`rotate`, `lower_simd_idioms`,
    /// `slp_vectorize`, `unswitch_loops`, `fuse_adjacent_loops`, `interchange_and_tile_loops`,
    /// `tail_duplicate_dispatch`, `schedule_dag`, `partition_cold_blocks`, and redundant
    /// pre-`aegraph` SROA when already clean).
    MidOpt,
    /// **Full optimizing tier for Pareto-hot functions and explicit release optimization.**
    /// Runs the full 25-pass LIR mid-end (`aegraph` + LICM + BCE + loop-versioning BCE hoisting +
    /// GEMM/SME2 + unswitch + if-convert + memory LICM/DSE + AoS->SoA + loop fusion/interchange +
    /// SIMD idioms + AMAC + auto-vectorize + SLP + unroll + rotate + prefetch + SMS + tail-dup +
    /// 1024-enode `mach_egraph` + `superopt_a64` + DAG-sched + cold-split), Ext-TSP block layout,
    /// pre-RA & post-RA `mopt` + `msched`, and full coalescing/remat/cold-exit-splitting `mra`.
    Opt,
}

/// High-level optimization tier mapping CLI build modes (`--fast-dev`, cold `--bundle` /
/// `--bundle=hot`, PGO-hot functions, and `--release`) cleanly onto [`EmitProfile`]:
///
/// - [`OptTier::FastDev`]: `-O0`-equivalent fast dev codegen (`EmitProfile::Fast`). Skips all
///   expensive multi-pass optimizations (SROA, `aegraph` GVN, LICM, BCE, inlining, peephole
///   `mopt`, `msched`, Ext-TSP layout, and coalescing regalloc). Eligible AArch64 and x86-64 bodies stream
///   directly into a record. Other AArch64 bodies use the fast machine-IR pipeline.
/// - [`OptTier::Balanced`]: lean PGO-hot optimization (`EmitProfile::MidOpt`). Runs single-pass
///   `aegraph` + LICM + BCE + coalescing `mra` while skipping heavy release-only passes
///   (GEMM, AoS->SoA, AMAC, SMS, 1024-enode `mach_egraph`, `superopt_a64`, auto-vectorize).
/// - [`OptTier::Release`]: full optimizing pipeline (`EmitProfile::Opt`). Runs the complete
///   25-pass mid-end, Ext-TSP layout, pre/post-RA `mopt` + `msched`, and full coalescing `mra`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum OptTier {
    FastDev = 0,
    Balanced = 1,
    Release = 2,
}

impl OptTier {
    /// Human-readable name for telemetry, `--stats`, and `.blaze/profile.txt`.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::FastDev => "fast-dev",
            Self::Balanced => "balanced",
            Self::Release => "release",
        }
    }

    /// Maps this high-level tier to the backend [`EmitProfile`].
    #[inline]
    pub const fn emit_profile(self) -> EmitProfile {
        match self {
            Self::FastDev => EmitProfile::Fast,
            Self::Balanced => EmitProfile::MidOpt,
            Self::Release => EmitProfile::Opt,
        }
    }

    /// Maps a backend [`EmitProfile`] back to its canonical [`OptTier`].
    #[inline]
    pub const fn from_emit_profile(profile: EmitProfile) -> Self {
        match profile {
            EmitProfile::Fast => Self::FastDev,
            EmitProfile::MidOpt => Self::Balanced,
            EmitProfile::Opt => Self::Release,
        }
    }

    /// Selects the canonical [`OptTier`] for one function given build flags and PGO heat:
    /// - `--release` (without `--fast-dev`): [`OptTier::Release`]
    /// - PGO-hot functions in dev / `--bundle=all` / `--bundle=hot` / `--fast-dev`: [`OptTier::Balanced`]
    /// - Cold / non-hot functions in dev / `--bundle=all` / `--bundle=hot` / `--fast-dev`: [`OptTier::FastDev`]
    #[inline]
    pub const fn for_function(fast_dev: bool, is_release: bool, is_pgo_hot: bool) -> Self {
        if is_release && !fast_dev {
            Self::Release
        } else if is_pgo_hot {
            Self::Balanced
        } else {
            Self::FastDev
        }
    }

    /// Returns `true` iff this tier skips expensive multi-pass optimization (`OptTier::FastDev`).
    #[inline]
    pub const fn skips_heavy_opt_passes(self) -> bool {
        matches!(self, Self::FastDev)
    }
}

/// Effective compilation class after applying the build mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PgoTierClass {
    HotPgo,
    /// Also used for hot functions capped by fast-dev.
    WarmLoop,
    Cold,
}

impl PgoTierClass {
    pub const fn emit_profile(self) -> EmitProfile {
        self.opt_tier().emit_profile()
    }

    pub const fn opt_tier(self) -> OptTier {
        match self {
            Self::HotPgo => OptTier::Release,
            Self::WarmLoop => OptTier::Balanced,
            Self::Cold => OptTier::FastDev,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::HotPgo => "hot-pgo",
            Self::WarmLoop => "warm-loop",
            Self::Cold => "cold",
        }
    }
}

pub const fn classify_pareto_tier(is_pareto_hot: bool, has_loops: bool) -> PgoTierClass {
    if is_pareto_hot {
        PgoTierClass::HotPgo
    } else if has_loops {
        PgoTierClass::WarmLoop
    } else {
        PgoTierClass::Cold
    }
}

pub const fn classify_pareto_tier_for_mode(
    is_pareto_hot: bool,
    has_loops: bool,
    fast_dev: bool,
) -> PgoTierClass {
    if fast_dev && is_pareto_hot {
        PgoTierClass::WarmLoop
    } else {
        classify_pareto_tier(is_pareto_hot, has_loops)
    }
}

pub const fn automatic_emit_profile(is_pareto_hot: bool, has_loops: bool) -> EmitProfile {
    classify_pareto_tier(is_pareto_hot, has_loops).emit_profile()
}

pub const fn automatic_opt_tier(is_pareto_hot: bool, has_loops: bool, fast_dev: bool) -> OptTier {
    classify_pareto_tier_for_mode(is_pareto_hot, has_loops, fast_dev).opt_tier()
}

/// Verified LIR block IDs index the view's block table in both directions.
#[inline]
pub(super) fn for_each_succ(view: &View<'_>, block: usize, mut f: impl FnMut(usize)) {
    let Ok(src) = u32::try_from(block) else { return };
    blaze_lir::cfg::for_each_succ(view, src, |dst| {
        // The CFG walker only visits successors below view.blocks().
        f(dst as usize);
    });
}

/// Forward-only layouts are acyclic by construction. Reordered blocks can have
/// backward edges even when the CFG is acyclic.
pub(super) fn has_backward_edge(view: View<'_>) -> bool {
    for b in 0..view.blocks() {
        let Ok(b_u32) = u32::try_from(b) else {
            return true;
        };
        let mut has_backedge = false;
        blaze_lir::cfg::for_each_succ(&view, b_u32, |s| {
            if s <= b_u32 {
                has_backedge = true;
            }
        });
        if has_backedge {
            return true;
        }
    }
    false
}

/// Detect any cycle in verified LIR, including irreducible cycles. Avoid a full
/// function summary: its escape fixed point may rescan a reversed chain of
/// block arguments once per block. Kahn's algorithm visits each edge twice.
pub fn view_has_loops<A: Allocator>(view: View<'_>, alloc: &A) -> bool {
    if !has_backward_edge(view) {
        return false;
    }
    let blocks = view.blocks();
    let mut incoming = Vec::from_elem_in(0usize, blocks, alloc);
    for block in 0..blocks {
        for_each_succ(&view, block, |to| incoming[to] += 1);
    }
    let mut ready = Vec::with_capacity_in(blocks, alloc);
    for (block, &count) in incoming.iter().enumerate() {
        if count == 0 {
            ready.push(block);
        }
    }
    let mut remaining = blocks;
    while let Some(block) = ready.pop() {
        remaining -= 1;
        for_each_succ(&view, block, |to| {
            incoming[to] -= 1;
            if incoming[to] == 0 {
                ready.push(to);
            }
        });
    }
    remaining != 0
}

pub fn select_emit_profile_for_view<A: Allocator>(
    view: View<'_>,
    is_pareto_hot: bool,
    alloc: &A,
) -> EmitProfile {
    select_tier_for_view(view, is_pareto_hot, false, alloc).emit_profile()
}

pub fn select_tier_for_view<A: Allocator>(
    view: View<'_>,
    is_pareto_hot: bool,
    fast_dev: bool,
    alloc: &A,
) -> PgoTierClass {
    // Hot membership determines effort in both modes. Skip all summary work.
    let has_loops = !is_pareto_hot && view_has_loops(view, alloc);
    classify_pareto_tier_for_mode(is_pareto_hot, has_loops, fast_dev)
}

#[cfg(test)]
mod tests {
    use blaze_lir::{
        BlockKind, Flags, Ty,
        builder::{Builder, Full, Param, Variadic},
        func::Conv,
    };
    use blaze_own::testing::{FailAt, heap};

    use super::{
        EmitProfile, OptTier,
        PgoTierClass::{Cold, HotPgo, WarmLoop},
        automatic_emit_profile, automatic_opt_tier, classify_pareto_tier,
        classify_pareto_tier_for_mode, select_emit_profile_for_view, select_tier_for_view,
        view_has_loops,
    };

    #[test]
    fn automatic_tiers_cover_both_modes() {
        for (hot, loops, normal, dev) in [
            (false, false, Cold, Cold),
            (false, true, WarmLoop, WarmLoop),
            (true, false, HotPgo, WarmLoop),
            (true, true, HotPgo, WarmLoop),
        ] {
            assert_eq!(classify_pareto_tier(hot, loops), normal);
            for (fast_dev, expected) in [(false, normal), (true, dev)] {
                let (tier, profile, name) = match expected {
                    HotPgo => (OptTier::Release, EmitProfile::Opt, "hot-pgo"),
                    WarmLoop => (OptTier::Balanced, EmitProfile::MidOpt, "warm-loop"),
                    Cold => (OptTier::FastDev, EmitProfile::Fast, "cold"),
                };
                let class = classify_pareto_tier_for_mode(hot, loops, fast_dev);
                assert_eq!(class, expected);
                assert_eq!(class.as_str(), name);
                assert_eq!(class.emit_profile(), profile);
                assert_eq!(automatic_opt_tier(hot, loops, fast_dev), tier);
                if !fast_dev {
                    assert_eq!(automatic_emit_profile(hot, loops), profile);
                }
            }
        }
    }

    #[derive(Clone, Copy)]
    enum End {
        Return,
        Jump(usize),
        Branch(usize, usize),
    }

    fn check_cfg<const N: usize>(ends: [End; N], cyclic: bool) {
        let alloc = heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[]);
        b.set_signature(sig);
        let blocks = [(); N].map(|_| b.create_block(BlockKind::Normal));
        b.begin(blocks[0]);
        let cond = b.param(Ty::I1);
        for (index, end) in ends.iter().enumerate() {
            if index != 0 {
                b.begin(blocks[index]);
            }
            match *end {
                End::Return => b.ret(&[]),
                End::Jump(to) => b.jump((blocks[to], &[])),
                End::Branch(left, right) => {
                    b.br(Flags::NONE, cond, (blocks[left], &[]), (blocks[right], &[]));
                }
            }
        }
        let func = b.finish_verified().expect("valid tier selection fixture");
        let view = func.view();
        assert_eq!(view_has_loops(view, &alloc), cyclic);
        let fallback = if cyclic { WarmLoop } else { Cold };
        assert_eq!(select_emit_profile_for_view(view, false, &alloc), fallback.emit_profile());
        let hot_scratch = FailAt::never(alloc);
        assert_eq!(select_emit_profile_for_view(view, true, &hot_scratch), EmitProfile::Opt);
        for fast_dev in [false, true] {
            assert_eq!(select_tier_for_view(view, false, fast_dev, &alloc), fallback);
            let hot = if fast_dev { WarmLoop } else { HotPgo };
            assert_eq!(select_tier_for_view(view, true, fast_dev, &hot_scratch), hot);
        }
        assert_eq!(hot_scratch.seen(), 0, "hot membership must bypass CFG analysis");
    }

    #[test]
    fn zero_profile_uses_cycles_independent_of_block_order() {
        use End::{Branch, Jump, Return};

        check_cfg([Return], false);
        check_cfg([Jump(1), Branch(1, 2), Return], true);
        // Inner loop 2 -> 3 -> 2 inside outer loop 1 -> 2 -> 4 -> 1.
        check_cfg([Jump(1), Branch(2, 5), Branch(3, 4), Jump(2), Jump(1), Return], true);
        // Both arms jump backward to the diamond's join.
        check_cfg([Branch(2, 3), Return, Jump(1), Jump(1)], false);
        // Either node of the 1 <-> 2 cycle can receive the entry edge.
        check_cfg([Branch(1, 2), Branch(2, 3), Branch(1, 3), Return], true);
    }
}
