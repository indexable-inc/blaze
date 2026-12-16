//! Automatic per-function effort from Pareto membership and LIR control flow.
//! Profile decoding and ranking stay outside the bootstrap emitter.

use core::alloc::Allocator;

use blaze_lir::View;
use blaze_own::Vec;

use super::{EmitProfile, OptTier, has_backward_edge, lir_helpers::for_each_succ};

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
