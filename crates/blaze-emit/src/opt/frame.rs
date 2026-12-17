//! AArch64 stack accounting shared by both selectors.

use blaze_code::unwind::Frame;

/// Maximum static displacement of SP from the caller's SP, including alignment slack.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct StackDrop(u32);

impl StackDrop {
    pub(super) fn bytes(self) -> u32 {
        self.0
    }
}

/// Size stored in the code record. A leaf uses the caller's SP as its origin.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct BelowFramePointer(u32);

impl BelowFramePointer {
    pub(super) fn bytes(self) -> u32 {
        self.0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct FrameLayout {
    pub(super) stack_drop: StackDrop,
    pub(super) below_fp: BelowFramePointer,
    pub(super) unwind_frame: Option<Frame>,
    // Includes the FP/LR record. Only the constructors can assemble a layout.
    pair_count: u16,
}

impl FrameLayout {
    pub(super) fn frameless() -> Self {
        Self::leaf(0)
    }

    pub(super) fn leaf(stack_drop: u32) -> Self {
        Self {
            stack_drop: StackDrop(stack_drop),
            below_fp: BelowFramePointer(stack_drop),
            unwind_frame: None,
            pair_count: 0,
        }
    }

    pub(super) fn framed(unwind_frame: Frame, local_bytes: u32, align_pad: u32) -> Option<Self> {
        // A set bit outside the ABI banks would count a pair the prologue never pushes.
        unwind_frame.word().ok()?;
        let pair_count = 1 + unwind_frame.x_pairs.count_ones() + unwind_frame.d_pairs.count_ones();
        let saved_pair_bytes = pair_count * 16;
        let stack_drop = local_bytes.checked_add(saved_pair_bytes)?.checked_add(align_pad)?;
        Some(Self {
            stack_drop: StackDrop(stack_drop),
            below_fp: BelowFramePointer(stack_drop - 16),
            unwind_frame: Some(unwind_frame),
            pair_count: u16::try_from(pair_count).ok()?,
        })
    }

    pub(super) fn pair_count(self) -> u32 {
        u32::from(self.pair_count)
    }

    /// The epilogue restores SP here before popping pairs. Leaves have no FP/LR record.
    pub(super) fn saved_below_fp(self) -> u16 {
        self.pair_count.saturating_sub(1) * 16
    }
}

#[cfg(test)]
mod tests {
    use crate::test_support::{must_ok_msg, must_some_msg};
    use super::{Frame, FrameLayout};

    #[test]
    fn leaves_measure_from_caller_sp() {
        assert_eq!(FrameLayout::frameless(), FrameLayout::leaf(0));
        for bytes in [0, 16, 8192, u32::MAX] {
            let layout = FrameLayout::leaf(bytes);
            assert_eq!(layout.unwind_frame, None);
            assert_eq!(layout.stack_drop.bytes(), bytes);
            assert_eq!(layout.below_fp.bytes(), bytes);
            assert_eq!(layout.pair_count(), 0);
            assert_eq!(layout.saved_below_fp(), 0);
        }
    }

    #[test]
    fn only_the_frame_record_sits_above_fp() {
        for x_pairs in 0..=0x1f {
            for d_pairs in 0..=0xf {
                let frame = Frame { x_pairs, d_pairs };
                let saved = must_ok_msg(u32::try_from(frame.pairs().count()), "AArch64 pair count");
                for (locals, pad) in [(0, 0), (64, 0), (4096, 240)] {
                    let layout = must_some_msg(FrameLayout::framed(frame, locals, pad), "valid frame");
                    assert_eq!(layout.unwind_frame, Some(frame));
                    assert_eq!(layout.pair_count(), saved + 1);
                    assert_eq!(u32::from(layout.saved_below_fp()), saved * 16);
                    assert_eq!(layout.below_fp.bytes(), locals + saved * 16 + pad);
                    assert_eq!(layout.stack_drop.bytes(), layout.below_fp.bytes() + 16);
                }
            }
        }
    }

    #[test]
    fn frames_reject_unencodable_pairs_and_overflow() {
        let frame = Frame { x_pairs: 1, d_pairs: 2 };
        let limit = u32::MAX - 48;
        assert_eq!(must_some_msg(FrameLayout::framed(frame, limit, 0), "fits").stack_drop.bytes(), u32::MAX);
        assert!(FrameLayout::framed(frame, limit + 1, 0).is_none());
        assert!(FrameLayout::framed(frame, limit, 1).is_none());
        assert!(FrameLayout::framed(Frame::PLAIN, u32::MAX, 0).is_none());
        assert!(FrameLayout::framed(Frame { x_pairs: 32, d_pairs: 0 }, 0, 0).is_none());
        assert!(FrameLayout::framed(Frame { x_pairs: 0, d_pairs: 16 }, 0, 0).is_none());
    }
}
