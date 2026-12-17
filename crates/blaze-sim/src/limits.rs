//! Drawn limits and typed reach points (D165, "a limit is a value a simulation draws").
//!
//! The class this closes: a cap written as a `pub const` that the sans-IO core reads directly,
//! so no tape can lower it and no case reaches the far side of it. Eighty-nine store simulations
//! passed that way, and the first real run on a large project committed a manifest its own reader
//! refused.
//!
//! # The pattern
//!
//! A component's caps are the fields of ONE struct, its limits, with the shipped values as one
//! constant instance and no `cfg(test)` variant. The core takes the struct as a value (from its
//! constructor's options), never a constant. A simulation draws the struct with
//! [`Tape::limits`], each field by [`Tape::limit`], which is biased hard to the smallest legal
//! value and the boundaries, and gives the shipped value now and then, so most cases run at caps
//! of 1 to 3 and the shipped value is still one of the draws:
//!
//! ```ignore
//! // In the component (production code):
//! #[derive(Clone, Copy, PartialEq, Eq, Debug)]
//! pub struct LogLimits { pub most_records: usize }
//! impl LogLimits { pub const SHIPPED: LogLimits = LogLimits { most_records: 4096 }; }
//!
//! // In its tests:
//! impl blaze_sim::Limits for LogLimits {
//!     const SHIPPED: LogLimits = LogLimits::SHIPPED;
//!     fn draw(tape: &Tape) -> LogLimits {
//!         LogLimits { most_records: tape.limit(LogLimits::SHIPPED.most_records, 1, "most records") }
//!     }
//! }
//! ```
//!
//! A reach point at each limit says the run got there: an enum per component declared with
//! [`points!`](crate::points), noted with [`Tape::reach`] where the case sees the cap hit (the
//! core answered "full"), and required with [`Config::must_reach_points`], so a run in which no
//! passing case hit the cap fails by the point's name (`Verdict::Unreached`) instead of passing
//! without having tested it. The worked example is `src/tests/limits.rs`.
//!
//! [`Tape::limits`]: crate::tape::Tape::limits
//! [`Tape::limit`]: crate::tape::Tape::limit
//! [`Tape::reach`]: crate::tape::Tape::reach
//! [`Config::must_reach_points`]: crate::search::Config::must_reach_points

#![blaze::sans_io]

use core::fmt::Debug;

use crate::tape::Tape;

/// A component's caps as one value: the fields are the caps, [`Limits::SHIPPED`] the values
/// shipped, and [`Limits::draw`] the simulation's draw of each field by [`Tape::limit`]. The
/// impl lives in the component's tests, beside its simulation; the component itself names its
/// own `SHIPPED` constant and takes the struct as a value.
pub trait Limits: Copy + Debug {
    /// The values the component ships with: one draw among the others.
    const SHIPPED: Self;
    /// Every field drawn with [`Tape::limit`] between its smallest legal value and its shipped one.
    fn draw(tape: &Tape) -> Self;
}

/// A reach point's identity: the path of its variant (`module::Enum::Variant`), made by
/// [`points!`](crate::points) and by nothing else, so a point is never a string a person typed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PointId {
    path: &'static str,
}

impl PointId {
    /// For [`points!`](crate::points) alone: the id of the variant at `path`, which the macro
    /// writes from `module_path!()` and the variant's tokens.
    #[doc(hidden)]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn from_points_macro(path: &'static str) -> PointId {
        PointId { path }
    }

    /// The variant's path: what a report prints of a point no case reached.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn path(self) -> &'static str {
        self.path
    }
}

/// The reach points of one component: an enum declared with [`points!`](crate::points), which
/// writes this impl. `ALL` is every variant and `IDS` their ids, in declaration order.
pub trait Point: Copy + Eq + Debug + 'static {
    const ALL: &'static [Self];
    /// The ids of `ALL`: what [`Config::must_reach_points`] takes to require every point.
    ///
    /// [`Config::must_reach_points`]: crate::search::Config::must_reach_points
    const IDS: &'static [PointId];
    /// This point's id.
    fn id(self) -> PointId;
}

/// Declares a component's reach points as an enum and implements [`Point`] for it, with an
/// inherent `const fn id(self) -> PointId` for constant contexts:
///
/// ```ignore
/// blaze_sim::points! {
///     /// Where the log's simulation has to get.
///     pub(crate) enum LogPoint {
///         /// A push was refused: the log was at its drawn cap.
///         Full,
///         /// The case ran with the shipped limits.
///         AtShippedCap,
///     }
/// }
/// const REACH: &[blaze_sim::PointId] = &[LogPoint::Full.id()];
/// // or every point: Config::cases(256).must_reach_points(<LogPoint as Point>::IDS)
/// ```
///
/// The enum derives `Clone, Copy, PartialEq, Eq, Debug`; write no derive of those.
#[macro_export]
macro_rules! points {
    (
        $(#[$meta:meta])*
        $vis:vis enum $name:ident {
            $( $(#[$vmeta:meta])* $variant:ident ),+ $(,)?
        }
    ) => {
        $(#[$meta])*
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        $vis enum $name {
            $( $(#[$vmeta])* $variant, )+
        }

        impl $name {
            /// This point's id: its variant's path. (Used by the `Point` impl below, so never dead.)
            $vis const fn id(self) -> $crate::PointId {
                match self {
                    $( $name::$variant => $crate::PointId::from_points_macro(concat!(
                        module_path!(), "::", stringify!($name), "::", stringify!($variant)
                    )), )+
                }
            }
        }

        impl $crate::Point for $name {
            const ALL: &'static [$name] = &[$($name::$variant),+];
            const IDS: &'static [$crate::PointId] = &[$($name::$variant.id()),+];

            fn id(self) -> $crate::PointId {
                $name::id(self)
            }
        }
    };
}

/// The kinds of `Tape::limit`'s choice: sixteen, so the choice is one `below(16)`.
pub(crate) const LIMIT_KINDS: u64 = 16;

/// The value of a limit of kind `kind` (below [`LIMIT_KINDS`]) between `smallest` and `shipped`
/// on the ordered line (`smallest < shipped`), or `None` for the kind that draws uniformly (a
/// second choice, `Tape::limit`'s). Seven kinds in sixteen are the smallest legal value (the calm
/// one among them), four the next value up, two the one above that, one uniform, two the shipped
/// value: the boundaries first, the shipped value now and then.
#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
pub(crate) fn limit_of_kind(kind: u64, smallest: u128, shipped: u128) -> Option<u128> {
    match kind {
        0..=6 => Some(smallest),
        7..=10 => Some(smallest.saturating_add(1).min(shipped)),
        11..=12 => Some(smallest.saturating_add(2).min(shipped)),
        13 => None,
        _ => Some(shipped),
    }
}

/// The kinds of `Tape::tiny_cap`'s choice: sixteen, so the choice is one `below(16)`.
pub(crate) const TINY_CAP_KINDS: u64 = 16;

/// How `Tape::tiny_cap` resolves a drawn kind into a boundary-crossing cap inside `min..=max`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TinyCapChoice {
    /// A fixed boundary value (calm `min`, `min + 1`, `2x`, `4x`, or `max`).
    Fixed(u128),
    /// Draw across logarithmic / power-of-two scales inside `min..=max` so byte caps like
    /// `64..=4096` reliably exercise `64`, `128`, `256`, `512`, `1 KiB`, `2 KiB`, and `4 KiB`.
    LogScale,
    /// Draw uniformly across `min..=max`.
    Uniform,
}

/// Maps `kind` (below [`TINY_CAP_KINDS`]) into a hostile-scale cap choice in `min..=max`
/// (`min < max`). Calm (`0`) is `min`, so shrinking converges to the tightest failing cap.
#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
pub(crate) fn tiny_cap_of_kind<T: crate::tape::Int>(kind: u64, min: u128, max: u128) -> TinyCapChoice {
    match kind {
        0..=4 => TinyCapChoice::Fixed(min),
        5..=7 => TinyCapChoice::Fixed(min.saturating_add(1).min(max)),
        8..=11 => {
            // Only scale the distance above zero. Multiplying the ordered value
            // itself also multiplies the signed type's bias and saturates to max.
            let zero = if T::SIGNED { crate::tape::SIGN } else { 0 };
            let positive = min.saturating_sub(zero);
            let step = if kind < 10 { positive.max(2) } else { positive.saturating_mul(3).max(3) };
            TinyCapChoice::Fixed(min.saturating_add(step).min(max))
        }
        12..=13 => TinyCapChoice::LogScale,
        14 => TinyCapChoice::Uniform,
        _ => TinyCapChoice::Fixed(max),
    }
}

/// Draws a hostile-scale tiny cap inside `min..=max` biased toward tight boundaries (`min`,
/// `min + 1`, `2 * min`, `4 * min`, logarithmic/power-of-two steps, and `max`) so every DST seed
/// crosses rollovers, multi-segment splits, evictions, and compactions.
///
/// Shorthand for [`Tape::tiny_cap`].
pub fn tiny_cap<T: crate::tape::Int>(tape: &Tape, min: T, max: T, label: &'static str) -> T {
    tape.tiny_cap(min, max, label)
}

/// Reusable hostile-scale limits bundle for bounded storage, segmented logs, rings, caches, and
/// batchers.
///
/// Production caps (such as a 4 GiB segment or 4096-slot cache) are almost never crossed by a
/// short simulation; drawing [`SimLimits`] via [`SimLimits::draw_hostile`] or [`Tape::limits`]
/// biases caps down to tiny boundary-crossing values (`64 B..=4 KiB` bytes, `1..=4` slots) so
/// every DST seed exercises rollovers, splits, evictions, and compactions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SimLimits {
    /// Max bytes per segment / WAL / slab before rollover (`64..=4096` in hostile mode).
    pub segment_bytes: u64,
    /// Max live segments / rings retained before eviction or compaction (`1..=4` in hostile mode).
    pub max_segments: usize,
    /// Max items buffered in one flush / compaction batch (`1..=4` in hostile mode).
    pub batch_items: usize,
    /// Max entries held in an in-memory index / cache before eviction (`1..=4` in hostile mode).
    pub cache_slots: usize,
}

impl SimLimits {
    /// Tightest legal hostile-scale limits (what the calm tape draws).
    pub const HOSTILE_MIN: SimLimits =
        SimLimits { segment_bytes: 64, max_segments: 1, batch_items: 1, cache_slots: 1 };

    /// Upper bound of the default hostile-scale range (`64 B..=4 KiB`, `1..=4` slots).
    pub const HOSTILE_MAX: SimLimits =
        SimLimits { segment_bytes: 4096, max_segments: 4, batch_items: 4, cache_slots: 4 };

    /// Representative production-scale limits (4 GiB segment cap, 64 segments, 1024-item batch,
    /// 4096 cache slots) exercised on a slice of seeds via [`Limits::draw`].
    pub const SHIPPED: SimLimits = SimLimits {
        segment_bytes: 4 * 1024 * 1024 * 1024,
        max_segments: 64,
        batch_items: 1024,
        cache_slots: 4096,
    };

    /// Draws strictly hostile-scale limits inside `HOSTILE_MIN..=HOSTILE_MAX` so every seed
    /// crosses rollovers, splits, evictions, and compactions.
    pub fn draw_hostile(tape: &Tape) -> SimLimits {
        SimLimits::draw_between(tape, SimLimits::HOSTILE_MIN, SimLimits::HOSTILE_MAX)
    }

    /// Draws hostile-scale limits inside a caller-chosen `min..=max` envelope.
    pub fn draw_between(tape: &Tape, min: SimLimits, max: SimLimits) -> SimLimits {
        tape.span("sim limits", |tape| SimLimits {
            segment_bytes: tape.tiny_cap(min.segment_bytes, max.segment_bytes, "segment bytes"),
            max_segments: tape.tiny_cap(min.max_segments, max.max_segments, "max segments"),
            batch_items: tape.tiny_cap(min.batch_items, max.batch_items, "batch items"),
            cache_slots: tape.tiny_cap(min.cache_slots, max.cache_slots, "cache slots"),
        })
    }
}

/// A validated range, or one of the fixed ranges in `SimLimits` below.
pub(crate) struct CapRange<T> {
    shipped: T,
    min: T,
    hostile_max: T,
}

impl<T: crate::tape::Int> CapRange<T> {
    pub(crate) fn new(shipped: T, min: T, hostile_max: T) -> Option<Self> {
        let hi = hostile_max.to_ordered();
        if min.to_ordered() > hi || hi > shipped.to_ordered() {
            return None;
        }
        Some(Self { shipped, min, hostile_max })
    }

    pub(crate) fn draw(self, tape: &Tape, label: &'static str) -> T {
        if self.min.to_ordered() == self.shipped.to_ordered() || tape.below(8, label) == 7 {
            self.shipped
        } else {
            tape.tiny_cap(self.min, self.hostile_max, label)
        }
    }
}

impl Limits for SimLimits {
    const SHIPPED: SimLimits = SimLimits::SHIPPED;

    fn draw(tape: &Tape) -> SimLimits {
        SimLimits {
            segment_bytes: CapRange {
                shipped: SimLimits::SHIPPED.segment_bytes,
                min: SimLimits::HOSTILE_MIN.segment_bytes,
                hostile_max: SimLimits::HOSTILE_MAX.segment_bytes,
            }.draw(tape, "segment bytes"),
            max_segments: CapRange {
                shipped: SimLimits::SHIPPED.max_segments,
                min: SimLimits::HOSTILE_MIN.max_segments,
                hostile_max: SimLimits::HOSTILE_MAX.max_segments,
            }.draw(tape, "max segments"),
            batch_items: CapRange {
                shipped: SimLimits::SHIPPED.batch_items,
                min: SimLimits::HOSTILE_MIN.batch_items,
                hostile_max: SimLimits::HOSTILE_MAX.batch_items,
            }.draw(tape, "batch items"),
            cache_slots: CapRange {
                shipped: SimLimits::SHIPPED.cache_slots,
                min: SimLimits::HOSTILE_MIN.cache_slots,
                hostile_max: SimLimits::HOSTILE_MAX.cache_slots,
            }.draw(tape, "cache slots"),
        }
    }
}
