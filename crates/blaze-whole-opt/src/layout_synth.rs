//! Whole-Program Telemetry-Guided Data-Layout Synthesizer.
//!
//! Consumes cross-module [`TypeDecl`] definitions (field sizes, alignments, optional
//! [`ValidRange`] bounds) together with live PGO [`FieldAccessProfile`] weights, builds a
//! field co-access affinity graph, and deterministically synthesizes:
//!
//! 1. **Hot/Cold Struct Splitting ([`HotColdPlan`])**: partitions hot-loop fields into a tightly
//!    packed 64B or 128B cache-line-oriented `HotPart` and separates cold error/debug/metadata
//!    fields into an out-of-line `ColdPart`.
//! 2. **Automatic SoA Column Promotion ([`SoaPlan`])**: detects arrays of structs traversed in hot
//!    loops touching `< 50%` (configurable) of struct bytes and emits a deterministic Structure-of-
//!    Arrays column split plan.
//! 3. **Range-Driven Bit-Packing ([`BitPackPlan`])**: compresses bounded integer/enum fields
//!    ([`ValidRange`]) into exact minimal bit-widths (`ceil(log2(max - min + 1))`) using
//!    First-Fit Decreasing word packing into `u8`/`u16`/`u32`/`u64` storage words.
//! 4. **Analytical Cache-Line Traffic Model ([`CacheTrafficReport`])**: computes exact
//!    `before_lines_per_iter` vs `after_lines_per_iter` and `bytes_saved_pct`.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use crate::layout_policy::{self, SiteTraffic, TableLayoutChoice};

/// Maximum number of fields supported per synthesized `TypeDecl`.
pub const MAX_FIELDS: usize = 32;
/// Maximum number of distinct profiled loops tracked per `TypeDecl`.
pub const MAX_LOOPS: usize = 32;
/// Standard x86_64 / ARM Neoverse L1 cache line size in bytes.
pub const CACHE_LINE_64: u32 = 64;
/// Apple Silicon M-series L1/L2 cache line size in bytes.
pub const CACHE_LINE_128: u32 = 128;

/// Inclusive integer value domain `[min, max]` proven for a struct field or function argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidRange {
    pub min: i64,
    pub max: i64,
}

impl ValidRange {
    /// Constructs a validated inclusive range `[min, max]`, returning `None` if `min > max`.
    #[inline]
    pub const fn new(min: i64, max: i64) -> Option<Self> {
        if min <= max {
            Some(Self { min, max })
        } else {
            None
        }
    }

    /// True if `min <= max`.
    #[inline]
    pub const fn is_valid(self) -> bool {
        self.min <= self.max
    }

    /// Exact minimal bit-width `ceil(log2(max - min + 1))` required to encode every value in
    /// `[min, max]` as an unsigned offset from `min`.
    ///
    /// Returns `None` if `min > max`. Returns `Some(0)` when `min == max` (single constant value).
    #[inline]
    pub const fn required_bits(self) -> Option<u8> {
        if self.min > self.max {
            return None;
        }
        let diff = self.max.abs_diff(self.min);
        if diff == 0 {
            return Some(0);
        }
        let bits_u32 = u64::BITS.saturating_sub(diff.leading_zeros());
        // `diff` is a non-zero `u64`, so `bits_u32` is strictly in `1..=64`.
        let [width, _, _, _] = bits_u32.to_le_bytes();
        Some(width)
    }

    /// True if `value` lies within `[self.min, self.max]`.
    #[inline]
    pub const fn contains(self, value: i64) -> bool {
        self.min <= value && value <= self.max
    }

    /// True if every value in `self` is contained in `outer` (`self ⊆ outer`).
    #[inline]
    pub const fn is_subset_of(self, outer: Self) -> bool {
        self.is_valid() && outer.is_valid() && self.min >= outer.min && self.max <= outer.max
    }

    /// Tight intersection `self ∩ other`, returning `None` if disjoint or invalid.
    #[inline]
    pub const fn intersect(self, other: Self) -> Option<Self> {
        if !self.is_valid() || !other.is_valid() {
            return None;
        }
        let lo = if self.min > other.min { self.min } else { other.min };
        let hi = if self.max < other.max { self.max } else { other.max };
        if lo <= hi {
            Some(Self { min: lo, max: hi })
        } else {
            None
        }
    }

    /// Convex hull `self ⊔ other` over valid ranges.
    #[inline]
    pub const fn union(self, other: Self) -> Self {
        let lo = if self.min < other.min { self.min } else { other.min };
        let hi = if self.max > other.max { self.max } else { other.max };
        Self { min: lo, max: hi }
    }

    /// Shifts `[min, max]` by `delta`, returning `None` on signed overflow or invalid range.
    #[inline]
    pub const fn checked_add(self, delta: i64) -> Option<Self> {
        if !self.is_valid() {
            return None;
        }
        match (self.min.checked_add(delta), self.max.checked_add(delta)) {
            (Some(lo), Some(hi)) => Some(Self { min: lo, max: hi }),
            (None, _) | (Some(_), None) => None,
        }
    }
}

/// Declaration of one struct field for whole-program layout synthesis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldDecl<'a> {
    pub name: &'a str,
    /// Native array stride, including tail padding.
    pub byte_size: u32,
    pub align: u32,
    /// Proven source values. Negative minima require signed storage. For nonnegative
    /// domains the caller must establish signedness if unsigned storage would fit.
    pub valid_range: Option<ValidRange>,
}

/// Cross-module struct declaration analyzed by [`synthesize_layout`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypeDecl<'a> {
    pub name: &'a str,
    pub module_path: &'a str,
    pub fields: &'a [FieldDecl<'a>],
    /// Estimated contiguous element count when stored in a slice/array (0 or 1 for singletons).
    pub array_len_hint: u32,
}

/// Live PGO field access sample emitted for a `(loop_id, field_idx)` pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldAccessProfile {
    pub loop_id: u32,
    pub field_idx: u16,
    pub weight: u64,
}

/// Policy knobs controlling cache-line width, hot/cold threshold, and SoA promotion threshold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LayoutConfig {
    /// Target L1 cache line width in bytes (64 on x86_64/Neoverse, 128 on Apple Silicon).
    pub cache_line_bytes: u32,
    /// Minimum field weight as basis points (`0..=10_000`) of the hottest field to join `HotPart`.
    pub hot_threshold_bps: u32,
    /// Promote AoS arrays to SoA when a hot loop touches strictly less than this fraction (bps)
    /// of total struct bytes (default `5000` = `< 50%`).
    pub soa_touched_threshold_bps: u32,
    /// Minimum `array_len_hint` required to consider automatic SoA column promotion.
    pub min_soa_array_len: u32,
}

impl LayoutConfig {
    /// Standard 64-byte cache-line configuration (x86_64 / ARM Neoverse).
    pub const fn standard_64b() -> Self {
        Self {
            cache_line_bytes: CACHE_LINE_64,
            hot_threshold_bps: 1_000,
            soa_touched_threshold_bps: 5_000,
            min_soa_array_len: 16,
        }
    }

    /// Apple Silicon 128-byte cache-line configuration.
    pub const fn apple_silicon_128b() -> Self {
        Self {
            cache_line_bytes: CACHE_LINE_128,
            ..Self::standard_64b()
        }
    }
}

impl Default for LayoutConfig {
    fn default() -> Self {
        Self::standard_64b()
    }
}

/// Validation and capacity errors returned by [`synthesize_layout`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayoutError {
    /// Struct declaration has zero fields.
    EmptyType,
    /// Struct field count exceeds [`MAX_FIELDS`].
    TooManyFields { count: usize, max: usize },
    /// Distinct loop count in PGO profile exceeds [`MAX_LOOPS`].
    TooManyLoops { count: usize, max: usize },
    /// Field alignment is zero, not a power of two, or incompatible with the native stride.
    InvalidAlignment { field_idx: u16, align: u32 },
    /// Cache line size is not a power of two or is smaller than 16 bytes.
    InvalidCacheLine { cache_line_bytes: u32 },
    /// Field `ValidRange` has `min > max`.
    InvalidRange { field_idx: u16, min: i64, max: i64 },
    /// Source endpoints require more bits than `byte_size * 8` before biasing.
    RangeExceedsFieldWidth { field_idx: u16, required_bits: u8, field_bits: u32 },
    /// Profile sample references a field index `>= decl.fields.len()`.
    FieldIndexOutOfBounds { field_idx: u16, field_count: usize },
    /// Byte offset, struct size or rounded traffic byte count overflowed `u32`.
    LayoutOverflow,
    /// An input or computed value does not fit its destination integer type.
    IntegerConversion(core::num::TryFromIntError),
}

/// One field placed inside a synthesized `HotPart` or `ColdPart` struct.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PackedField {
    pub field_idx: u16,
    pub offset: u32,
    pub size: u32,
    pub align: u32,
}

impl PackedField {
    const EMPTY: Self = Self { field_idx: 0, offset: 0, size: 0, align: 1 };
}

/// Hot/Cold struct splitting synthesis output. Parts are independently allocated
/// and paired by index, with no embedded cold pointer in the hot stride.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HotColdPlan {
    /// True when splitting into `HotPart` + `ColdPart` reduces cache-line or working-set bytes.
    pub split_recommended: bool,
    pub cache_line_bytes: u32,
    pub orig_struct_bytes: u32,
    pub orig_struct_align: u32,
    pub hot_part_bytes: u32,
    pub hot_part_align: u32,
    pub cold_part_bytes: u32,
    pub cold_part_align: u32,
    pub hot_fields: [PackedField; MAX_FIELDS],
    pub hot_count: usize,
    pub cold_fields: [PackedField; MAX_FIELDS],
    pub cold_count: usize,
}

impl HotColdPlan {
    /// Slice of tightly packed fields assigned to `HotPart`.
    /// Returns an empty slice if the public count exceeds capacity.
    #[inline]
    pub fn hot_slice(&self) -> &[PackedField] {
        crate::active_prefix(&self.hot_fields, self.hot_count)
    }

    /// Slice of cold fields separated into `ColdPart`.
    /// Returns an empty slice if the public count exceeds capacity.
    #[inline]
    pub fn cold_slice(&self) -> &[PackedField] {
        crate::active_prefix(&self.cold_fields, self.cold_count)
    }
}

/// One column emitted by automatic Structure-of-Arrays promotion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SoaColumn {
    pub field_idx: u16,
    pub elem_bytes: u32,
    pub align: u32,
    pub weight: u64,
    pub is_hot: bool,
}

impl SoaColumn {
    const EMPTY: Self = Self { field_idx: 0, elem_bytes: 0, align: 1, weight: 0, is_hot: false };
}

/// Automatic SoA column split plan for array-of-structs traversed in hot loops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SoaPlan {
    pub promoted: bool,
    pub hottest_loop_id: u32,
    pub touched_bytes: u32,
    pub total_struct_bytes: u32,
    pub touched_bytes_bps: u32,
    pub aos_bytes_per_iter: u32,
    pub soa_bytes_per_iter: u32,
    pub columns: [SoaColumn; MAX_FIELDS],
    pub column_count: usize,
}

impl SoaPlan {
    /// Deterministic ordered slice of synthesized SoA columns (hot columns first by weight).
    /// Returns an empty slice if the public count exceeds capacity.
    #[inline]
    pub fn columns_slice(&self) -> &[SoaColumn] {
        crate::active_prefix(&self.columns, self.column_count)
    }
}

/// Placement of a single bounded field inside a bit-packed storage word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BitPackedField {
    pub field_idx: u16,
    pub word_idx: u16,
    pub bit_offset: u8,
    pub bit_width: u8,
    /// Minimum valid value. Encode with `value.abs_diff(bias)`. Zero-width fields
    /// decode directly to the bias without accessing storage.
    pub bias: i64,
}

impl BitPackedField {
    const EMPTY: Self =
        Self { field_idx: 0, word_idx: 0, bit_offset: 0, bit_width: 0, bias: 0 };
}

/// One integer storage word (`u8`/`u16`/`u32`/`u64`) holding packed bounded fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PackedWord {
    pub word_idx: u16,
    /// Minimal power-of-two integer storage width in bytes (`0`, `1`, `2`, `4`, or `8`).
    pub container_bytes: u8,
    pub bits_used: u8,
    pub field_count: u8,
}

impl PackedWord {
    const EMPTY: Self = Self { word_idx: 0, container_bytes: 0, bits_used: 0, field_count: 0 };
}

/// Range-driven bit-packing synthesis result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BitPackPlan {
    pub fields: [BitPackedField; MAX_FIELDS],
    pub field_count: usize,
    pub words: [PackedWord; MAX_FIELDS],
    pub word_count: usize,
    pub original_bounded_bytes: u32,
    pub packed_bytes: u32,
    pub bytes_saved: u32,
}

impl BitPackPlan {
    /// Slice of bit-packed field placements.
    /// Returns an empty slice if the public count exceeds capacity.
    #[inline]
    pub fn fields_slice(&self) -> &[BitPackedField] {
        crate::active_prefix(&self.fields, self.field_count)
    }

    /// Slice of integer words backing the bit-packed fields.
    /// Returns an empty slice if the public count exceeds capacity.
    #[inline]
    pub fn words_slice(&self) -> &[PackedWord] {
        crate::active_prefix(&self.words, self.word_count)
    }
}

/// Strongest co-accessed pair of fields discovered in the PGO affinity graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffinityPair {
    pub field_a: u16,
    pub field_b: u16,
    pub weight: u64,
}

/// Analytical cache-line traffic reduction computed from original vs synthesized layouts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CacheTrafficReport {
    pub cache_line_bytes: u32,
    /// Distinct cache lines touched per hot iteration before optimization.
    pub before_lines_per_iter: u32,
    /// Distinct cache lines touched per hot iteration after hot/cold splitting & packing.
    pub after_lines_per_iter: u32,
    /// Cache-line transfer bytes per hot iteration before optimization.
    pub before_traffic_bytes_per_iter: u32,
    /// Cache-line transfer bytes per hot iteration after optimization.
    pub after_traffic_bytes_per_iter: u32,
    /// Percentage (`0..=100`) of cache-line traffic bytes saved per hot iteration.
    pub bytes_saved_pct: u32,
    /// Exact basis points (`0..=10_000`) of cache-line traffic bytes saved per hot iteration.
    pub bytes_saved_bps: u32,
    /// Contiguous array-streaming bytes per element before optimization (AoS stride).
    pub streaming_before_bytes_per_elem: u32,
    /// Streaming stride of the parts or columns accessed by the hottest loop.
    pub streaming_after_bytes_per_elem: u32,
    /// Percentage (`0..=100`) of streaming array bandwidth saved per element.
    pub streaming_bytes_saved_pct: u32,
}

/// Complete whole-program layout synthesis plan for a [`TypeDecl`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LayoutPlan {
    /// Logical table policy across all loops. The remaining plans cost individual
    /// candidates under LayoutConfig, even when the site policy prefers another layout.
    pub table_layout: TableLayoutChoice,
    pub orig_offsets: [u32; MAX_FIELDS],
    pub field_count: usize,
    pub hot_cold: HotColdPlan,
    pub soa: SoaPlan,
    pub bit_pack: BitPackPlan,
    pub traffic: CacheTrafficReport,
    pub strongest_affinity: Option<AffinityPair>,
}

/// Synthesizes optimal Hot/Cold split, SoA column promotion, and range bit-packing plans from a
/// struct declaration and live PGO field access profiles.
pub fn synthesize_layout(
    decl: &TypeDecl<'_>,
    profiles: &[FieldAccessProfile],
    config: &LayoutConfig,
) -> Result<LayoutPlan, LayoutError> {
    if !config.cache_line_bytes.is_power_of_two() || config.cache_line_bytes < 16 {
        return Err(LayoutError::InvalidCacheLine {
            cache_line_bytes: config.cache_line_bytes,
        });
    }
    let field_count = decl.fields.len();
    if field_count == 0 {
        return Err(LayoutError::EmptyType);
    }
    if field_count > MAX_FIELDS {
        return Err(LayoutError::TooManyFields { count: field_count, max: MAX_FIELDS });
    }

    // 1. Validate fields and compute declaration-order layout offsets.
    let mut orig_offsets = [0u32; MAX_FIELDS];
    let mut cursor = 0u32;
    let mut orig_align = 1u32;
    for (fi, field) in decl.fields.iter().enumerate() {
        let field_idx_u16 = u16::try_from(fi).map_err(LayoutError::IntegerConversion)?;
        if !field.align.is_power_of_two() || field.byte_size.checked_rem(field.align) != Some(0) {
            return Err(LayoutError::InvalidAlignment {
                field_idx: field_idx_u16,
                align: field.align,
            });
        }
        if let Some(range) = field.valid_range {
            if !range.is_valid() {
                return Err(LayoutError::InvalidRange {
                    field_idx: field_idx_u16,
                    min: range.min,
                    max: range.max,
                });
            }
            // Biasing can make even impossible native endpoints look cheap. A
            // signed domain needs a sign bit plus both endpoint magnitudes
            // (complement negative endpoints for two's complement).
            let bits = if range.min < 0 {
                65u32.saturating_sub((!range.min).max(range.max).leading_zeros())
            } else {
                64u32.saturating_sub(range.max.leading_zeros()).max(1)
            };
            if u64::from(bits) > u64::from(field.byte_size) * 8 {
                return Err(LayoutError::RangeExceedsFieldWidth {
                    field_idx: field_idx_u16,
                    required_bits: u8::try_from(bits).map_err(LayoutError::IntegerConversion)?,
                    field_bits: field.byte_size.checked_mul(8).ok_or(LayoutError::LayoutOverflow)?,
                });
            }
        }
        *orig_offsets.get_mut(fi).ok_or(LayoutError::LayoutOverflow)? =
            place_field(&mut cursor, &mut orig_align, field)?;
    }
    let orig_struct_bytes = align_up(cursor, orig_align)?;

    // 2. Aggregate per-loop and per-field PGO weights.
    let mut loop_ids = [0u32; MAX_LOOPS];
    let mut loop_count = 0usize;
    let mut loop_field_weights = [[0u64; MAX_FIELDS]; MAX_LOOPS];
    let mut field_weights = [0u64; MAX_FIELDS];

    for sample in profiles {
        let f_idx = usize::from(sample.field_idx);
        if f_idx >= field_count {
            return Err(LayoutError::FieldIndexOutOfBounds {
                field_idx: sample.field_idx,
                field_count,
            });
        }
        let slot = loop_ids.iter().take(loop_count).position(|&id| id == sample.loop_id);
        let l_idx = match slot {
            Some(idx) => idx,
            None => {
                let idx = loop_count;
                loop_count = loop_count.checked_add(1).ok_or(LayoutError::LayoutOverflow)?;
                *loop_ids.get_mut(idx).ok_or(LayoutError::TooManyLoops {
                    count: loop_count,
                    max: MAX_LOOPS,
                })? = sample.loop_id;
                idx
            }
        };
        let weight = loop_field_weights.get_mut(l_idx)
            .and_then(|row| row.get_mut(f_idx)).ok_or(LayoutError::LayoutOverflow)?;
        *weight = weight.saturating_add(sample.weight);
        let total = field_weights.get_mut(f_idx).ok_or(LayoutError::LayoutOverflow)?;
        *total = total.saturating_add(sample.weight);
    }

    // 3. Compute each unordered pair once. Keep the first pair on equal weights.
    let mut affinity = [[0u64; MAX_FIELDS]; MAX_FIELDS];
    let mut strongest_affinity: Option<AffinityPair> = None;
    for weights in loop_field_weights.iter().take(loop_count) {
        for (a, &wa) in weights.iter().take(field_count).enumerate() {
            if wa > 0 {
                for (b, &wb) in weights.iter().take(field_count).enumerate() {
                    if a < b && wb > 0 {
                        let entry = affinity.get_mut(a).and_then(|row| row.get_mut(b))
                            .ok_or(LayoutError::LayoutOverflow)?;
                        let sum = entry.saturating_add(wa.min(wb));
                        *entry = sum;
                        *affinity.get_mut(b).and_then(|row| row.get_mut(a))
                            .ok_or(LayoutError::LayoutOverflow)? = sum;
                    }
                }
            }
        }
    }
    for (a, row) in affinity.iter().take(field_count).enumerate() {
        for (b, &weight) in row.iter().take(field_count).enumerate() {
            if a < b && weight > strongest_affinity.map_or(0, |prev| prev.weight) {
                strongest_affinity = Some(AffinityPair {
                    field_a: u16::try_from(a).map_err(LayoutError::IntegerConversion)?,
                    field_b: u16::try_from(b).map_err(LayoutError::IntegerConversion)?,
                    weight,
                });
            }
        }
    }

    // 4. Partition fields into Hot vs Cold using PGO weights.
    let max_field_weight = field_weights.iter().copied().max().ok_or(LayoutError::EmptyType)?;

    let mut site = SiteTraffic::new(max_field_weight);
    let mut is_hot = [false; MAX_FIELDS];
    let mut hot_indices = [0usize; MAX_FIELDS];
    let mut hot_len = 0usize;
    let mut cold_indices = [0usize; MAX_FIELDS];
    let mut cold_len = 0usize;

    let mut raw_hot_bytes = 0u32;
    for (idx, ((field, &w), hot)) in decl.fields.iter().zip(&field_weights).zip(&mut is_hot).enumerate() {
        site = site.record(w);
        let qualifies_hot = max_field_weight == 0
            || layout_policy::is_hot(w, max_field_weight, u64::from(config.hot_threshold_bps));
        *hot = qualifies_hot;
        let (indices, len) = if qualifies_hot {
            raw_hot_bytes = raw_hot_bytes.checked_add(field.byte_size).ok_or(LayoutError::LayoutOverflow)?;
            (&mut hot_indices, &mut hot_len)
        } else {
            (&mut cold_indices, &mut cold_len)
        };
        *indices.get_mut(*len).ok_or(LayoutError::LayoutOverflow)? = idx;
        *len = len.checked_add(1).ok_or(LayoutError::LayoutOverflow)?;
    }

    // Cluster by affinity only if the hot fields exceed a single cache line.
    let hot = hot_indices.get_mut(..hot_len).ok_or(LayoutError::LayoutOverflow)?;
    let cold = cold_indices.get_mut(..cold_len).ok_or(LayoutError::LayoutOverflow)?;
    if raw_hot_bytes <= config.cache_line_bytes {
        sort_by_align_then_weight(hot, decl.fields, &field_weights)?;
    } else {
        order_by_affinity_clusters(hot, decl.fields, &field_weights, &affinity, config.cache_line_bytes)?;
    }
    sort_by_align_then_weight(cold, decl.fields, &field_weights)?;

    let (hot_fields, hot_part_bytes, hot_part_align) = pack_field_subset(hot, decl.fields)?;
    let (cold_fields, cold_part_bytes, cold_part_align) = pack_field_subset(cold, decl.fields)?;

    // 5. Build BitPackPlan over all bounded fields.
    let bit_pack = synthesize_bit_pack(decl.fields)?;
    // Every 1..=4-bit field with a valid native representation is a packing
    // candidate. Missing proofs and zero-width constants both rule out BitPacked.
    let all_narrow = bit_pack.field_count == field_count
        && bit_pack.fields_slice().iter().all(|f| layout_policy::narrow(u16::from(f.bit_width)));
    let rows = usize::try_from(decl.array_len_hint).map_err(LayoutError::IntegerConversion)?;
    let table_layout = site.choice(field_count, rows, all_narrow);

    // 6. Build SoaPlan by inspecting the hottest loop's touched struct fraction.
    let soa = synthesize_soa(
        decl,
        orig_struct_bytes,
        loop_count,
        &loop_ids,
        &loop_field_weights,
        &field_weights,
        &is_hot,
        config,
    )?;

    // 7. Compute exact analytical cache-line traffic before vs after optimization.
    let (traffic, split_stride) = compute_cache_traffic(
        decl,
        &orig_offsets,
        orig_struct_bytes,
        hot_fields.get(..hot_len).ok_or(LayoutError::LayoutOverflow)?,
        hot_part_bytes,
        cold_fields.get(..cold_len).ok_or(LayoutError::LayoutOverflow)?,
        cold_part_bytes,
        loop_count,
        &loop_ids,
        &loop_field_weights,
        &is_hot,
        &soa,
        config.cache_line_bytes,
    )?;

    let split_recommended = hot_len > 0
        && cold_len > 0
        && (traffic.after_lines_per_iter < traffic.before_lines_per_iter
            || split_stride < orig_struct_bytes);

    let hot_cold = HotColdPlan {
        split_recommended,
        cache_line_bytes: config.cache_line_bytes,
        orig_struct_bytes,
        orig_struct_align: orig_align,
        hot_part_bytes,
        hot_part_align,
        cold_part_bytes,
        cold_part_align,
        hot_fields,
        hot_count: hot_len,
        cold_fields,
        cold_count: cold_len,
    };

    Ok(LayoutPlan {
        table_layout,
        orig_offsets,
        field_count,
        hot_cold,
        soa,
        bit_pack,
        traffic,
        strongest_affinity,
    })
}

fn align_up(val: u32, align: u32) -> Result<u32, LayoutError> {
    if !align.is_power_of_two() {
        return Err(LayoutError::LayoutOverflow);
    }
    let mask = align.checked_sub(1).ok_or(LayoutError::LayoutOverflow)?;
    val.checked_add(mask).map(|v| v & !mask).ok_or(LayoutError::LayoutOverflow)
}

fn sort_by_align_then_weight(
    indices: &mut [usize],
    fields: &[FieldDecl<'_>],
    weights: &[u64; MAX_FIELDS],
) -> Result<(), LayoutError> {
    use core::cmp::Reverse;
    let mut ranked = [(Reverse(0u32), Reverse(0u64), 0usize); MAX_FIELDS];
    let keys = ranked.get_mut(..indices.len()).ok_or(LayoutError::LayoutOverflow)?;
    for (key, &idx) in keys.iter_mut().zip(indices.iter()) {
        let field = fields.get(idx).ok_or(LayoutError::LayoutOverflow)?;
        let weight = *weights.get(idx).ok_or(LayoutError::LayoutOverflow)?;
        *key = (Reverse(field.align), Reverse(weight), idx);
    }
    keys.sort_unstable();
    for (dst, &(_, _, idx)) in indices.iter_mut().zip(keys.iter()) {
        *dst = idx;
    }
    Ok(())
}

fn order_by_affinity_clusters(
    indices: &mut [usize],
    fields: &[FieldDecl<'_>],
    weights: &[u64; MAX_FIELDS],
    affinity: &[[u64; MAX_FIELDS]; MAX_FIELDS],
    cache_line_bytes: u32,
) -> Result<(), LayoutError> {
    let mut used = [false; MAX_FIELDS];
    let mut ordered = [0usize; MAX_FIELDS];
    let mut out_len = 0usize;

    while out_len < indices.len() {
        let cluster_start = out_len;
        let mut cluster_bytes = 0u32;
        let mut affinity_sums = [0u64; MAX_FIELDS];
        let mut newest: Option<usize> = None;

        // Seed by weight then alignment. Subsequent picks maximize total affinity,
        // then weight. In both cases keep the first input position on ties.
        while out_len < indices.len() && cluster_bytes < cache_line_bytes {
            let mut best = None;
            let mut best_rank = (0u64, 0u64);
            let remaining = cache_line_bytes.checked_sub(cluster_bytes)
                .ok_or(LayoutError::LayoutOverflow)?;
            for (pos, (&idx, &taken)) in indices.iter().zip(&used).enumerate() {
                if !taken {
                    let field = fields.get(idx).ok_or(LayoutError::LayoutOverflow)?;
                    if newest.is_none() || field.byte_size <= remaining {
                        let weight = *weights.get(idx).ok_or(LayoutError::LayoutOverflow)?;
                        let rank = match newest {
                            None => (weight, u64::from(field.align)),
                            Some(last) => {
                                // Free space only shrinks, so every eligible field has
                                // seen every previous cluster member except the latest.
                                let delta = *affinity.get(idx).and_then(|row| row.get(last))
                                    .ok_or(LayoutError::LayoutOverflow)?;
                                let sum = affinity_sums.get_mut(idx).ok_or(LayoutError::LayoutOverflow)?;
                                *sum = sum.saturating_add(delta);
                                (*sum, weight)
                            }
                        };
                        if best.is_none() || rank > best_rank {
                            best = Some((pos, idx, field.byte_size));
                            best_rank = rank;
                        }
                    }
                }
            }
            let Some((pos, idx, bytes)) = best else { break };
            *used.get_mut(pos).ok_or(LayoutError::LayoutOverflow)? = true;
            *ordered.get_mut(out_len).ok_or(LayoutError::LayoutOverflow)? = idx;
            out_len = out_len.checked_add(1).ok_or(LayoutError::LayoutOverflow)?;
            cluster_bytes = cluster_bytes.checked_add(bytes).ok_or(LayoutError::LayoutOverflow)?;
            newest = Some(idx);
        }
        if out_len == cluster_start {
            return Err(LayoutError::LayoutOverflow);
        }
        let cluster = ordered.get_mut(cluster_start..out_len).ok_or(LayoutError::LayoutOverflow)?;
        sort_by_align_then_weight(cluster, fields, weights)?;
    }
    for (dst, idx) in indices.iter_mut().zip(ordered) {
        *dst = idx;
    }
    Ok(())
}

fn place_field(
    cursor: &mut u32,
    max_align: &mut u32,
    field: &FieldDecl<'_>,
) -> Result<u32, LayoutError> {
    let offset = align_up(*cursor, field.align)?;
    *cursor = offset.checked_add(field.byte_size).ok_or(LayoutError::LayoutOverflow)?;
    *max_align = (*max_align).max(field.align);
    Ok(offset)
}

fn pack_field_subset(
    indices: &[usize],
    fields: &[FieldDecl<'_>],
) -> Result<([PackedField; MAX_FIELDS], u32, u32), LayoutError> {
    let mut packed = [PackedField::EMPTY; MAX_FIELDS];
    let mut cursor = 0u32;
    let mut max_align = 1u32;
    for (i, &fi) in indices.iter().enumerate() {
        let f = fields.get(fi).ok_or(LayoutError::LayoutOverflow)?;
        let aligned = place_field(&mut cursor, &mut max_align, f)?;
        let f_u16 = u16::try_from(fi).map_err(LayoutError::IntegerConversion)?;
        *packed.get_mut(i).ok_or(LayoutError::LayoutOverflow)? = PackedField {
            field_idx: f_u16, offset: aligned, size: f.byte_size, align: f.align,
        };
    }
    let total_size = align_up(cursor, max_align)?;
    Ok((packed, total_size, max_align))
}

fn container_bytes_for_bits(bits: u8) -> u8 {
    if bits == 0 {
        0
    } else if bits <= 8 {
        1
    } else if bits <= 16 {
        2
    } else if bits <= 32 {
        4
    } else {
        8
    }
}

fn synthesize_bit_pack(fields: &[FieldDecl<'_>]) -> Result<BitPackPlan, LayoutError> {
    let mut candidates = [(0usize, 0u8, 0i64); MAX_FIELDS];
    let mut cand_count = 0usize;
    let mut original_bounded_bytes = 0u32;

    for (fi, field) in fields.iter().enumerate() {
        if let Some(range) = field.valid_range {
            let field_idx = u16::try_from(fi).map_err(LayoutError::IntegerConversion)?;
            let bits = range.required_bits().ok_or(LayoutError::InvalidRange {
                field_idx, min: range.min, max: range.max,
            })?;
            if u64::from(bits) < u64::from(field.byte_size) * 8 {
                *candidates.get_mut(cand_count).ok_or(LayoutError::LayoutOverflow)? =
                    (fi, bits, range.min);
                cand_count = cand_count.checked_add(1).ok_or(LayoutError::LayoutOverflow)?;
                original_bounded_bytes = original_bounded_bytes.checked_add(field.byte_size)
                    .ok_or(LayoutError::LayoutOverflow)?;
            }
        }
    }

    // First-fit decreasing, ties by ascending field index.
    let candidates = candidates.get_mut(..cand_count).ok_or(LayoutError::LayoutOverflow)?;
    candidates.sort_unstable_by_key(|&(idx, width, _)| (core::cmp::Reverse(width), idx));

    let mut words = [PackedWord::EMPTY; MAX_FIELDS];
    let mut word_count = 0usize;
    let mut packed_fields = [BitPackedField::EMPTY; MAX_FIELDS];
    for (placement, &(idx, width, bias)) in packed_fields.iter_mut().zip(candidates.iter()) {
        let chosen_word = words.iter().take(word_count)
            .position(|word| word.bits_used.saturating_add(width) <= 64);
        let target = match chosen_word {
            Some(w) => w,
            None => {
                let w = word_count;
                word_count = word_count.checked_add(1).ok_or(LayoutError::LayoutOverflow)?;
                w
            }
        };
        let word = words.get_mut(target).ok_or(LayoutError::LayoutOverflow)?;
        word.word_idx = u16::try_from(target).map_err(LayoutError::IntegerConversion)?;
        *placement = BitPackedField {
            field_idx: u16::try_from(idx).map_err(LayoutError::IntegerConversion)?,
            word_idx: word.word_idx,
            bit_offset: if width == 0 { 0 } else { word.bits_used },
            bit_width: width,
            bias,
        };
        word.bits_used = word.bits_used.checked_add(width).ok_or(LayoutError::LayoutOverflow)?;
        word.container_bytes = container_bytes_for_bits(word.bits_used);
        word.field_count = word.field_count.checked_add(1).ok_or(LayoutError::LayoutOverflow)?;
    }

    let mut packed_bytes = 0u32;
    for word in words.iter().take(word_count) {
        packed_bytes = packed_bytes.checked_add(u32::from(word.container_bytes))
            .ok_or(LayoutError::LayoutOverflow)?;
    }
    let bytes_saved = original_bounded_bytes.saturating_sub(packed_bytes);

    Ok(BitPackPlan {
        fields: packed_fields,
        field_count: cand_count,
        words,
        word_count,
        original_bounded_bytes,
        packed_bytes,
        bytes_saved,
    })
}

fn synthesize_soa(
    decl: &TypeDecl<'_>,
    orig_struct_bytes: u32,
    loop_count: usize,
    loop_ids: &[u32; MAX_LOOPS],
    loop_field_weights: &[[u64; MAX_FIELDS]; MAX_LOOPS],
    field_weights: &[u64; MAX_FIELDS],
    is_hot: &[bool; MAX_FIELDS],
    config: &LayoutConfig,
) -> Result<SoaPlan, LayoutError> {
    let field_count = decl.fields.len();

    // Find hottest loop (by maximum field weight inside that loop).
    let hottest = loop_ids.iter().copied().zip(loop_field_weights).take(loop_count)
        .map(|(id, weights)| (weights.iter().copied().max().unwrap_or_default(), id, weights))
        .filter(|&(weight, _, _)| weight > 0)
        .max_by_key(|&(weight, id, _)| (weight, core::cmp::Reverse(id)));
    let (hottest_loop_id, touched_bytes) = match hottest {
        Some((_, id, weights)) => {
            let mut sum = 0u32;
            for (field, &weight) in decl.fields.iter().zip(weights) {
                if weight > 0 {
                    sum = sum.checked_add(field.byte_size).ok_or(LayoutError::LayoutOverflow)?;
                }
            }
            (id, sum)
        }
        None => (0, orig_struct_bytes),
    };

    let touched_bytes_bps = if orig_struct_bytes == 0 {
        10_000
    } else {
        let bps = u64::from(touched_bytes) * 10_000 / u64::from(orig_struct_bytes);
        u32::try_from(bps).map_err(LayoutError::IntegerConversion)?
    };

    let promoted = hottest.is_some()
        && decl.array_len_hint > 1
        && decl.fields.iter().all(|field| field.byte_size != 0)
        && decl.array_len_hint >= config.min_soa_array_len
        && touched_bytes > 0
        && touched_bytes_bps < config.soa_touched_threshold_bps;

    // Emit deterministic SoA columns: hot fields first (descending weight), then cold fields.
    let mut columns = [SoaColumn::EMPTY; MAX_FIELDS];
    let active = columns.get_mut(..field_count).ok_or(LayoutError::LayoutOverflow)?;
    for (fi, (column, field)) in active.iter_mut().zip(decl.fields).enumerate() {
        *column = SoaColumn {
            field_idx: u16::try_from(fi).map_err(LayoutError::IntegerConversion)?,
            elem_bytes: field.byte_size,
            align: field.align,
            weight: *field_weights.get(fi).ok_or(LayoutError::LayoutOverflow)?,
            is_hot: *is_hot.get(fi).ok_or(LayoutError::LayoutOverflow)?,
        };
    }
    active.sort_unstable_by_key(|column| {
        (!column.is_hot, core::cmp::Reverse(column.weight), column.field_idx)
    });

    let soa_bytes_per_iter = if promoted { touched_bytes } else { orig_struct_bytes };

    Ok(SoaPlan {
        promoted,
        hottest_loop_id,
        touched_bytes,
        total_struct_bytes: orig_struct_bytes,
        touched_bytes_bps,
        aos_bytes_per_iter: orig_struct_bytes,
        soa_bytes_per_iter,
        columns,
        column_count: field_count,
    })
}

fn count_distinct_lines(
    intervals: &mut [(u32, u32); MAX_FIELDS],
    count: usize,
) -> Result<u32, LayoutError> {
    let active = intervals.get_mut(..count).ok_or(LayoutError::LayoutOverflow)?;
    active.sort_unstable();
    // Count only the portion of each inclusive interval beyond the previous union.
    let mut total = 0u32;
    let mut next_line = 0u32;
    for &(start, end) in active.iter() {
        let exclusive = end.checked_add(1).ok_or(LayoutError::LayoutOverflow)?;
        let extra = exclusive.saturating_sub(next_line.max(start));
        total = total.checked_add(extra).ok_or(LayoutError::LayoutOverflow)?;
        next_line = next_line.max(exclusive);
    }
    Ok(total)
}

fn compute_cache_traffic(
    decl: &TypeDecl<'_>,
    orig_offsets: &[u32; MAX_FIELDS],
    orig_struct_bytes: u32,
    hot_fields: &[PackedField],
    hot_part_bytes: u32,
    cold_fields: &[PackedField],
    cold_part_bytes: u32,
    loop_count: usize,
    loop_ids: &[u32; MAX_LOOPS],
    loop_field_weights: &[[u64; MAX_FIELDS]; MAX_LOOPS],
    is_hot: &[bool; MAX_FIELDS],
    soa: &SoaPlan,
    cache_line_bytes: u32,
) -> Result<(CacheTrafficReport, u32), LayoutError> {
    // Map each field index to its new offset inside HotPart or ColdPart.
    let mut new_offsets = [0u32; MAX_FIELDS];
    for pf in hot_fields.iter().chain(cold_fields) {
        *new_offsets.get_mut(usize::from(pf.field_idx)).ok_or(LayoutError::LayoutOverflow)? = pf.offset;
    }

    let mut weighted_before_lines = 0u128;
    let mut weighted_after_lines = 0u128;
    let mut total_loop_weight = 0u128;
    // With no positive samples, every field belongs to the hot part.
    let mut split_stride = hot_part_bytes;

    for (&id, weights) in loop_ids.iter().zip(loop_field_weights).take(loop_count) {
        let mut loop_w = 0u64;
        let mut before_intervals = [(0u32, 0u32); MAX_FIELDS];
        let mut before_cnt = 0usize;
        let mut after_hot_intervals = [(0u32, 0u32); MAX_FIELDS];
        let mut after_hot_cnt = 0usize;
        let mut after_cold_intervals = [(0u32, 0u32); MAX_FIELDS];
        let mut after_cold_cnt = 0usize;

        for (fi, (field, &weight)) in decl.fields.iter().zip(weights).enumerate() {
            loop_w = loop_w.max(weight);
            if weight > 0 && field.byte_size > 0 {
                let last = field.byte_size.checked_sub(1).ok_or(LayoutError::LayoutOverflow)?;
                let interval = |offset: u32| -> Result<(u32, u32), LayoutError> {
                    let end = offset.checked_add(last).ok_or(LayoutError::LayoutOverflow)?;
                    Ok((offset / cache_line_bytes, end / cache_line_bytes))
                };
                let before = *orig_offsets.get(fi).ok_or(LayoutError::LayoutOverflow)?;
                *before_intervals.get_mut(before_cnt).ok_or(LayoutError::LayoutOverflow)? =
                    interval(before)?;
                before_cnt = before_cnt.checked_add(1).ok_or(LayoutError::LayoutOverflow)?;

                let after = *new_offsets.get(fi).ok_or(LayoutError::LayoutOverflow)?;
                let (intervals, count) = if *is_hot.get(fi).ok_or(LayoutError::LayoutOverflow)? {
                    (&mut after_hot_intervals, &mut after_hot_cnt)
                } else {
                    (&mut after_cold_intervals, &mut after_cold_cnt)
                };
                *intervals.get_mut(*count).ok_or(LayoutError::LayoutOverflow)? = interval(after)?;
                *count = count.checked_add(1).ok_or(LayoutError::LayoutOverflow)?;
            }
        }

        if loop_w > 0 {
            if id == soa.hottest_loop_id {
                let hot = if after_hot_cnt > 0 { hot_part_bytes } else { 0 };
                let cold = if after_cold_cnt > 0 { cold_part_bytes } else { 0 };
                split_stride = hot.checked_add(cold).ok_or(LayoutError::LayoutOverflow)?;
            }
            let before_l = count_distinct_lines(&mut before_intervals, before_cnt)?;
            let after_l = count_distinct_lines(&mut after_hot_intervals, after_hot_cnt)?
                .checked_add(count_distinct_lines(&mut after_cold_intervals, after_cold_cnt)?)
                .ok_or(LayoutError::LayoutOverflow)?;
            let lw = u128::from(loop_w);
            weighted_before_lines = weighted_before_lines.saturating_add(lw.saturating_mul(u128::from(before_l)));
            weighted_after_lines = weighted_after_lines.saturating_add(lw.saturating_mul(u128::from(after_l)));
            total_loop_weight = total_loop_weight.saturating_add(lw);
        }
    }

    let (before, after, divisor) = if total_loop_weight == 0 {
        (u128::from(orig_struct_bytes), u128::from(hot_part_bytes), u128::from(cache_line_bytes))
    } else {
        (weighted_before_lines, weighted_after_lines, total_loop_weight)
    };
    let divisor = core::num::NonZeroU128::new(divisor).ok_or(LayoutError::LayoutOverflow)?;
    let lines = |sum| u32::try_from(crate::ceil_ratio(sum, divisor))
        .map_err(LayoutError::IntegerConversion);
    let before_lines_per_iter = lines(before)?;
    let after_lines_per_iter = lines(after)?;

    let before_traffic_bytes_per_iter = before_lines_per_iter
        .checked_mul(cache_line_bytes).ok_or(LayoutError::LayoutOverflow)?;
    let after_traffic_bytes_per_iter = after_lines_per_iter
        .checked_mul(cache_line_bytes).ok_or(LayoutError::LayoutOverflow)?;

    let (bytes_saved_bps, bytes_saved_pct) =
        compute_savings_bps_pct(before_traffic_bytes_per_iter, after_traffic_bytes_per_iter)?;

    let streaming_before_bytes_per_elem = orig_struct_bytes;
    let streaming_after_bytes_per_elem = if soa.promoted { soa.soa_bytes_per_iter } else { split_stride };
    let (_, streaming_bytes_saved_pct) =
        compute_savings_bps_pct(streaming_before_bytes_per_elem, streaming_after_bytes_per_elem)?;

    let traffic = CacheTrafficReport {
        cache_line_bytes,
        before_lines_per_iter,
        after_lines_per_iter,
        before_traffic_bytes_per_iter,
        after_traffic_bytes_per_iter,
        bytes_saved_pct,
        bytes_saved_bps,
        streaming_before_bytes_per_elem,
        streaming_after_bytes_per_elem,
        streaming_bytes_saved_pct,
    };
    Ok((traffic, split_stride))
}

fn compute_savings_bps_pct(before: u32, after: u32) -> Result<(u32, u32), LayoutError> {
    if before == 0 || after >= before {
        return Ok((0, 0));
    }
    let saved = before.checked_sub(after).ok_or(LayoutError::LayoutOverflow)?;
    let bps_u64 = u64::from(saved) * 10_000 / u64::from(before);
    let bps = u32::try_from(bps_u64).map_err(LayoutError::IntegerConversion)?;
    let pct = bps / 100;
    Ok((bps, pct))
}

#[cfg(test)]
mod tests {
    use super::*;

    const BYTE: FieldDecl<'static> = FieldDecl {
        name: "value", byte_size: 1, align: 1, valid_range: None,
    };

    fn plan(fields: &[FieldDecl<'_>], profile: &[FieldAccessProfile]) -> Result<LayoutPlan, LayoutError> {
        let decl = TypeDecl { name: "Row", module_path: "test", fields, array_len_hint: 64 };
        synthesize_layout(&decl, profile, &LayoutConfig::standard_64b())
    }

    #[test]
    fn malformed_counts_and_alignments_do_not_panic() -> Result<(), LayoutError> {
        let mut result = plan(&[BYTE], &[])?;
        result.hot_cold.hot_count = usize::MAX;
        result.hot_cold.cold_count = usize::MAX;
        result.soa.column_count = usize::MAX;
        result.bit_pack.field_count = usize::MAX;
        result.bit_pack.word_count = usize::MAX;
        assert!(result.hot_cold.hot_slice().is_empty());
        assert!(result.hot_cold.cold_slice().is_empty());
        assert!(result.soa.columns_slice().is_empty());
        assert!(result.bit_pack.fields_slice().is_empty());
        assert!(result.bit_pack.words_slice().is_empty());
        assert_eq!(align_up(1, 0), Err(LayoutError::LayoutOverflow));
        assert_eq!(align_up(1, 3), Err(LayoutError::LayoutOverflow));
        assert_eq!(align_up(u32::MAX, 2), Err(LayoutError::LayoutOverflow));
        Ok(())
    }

    #[test]
    fn biased_width_does_not_prove_native_representability() {
        let invalid = ValidRange { min: 1, max: 0 };
        assert!(!invalid.is_subset_of(ValidRange { min: 0, max: 1 }));
        for (min, max) in [(-129, -128), (-1, 128), (256, 256)] {
            let field = FieldDecl { valid_range: ValidRange::new(min, max), ..BYTE };
            assert_eq!(plan(&[field], &[]), Err(LayoutError::RangeExceedsFieldWidth {
                field_idx: 0, required_bits: 9, field_bits: 8,
            }));
        }
        for (min, max) in [(-128, 127), (0, 255)] {
            let field = FieldDecl { valid_range: ValidRange::new(min, max), ..BYTE };
            assert!(plan(&[field], &[]).is_ok());
        }
    }

    #[test]
    fn constant_after_full_word_has_no_shift_or_storage_cost() -> Result<(), LayoutError> {
        let half = FieldDecl {
            byte_size: 8, align: 8, valid_range: ValidRange::new(0, i64::from(u32::MAX)), ..BYTE
        };
        let constant = FieldDecl { valid_range: ValidRange::new(-1, -1), ..BYTE };
        let packed = plan(&[half, half, constant], &[])?.bit_pack;
        assert_eq!(packed.word_count, 1);
        assert_eq!(packed.words[0].bits_used, 64);
        assert_eq!(packed.fields[2].bit_width, 0);
        assert_eq!(packed.fields[2].bit_offset, 0);
        assert_eq!(packed.fields[2].bias, -1);
        Ok(())
    }

    #[test]
    fn invalid_stride_and_rounded_traffic_overflow_are_rejected() {
        let invalid = FieldDecl { byte_size: 3, align: 2, ..BYTE };
        assert_eq!(plan(&[invalid], &[]), Err(LayoutError::InvalidAlignment {
            field_idx: 0, align: 2,
        }));
        let huge = FieldDecl { byte_size: u32::MAX, ..BYTE };
        assert_eq!(plan(&[huge], &[]), Err(LayoutError::LayoutOverflow));
    }

    #[test]
    fn traffic_uses_reordered_stride_and_counts_accessed_cold_parts() -> Result<(), LayoutError> {
        let aligned = FieldDecl { byte_size: 56, align: 8, ..BYTE };
        let reordered = plan(&[BYTE, aligned, BYTE], &[])?;
        assert_eq!(reordered.traffic.before_lines_per_iter, 2);
        assert_eq!(reordered.traffic.after_lines_per_iter, 1);

        let samples = [
            FieldAccessProfile { loop_id: 1, field_idx: 0, weight: 100 },
            FieldAccessProfile { loop_id: 1, field_idx: 1, weight: 1 },
        ];
        let mixed = plan(&[BYTE, BYTE], &samples)?;
        assert_eq!(mixed.traffic.streaming_after_bytes_per_elem, 2);
        assert!(!mixed.hot_cold.split_recommended);
        Ok(())
    }

    #[test]
    fn cluster_selection_counts_every_previous_member() -> Result<(), LayoutError> {
        let fields = [FieldDecl { byte_size: 20, ..BYTE }; 4];
        let mut weights = [0; MAX_FIELDS];
        weights[..4].copy_from_slice(&[100, 80, 70, 60]);
        let mut affinity = [[0; MAX_FIELDS]; MAX_FIELDS];
        affinity[1][0] = 40;
        affinity[2][0] = 25;
        affinity[2][1] = 5;
        affinity[3][1] = 29;
        let mut order = [0, 1, 2, 3];
        order_by_affinity_clusters(&mut order, &fields, &weights, &affinity, 64)?;
        // 25 + 5 beats 29 for the third and final slot on line one.
        assert_eq!(order, [0, 1, 2, 3]);
        Ok(())
    }

    #[test]
    fn tied_loops_choose_lowest_id_and_zero_stride_blocks_promotion() -> Result<(), LayoutError> {
        let large = FieldDecl { byte_size: 128, ..BYTE };
        let small_loop = FieldAccessProfile { loop_id: 1, field_idx: 0, weight: 10 };
        let large_loop = FieldAccessProfile { loop_id: 2, field_idx: 1, weight: 10 };
        let fields = [BYTE, large];
        let first = plan(&fields, &[large_loop, small_loop])?;
        assert_eq!(Ok(first), plan(&fields, &[small_loop, large_loop]));
        assert!(first.soa.promoted);
        assert_eq!(first.soa.hottest_loop_id, 1);
        let zero = FieldDecl { byte_size: 0, ..BYTE };
        let mixed = plan(&[BYTE, large, zero], &[small_loop])?;
        assert!(!mixed.soa.promoted);
        Ok(())
    }
}
