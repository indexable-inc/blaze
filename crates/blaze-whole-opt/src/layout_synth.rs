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
        let bits_u32 = 64u32 - diff.leading_zeros();
        // `diff` is a non-zero `u64`, so `bits_u32` is strictly in `1..=64`.
        Some(bits_u32.to_le_bytes()[0])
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
            hot_threshold_bps: 1_000,
            soa_touched_threshold_bps: 5_000,
            min_soa_array_len: 16,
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
    #[inline]
    pub fn hot_slice(&self) -> &[PackedField] {
        &self.hot_fields[..self.hot_count]
    }

    /// Slice of cold fields separated into `ColdPart`.
    #[inline]
    pub fn cold_slice(&self) -> &[PackedField] {
        &self.cold_fields[..self.cold_count]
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
    #[inline]
    pub fn columns_slice(&self) -> &[SoaColumn] {
        &self.columns[..self.column_count]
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
    #[inline]
    pub fn fields_slice(&self) -> &[BitPackedField] {
        &self.fields[..self.field_count]
    }

    /// Slice of integer words backing the bit-packed fields.
    #[inline]
    pub fn words_slice(&self) -> &[PackedWord] {
        &self.words[..self.word_count]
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
    let mut fi = 0usize;
    while fi < field_count {
        let field = decl.fields[fi];
        let field_idx_u16 = u16::try_from(fi).map_err(|_| LayoutError::LayoutOverflow)?;
        if !field.align.is_power_of_two() || field.byte_size % field.align != 0 {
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
                65 - (!range.min).max(range.max).leading_zeros()
            } else {
                (64 - range.max.leading_zeros()).max(1)
            };
            if u64::from(bits) > u64::from(field.byte_size) * 8 {
                return Err(LayoutError::RangeExceedsFieldWidth {
                    field_idx: field_idx_u16,
                    required_bits: u8::try_from(bits).map_err(|_| LayoutError::LayoutOverflow)?,
                    field_bits: field.byte_size * 8,
                });
            }
        }
        let aligned = align_up(cursor, field.align)?;
        orig_offsets[fi] = aligned;
        cursor = aligned.checked_add(field.byte_size).ok_or(LayoutError::LayoutOverflow)?;
        if field.align > orig_align {
            orig_align = field.align;
        }
        fi += 1;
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
        let mut slot = None;
        let mut li = 0usize;
        while li < loop_count {
            if loop_ids[li] == sample.loop_id {
                slot = Some(li);
                break;
            }
            li += 1;
        }
        let l_idx = match slot {
            Some(idx) => idx,
            None => {
                if loop_count >= MAX_LOOPS {
                    return Err(LayoutError::TooManyLoops {
                        count: loop_count + 1,
                        max: MAX_LOOPS,
                    });
                }
                let idx = loop_count;
                loop_ids[idx] = sample.loop_id;
                loop_count += 1;
                idx
            }
        };
        loop_field_weights[l_idx][f_idx] =
            loop_field_weights[l_idx][f_idx].saturating_add(sample.weight);
        field_weights[f_idx] = field_weights[f_idx].saturating_add(sample.weight);
    }

    // 3. Build symmetric co-access affinity graph across all loops.
    let mut affinity = [[0u64; MAX_FIELDS]; MAX_FIELDS];
    let mut li = 0usize;
    while li < loop_count {
        let mut a = 0usize;
        while a < field_count {
            let wa = loop_field_weights[li][a];
            if wa > 0 {
                let mut b = a + 1;
                while b < field_count {
                    let wb = loop_field_weights[li][b];
                    if wb > 0 {
                        let co = if wa < wb { wa } else { wb };
                        affinity[a][b] = affinity[a][b].saturating_add(co);
                        affinity[b][a] = affinity[b][a].saturating_add(co);
                    }
                    b += 1;
                }
            }
            a += 1;
        }
        li += 1;
    }

    let mut strongest_affinity: Option<AffinityPair> = None;
    let mut a = 0usize;
    while a < field_count {
        let mut b = a + 1;
        while b < field_count {
            let w = affinity[a][b];
            if w > 0 {
                let better = match strongest_affinity {
                    None => true,
                    Some(prev) => w > prev.weight,
                };
                if better {
                    let fa = u16::try_from(a).map_err(|_| LayoutError::LayoutOverflow)?;
                    let fb = u16::try_from(b).map_err(|_| LayoutError::LayoutOverflow)?;
                    strongest_affinity = Some(AffinityPair { field_a: fa, field_b: fb, weight: w });
                }
            }
            b += 1;
        }
        a += 1;
    }

    // 4. Partition fields into Hot vs Cold using PGO weights.
    let mut max_field_weight = 0u64;
    let mut i = 0usize;
    while i < field_count {
        if field_weights[i] > max_field_weight {
            max_field_weight = field_weights[i];
        }
        i += 1;
    }

    let mut is_hot = [false; MAX_FIELDS];
    let mut hot_indices = [0usize; MAX_FIELDS];
    let mut hot_len = 0usize;
    let mut cold_indices = [0usize; MAX_FIELDS];
    let mut cold_len = 0usize;

    let mut idx = 0usize;
    while idx < field_count {
        let w = field_weights[idx];
        let qualifies_hot = if max_field_weight == 0 {
            true
        } else if w == 0 {
            false
        } else {
            let lhs = u128::from(w).saturating_mul(10_000u128);
            let rhs =
                u128::from(max_field_weight).saturating_mul(u128::from(config.hot_threshold_bps));
            lhs >= rhs
        };
        if qualifies_hot {
            is_hot[idx] = true;
            hot_indices[hot_len] = idx;
            hot_len += 1;
        } else {
            cold_indices[cold_len] = idx;
            cold_len += 1;
        }
        idx += 1;
    }

    // Order hot fields:
    // - If all hot raw bytes fit inside one cache line, sort by descending alignment (ties broken
    //   by descending weight, then original field index) for zero alignment waste inside one line.
    // - Otherwise, cluster by descending co-access affinity within cache-line buckets, then pack
    //   each cluster by descending alignment.
    let mut raw_hot_bytes = 0u32;
    let mut hi = 0usize;
    while hi < hot_len {
        raw_hot_bytes = raw_hot_bytes.saturating_add(decl.fields[hot_indices[hi]].byte_size);
        hi += 1;
    }
    if raw_hot_bytes <= config.cache_line_bytes {
        sort_by_align_then_weight(&mut hot_indices[..hot_len], decl.fields, &field_weights);
    } else {
        order_by_affinity_clusters(
            &mut hot_indices[..hot_len],
            decl.fields,
            &field_weights,
            &affinity,
            config.cache_line_bytes,
        );
    }
    sort_by_align_then_weight(&mut cold_indices[..cold_len], decl.fields, &field_weights);

    let (hot_fields, hot_part_bytes, hot_part_align) =
        pack_field_subset(&hot_indices[..hot_len], decl.fields)?;
    let (cold_fields, cold_part_bytes, cold_part_align) =
        pack_field_subset(&cold_indices[..cold_len], decl.fields)?;

    // 5. Build BitPackPlan over all bounded fields.
    let bit_pack = synthesize_bit_pack(decl.fields)?;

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
        &hot_fields[..hot_len],
        hot_part_bytes,
        &cold_fields[..cold_len],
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
    let mask = align - 1;
    val.checked_add(mask).map(|v| v & !mask).ok_or(LayoutError::LayoutOverflow)
}

fn sort_by_align_then_weight(
    indices: &mut [usize],
    fields: &[FieldDecl<'_>],
    weights: &[u64; MAX_FIELDS],
) {
    let mut i = 1usize;
    while i < indices.len() {
        let key = indices[i];
        let mut j = i;
        while j > 0 {
            let prev = indices[j - 1];
            let key_better = match fields[key].align.cmp(&fields[prev].align) {
                core::cmp::Ordering::Greater => true,
                core::cmp::Ordering::Less => false,
                core::cmp::Ordering::Equal => match weights[key].cmp(&weights[prev]) {
                    core::cmp::Ordering::Greater => true,
                    core::cmp::Ordering::Less => false,
                    core::cmp::Ordering::Equal => key < prev,
                },
            };
            if key_better {
                indices[j] = prev;
                j -= 1;
            } else {
                break;
            }
        }
        indices[j] = key;
        i += 1;
    }
}

fn order_by_affinity_clusters(
    indices: &mut [usize],
    fields: &[FieldDecl<'_>],
    weights: &[u64; MAX_FIELDS],
    affinity: &[[u64; MAX_FIELDS]; MAX_FIELDS],
    cache_line_bytes: u32,
) {
    let len = indices.len();
    if len <= 1 {
        return;
    }
    let mut used = [false; MAX_FIELDS];
    let mut ordered = [0usize; MAX_FIELDS];
    let mut out_len = 0usize;

    while out_len < len {
        // Seed a new cache-line cluster with the highest-weight remaining field.
        let mut seed_pos = 0usize;
        let mut found = false;
        let mut i = 0usize;
        while i < len {
            if !used[i] {
                if !found {
                    seed_pos = i;
                    found = true;
                } else {
                    let cur = indices[i];
                    let best = indices[seed_pos];
                    if weights[cur] > weights[best]
                        || (weights[cur] == weights[best] && fields[cur].align > fields[best].align)
                    {
                        seed_pos = i;
                    }
                }
            }
            i += 1;
        }
        if !found {
            break;
        }
        let cluster_start = out_len;
        let seed_field = indices[seed_pos];
        used[seed_pos] = true;
        ordered[out_len] = seed_field;
        out_len += 1;
        let mut cluster_bytes = fields[seed_field].byte_size;
        let mut affinity_sums = [0u64; MAX_FIELDS];

        // Greedily add remaining fields with highest affinity to the current cluster while
        // fitting within one cache line.
        while out_len < len && cluster_bytes < cache_line_bytes {
            let mut next_pos: Option<usize> = None;
            let mut best_aff = 0u64;
            let mut cand_i = 0usize;
            while cand_i < len {
                if !used[cand_i] {
                    let cand_f = indices[cand_i];
                    if fields[cand_f].byte_size <= cache_line_bytes - cluster_bytes {
                        // Remaining space only shrinks. Each eligible candidate
                        // has already seen every member except the newest one.
                        let aff_sum = affinity_sums[cand_f]
                            .saturating_add(affinity[cand_f][ordered[out_len - 1]]);
                        affinity_sums[cand_f] = aff_sum;
                        let better = match next_pos {
                            None => true,
                            Some(prev_pos) => {
                                let prev_f = indices[prev_pos];
                                aff_sum > best_aff
                                    || (aff_sum == best_aff && weights[cand_f] > weights[prev_f])
                            }
                        };
                        if better {
                            best_aff = aff_sum;
                            next_pos = Some(cand_i);
                        }
                    }
                }
                cand_i += 1;
            }
            match next_pos {
                Some(pos) => {
                    let picked = indices[pos];
                    used[pos] = true;
                    ordered[out_len] = picked;
                    out_len += 1;
                    cluster_bytes = cluster_bytes.saturating_add(fields[picked].byte_size);
                }
                None => break,
            }
        }
        // Sort inside the cache-line cluster by descending alignment to eliminate intra-line padding.
        sort_by_align_then_weight(&mut ordered[cluster_start..out_len], fields, weights);
    }

    let mut i = 0usize;
    while i < len {
        indices[i] = ordered[i];
        i += 1;
    }
}

fn pack_field_subset(
    indices: &[usize],
    fields: &[FieldDecl<'_>],
) -> Result<([PackedField; MAX_FIELDS], u32, u32), LayoutError> {
    let mut packed = [PackedField::EMPTY; MAX_FIELDS];
    let mut cursor = 0u32;
    let mut max_align = 1u32;
    let mut i = 0usize;
    while i < indices.len() {
        let fi = indices[i];
        let f = fields[fi];
        let aligned = align_up(cursor, f.align)?;
        let f_u16 = u16::try_from(fi).map_err(|_| LayoutError::LayoutOverflow)?;
        packed[i] = PackedField { field_idx: f_u16, offset: aligned, size: f.byte_size, align: f.align };
        cursor = aligned.checked_add(f.byte_size).ok_or(LayoutError::LayoutOverflow)?;
        if f.align > max_align {
            max_align = f.align;
        }
        i += 1;
    }
    let total_size = if indices.is_empty() { 0 } else { align_up(cursor, max_align)? };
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

    let mut fi = 0usize;
    while fi < fields.len() {
        if let Some(range) = fields[fi].valid_range {
            let bits = match range.required_bits() {
                Some(b) => b,
                None => {
                    let f_u16 = u16::try_from(fi).map_err(|_| LayoutError::LayoutOverflow)?;
                    return Err(LayoutError::InvalidRange {
                        field_idx: f_u16,
                        min: range.min,
                        max: range.max,
                    });
                }
            };
            let native_bits = u64::from(fields[fi].byte_size) * 8;
            if u64::from(bits) < native_bits {
                candidates[cand_count] = (fi, bits, range.min);
                cand_count += 1;
                original_bounded_bytes = original_bounded_bytes.saturating_add(fields[fi].byte_size);
            }
        }
        fi += 1;
    }

    // Sort candidates by descending bit_width (First-Fit Decreasing), ties by ascending field_idx.
    let mut i = 1usize;
    while i < cand_count {
        let key = candidates[i];
        let mut j = i;
        while j > 0 {
            let prev = candidates[j - 1];
            let key_first = key.1 > prev.1 || (key.1 == prev.1 && key.0 < prev.0);
            if key_first {
                candidates[j] = prev;
                j -= 1;
            } else {
                break;
            }
        }
        candidates[j] = key;
        i += 1;
    }

    let mut words = [PackedWord::EMPTY; MAX_FIELDS];
    let mut word_count = 0usize;
    let mut packed_fields = [BitPackedField::EMPTY; MAX_FIELDS];
    let mut packed_count = 0usize;

    let mut ci = 0usize;
    while ci < cand_count {
        let (field_idx, width, bias) = candidates[ci];
        let mut chosen_word: Option<usize> = None;
        let mut wi = 0usize;
        while wi < word_count {
            if words[wi].bits_used.saturating_add(width) <= 64 {
                chosen_word = Some(wi);
                break;
            }
            wi += 1;
        }
        let target_w = match chosen_word {
            Some(w) => w,
            None => {
                let w = word_count;
                let w_u16 = u16::try_from(w).map_err(|_| LayoutError::LayoutOverflow)?;
                words[w] = PackedWord {
                    word_idx: w_u16,
                    container_bytes: 0,
                    bits_used: 0,
                    field_count: 0,
                };
                word_count += 1;
                w
            }
        };
        let used = words[target_w].bits_used;
        let bit_offset = if width == 0 { 0 } else { used };
        let new_used = used + width;
        words[target_w].bits_used = new_used;
        words[target_w].container_bytes = container_bytes_for_bits(new_used);
        words[target_w].field_count = words[target_w].field_count.saturating_add(1);

        let f_u16 = u16::try_from(field_idx).map_err(|_| LayoutError::LayoutOverflow)?;
        let w_u16 = u16::try_from(target_w).map_err(|_| LayoutError::LayoutOverflow)?;
        packed_fields[packed_count] = BitPackedField {
            field_idx: f_u16,
            word_idx: w_u16,
            bit_offset,
            bit_width: width,
            bias,
        };
        packed_count += 1;
        ci += 1;
    }

    let mut packed_bytes = 0u32;
    let mut wi = 0usize;
    while wi < word_count {
        packed_bytes = packed_bytes.saturating_add(u32::from(words[wi].container_bytes));
        wi += 1;
    }
    let bytes_saved = original_bounded_bytes.saturating_sub(packed_bytes);

    Ok(BitPackPlan {
        fields: packed_fields,
        field_count: packed_count,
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
    let mut hottest_loop_slot: Option<usize> = None;
    let mut hottest_loop_weight = 0u64;
    let mut li = 0usize;
    while li < loop_count {
        let mut loop_w = 0u64;
        let mut fi = 0usize;
        while fi < field_count {
            if loop_field_weights[li][fi] > loop_w {
                loop_w = loop_field_weights[li][fi];
            }
            fi += 1;
        }
        let wins_tie = match hottest_loop_slot {
            Some(slot) => loop_w == hottest_loop_weight && loop_ids[li] < loop_ids[slot],
            None => false,
        };
        if loop_w > hottest_loop_weight || wins_tie {
            hottest_loop_weight = loop_w;
            hottest_loop_slot = Some(li);
        }
        li += 1;
    }

    let (hottest_loop_id, touched_bytes) = match hottest_loop_slot {
        Some(slot) => {
            let mut sum = 0u32;
            let mut fi = 0usize;
            while fi < field_count {
                if loop_field_weights[slot][fi] > 0 {
                    sum = sum.saturating_add(decl.fields[fi].byte_size);
                }
                fi += 1;
            }
            (loop_ids[slot], sum)
        }
        None => (0, orig_struct_bytes),
    };

    let touched_bytes_bps = if orig_struct_bytes == 0 {
        10_000
    } else {
        let bps = u64::from(touched_bytes) * 10_000 / u64::from(orig_struct_bytes);
        u32::try_from(bps).map_err(|_| LayoutError::LayoutOverflow)?
    };

    let promoted = hottest_loop_slot.is_some()
        && decl.array_len_hint > 1
        && decl.fields.iter().all(|field| field.byte_size != 0)
        && decl.array_len_hint >= config.min_soa_array_len
        && touched_bytes > 0
        && touched_bytes_bps < config.soa_touched_threshold_bps;

    // Emit deterministic SoA columns: hot fields first (descending weight), then cold fields.
    let mut columns = [SoaColumn::EMPTY; MAX_FIELDS];
    let mut fi = 0usize;
    while fi < field_count {
        let f_u16 = u16::try_from(fi).map_err(|_| LayoutError::LayoutOverflow)?;
        columns[fi] = SoaColumn {
            field_idx: f_u16,
            elem_bytes: decl.fields[fi].byte_size,
            align: decl.fields[fi].align,
            weight: field_weights[fi],
            is_hot: is_hot[fi],
        };
        fi += 1;
    }

    // Insertion sort columns: hot before cold, then descending weight, then ascending field_idx.
    let mut i = 1usize;
    while i < field_count {
        let key = columns[i];
        let mut j = i;
        while j > 0 {
            let prev = columns[j - 1];
            let key_before = (key.is_hot && !prev.is_hot)
                || (key.is_hot == prev.is_hot
                    && (key.weight > prev.weight
                        || (key.weight == prev.weight && key.field_idx < prev.field_idx)));
            if key_before {
                columns[j] = prev;
                j -= 1;
            } else {
                break;
            }
        }
        columns[j] = key;
        i += 1;
    }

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
) -> u32 {
    if count == 0 {
        return 0;
    }
    // Sort intervals by (start, end).
    let mut i = 1usize;
    while i < count {
        let key = intervals[i];
        let mut j = i;
        while j > 0 && (key.0 < intervals[j - 1].0 || (key.0 == intervals[j - 1].0 && key.1 < intervals[j - 1].1)) {
            intervals[j] = intervals[j - 1];
            j -= 1;
        }
        intervals[j] = key;
        i += 1;
    }

    let mut total_lines = 0u32;
    let mut cur_start = intervals[0].0;
    let mut cur_end = intervals[0].1;
    let mut idx = 1usize;
    while idx < count {
        let (s, e) = intervals[idx];
        if s <= cur_end.saturating_add(1) {
            if e > cur_end {
                cur_end = e;
            }
        } else {
            total_lines = total_lines.saturating_add(cur_end - cur_start + 1);
            cur_start = s;
            cur_end = e;
        }
        idx += 1;
    }
    total_lines.saturating_add(cur_end - cur_start + 1)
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
    let field_count = decl.fields.len();

    // Map each field index to its new offset inside HotPart or ColdPart.
    let mut new_offsets = [0u32; MAX_FIELDS];
    for pf in hot_fields {
        new_offsets[usize::from(pf.field_idx)] = pf.offset;
    }
    for pf in cold_fields {
        new_offsets[usize::from(pf.field_idx)] = pf.offset;
    }

    let mut weighted_before_lines = 0u128;
    let mut weighted_after_lines = 0u128;
    let mut total_loop_weight = 0u128;
    // With no positive samples, every field belongs to the hot part.
    let mut split_stride = hot_part_bytes;

    let mut li = 0usize;
    while li < loop_count {
        let mut loop_w = 0u64;
        let mut before_intervals = [(0u32, 0u32); MAX_FIELDS];
        let mut before_cnt = 0usize;
        let mut after_hot_intervals = [(0u32, 0u32); MAX_FIELDS];
        let mut after_hot_cnt = 0usize;
        let mut after_cold_intervals = [(0u32, 0u32); MAX_FIELDS];
        let mut after_cold_cnt = 0usize;

        let mut fi = 0usize;
        while fi < field_count {
            let w = loop_field_weights[li][fi];
            if w > 0 {
                if w > loop_w {
                    loop_w = w;
                }
                let sz = decl.fields[fi].byte_size;
                if sz > 0 {
                    let orig_start = orig_offsets[fi] / cache_line_bytes;
                    let orig_end = orig_offsets[fi].saturating_add(sz - 1) / cache_line_bytes;
                    before_intervals[before_cnt] = (orig_start, orig_end);
                    before_cnt += 1;

                    let new_start = new_offsets[fi] / cache_line_bytes;
                    let new_end = new_offsets[fi].saturating_add(sz - 1) / cache_line_bytes;
                    if is_hot[fi] {
                        after_hot_intervals[after_hot_cnt] = (new_start, new_end);
                        after_hot_cnt += 1;
                    } else {
                        after_cold_intervals[after_cold_cnt] = (new_start, new_end);
                        after_cold_cnt += 1;
                    }
                }
            }
            fi += 1;
        }

        if loop_w > 0 {
            if loop_ids[li] == soa.hottest_loop_id {
                let hot = if after_hot_cnt > 0 { hot_part_bytes } else { 0 };
                let cold = if after_cold_cnt > 0 { cold_part_bytes } else { 0 };
                split_stride = hot.checked_add(cold).ok_or(LayoutError::LayoutOverflow)?;
            }
            let before_l = count_distinct_lines(&mut before_intervals, before_cnt);
            let after_l = count_distinct_lines(&mut after_hot_intervals, after_hot_cnt)
                .saturating_add(count_distinct_lines(&mut after_cold_intervals, after_cold_cnt));
            let lw = u128::from(loop_w);
            weighted_before_lines = weighted_before_lines.saturating_add(lw.saturating_mul(u128::from(before_l)));
            weighted_after_lines = weighted_after_lines.saturating_add(lw.saturating_mul(u128::from(after_l)));
            total_loop_weight = total_loop_weight.saturating_add(lw);
        }
        li += 1;
    }

    let (before_lines_per_iter, after_lines_per_iter) = if total_loop_weight == 0 {
        (orig_struct_bytes.div_ceil(cache_line_bytes), hot_part_bytes.div_ceil(cache_line_bytes))
    } else {
        let b = weighted_before_lines.div_ceil(total_loop_weight);
        let a = weighted_after_lines.div_ceil(total_loop_weight);
        (
            u32::try_from(b).map_err(|_| LayoutError::LayoutOverflow)?,
            u32::try_from(a).map_err(|_| LayoutError::LayoutOverflow)?,
        )
    };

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
    let saved = before - after;
    let bps_u64 = u64::from(saved) * 10_000 / u64::from(before);
    let bps = u32::try_from(bps_u64).map_err(|_| LayoutError::LayoutOverflow)?;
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
    fn constant_after_full_word_has_no_shift_or_storage_cost() {
        let half = FieldDecl {
            byte_size: 8, align: 8, valid_range: ValidRange::new(0, i64::from(u32::MAX)), ..BYTE
        };
        let constant = FieldDecl { valid_range: ValidRange::new(-1, -1), ..BYTE };
        let packed = plan(&[half, half, constant], &[]).expect("valid bounds").bit_pack;
        assert_eq!(packed.word_count, 1);
        assert_eq!(packed.words[0].bits_used, 64);
        assert_eq!(packed.fields[2].bit_width, 0);
        assert_eq!(packed.fields[2].bit_offset, 0);
        assert_eq!(packed.fields[2].bias, -1);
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
    fn traffic_uses_reordered_stride_and_counts_accessed_cold_parts() {
        let aligned = FieldDecl { byte_size: 56, align: 8, ..BYTE };
        let reordered = plan(&[BYTE, aligned, BYTE], &[]).expect("valid layout");
        assert_eq!(reordered.traffic.before_lines_per_iter, 2);
        assert_eq!(reordered.traffic.after_lines_per_iter, 1);

        let samples = [
            FieldAccessProfile { loop_id: 1, field_idx: 0, weight: 100 },
            FieldAccessProfile { loop_id: 1, field_idx: 1, weight: 1 },
        ];
        let mixed = plan(&[BYTE, BYTE], &samples).expect("valid layout");
        assert_eq!(mixed.traffic.streaming_after_bytes_per_elem, 2);
        assert!(!mixed.hot_cold.split_recommended);
    }

    #[test]
    fn cluster_selection_counts_every_previous_member() {
        let fields = [FieldDecl { byte_size: 20, ..BYTE }; 4];
        let mut weights = [0; MAX_FIELDS];
        weights[..4].copy_from_slice(&[100, 80, 70, 60]);
        let mut affinity = [[0; MAX_FIELDS]; MAX_FIELDS];
        affinity[1][0] = 40;
        affinity[2][0] = 25;
        affinity[2][1] = 5;
        affinity[3][1] = 29;
        let mut order = [0, 1, 2, 3];
        order_by_affinity_clusters(&mut order, &fields, &weights, &affinity, 64);
        // 25 + 5 beats 29 for the third and final slot on line one.
        assert_eq!(order, [0, 1, 2, 3]);
    }

    #[test]
    fn tied_loops_choose_lowest_id_and_zero_stride_blocks_promotion() {
        let large = FieldDecl { byte_size: 128, ..BYTE };
        let small_loop = FieldAccessProfile { loop_id: 1, field_idx: 0, weight: 10 };
        let large_loop = FieldAccessProfile { loop_id: 2, field_idx: 1, weight: 10 };
        let fields = [BYTE, large];
        let first = plan(&fields, &[large_loop, small_loop]).expect("valid layout");
        assert_eq!(Ok(first), plan(&fields, &[small_loop, large_loop]));
        assert!(first.soa.promoted);
        assert_eq!(first.soa.hottest_loop_id, 1);
        let zero = FieldDecl { byte_size: 0, ..BYTE };
        let mixed = plan(&[BYTE, large, zero], &[small_loop]).expect("valid ZST");
        assert!(!mixed.soa.promoted);
    }
}
