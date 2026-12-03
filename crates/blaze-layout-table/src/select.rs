//! PGO / static access-profile automatic physical layout selector.
//!
//! Quantitatively models cache-line / memory-transaction cost per SIMD or warp lane (in fixed-point
//! milli-lines per lane, where `1000` equals `1.0` cache line fetched per lane) across [`LayoutKind::Aos`],
//! [`LayoutKind::Soa`], [`LayoutKind::AoSoa`], and [`LayoutKind::Swizzled2D`], choosing the provably
//! cheapest physical layout for a given [`AccessProfile`].

use crate::layout::LayoutKind;

/// Fixed-point scale for cache-line cost (`1000` = `1.000` cache line per lane).
const MILLI_SCALE: u64 = 1000;

/// Observed (PGO) or static access profile for a hot table kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AccessProfile {
    pub hot_fields_touched: u16,
    pub total_fields: u16,
    pub hot_field_bytes: u16,
    pub record_bytes: u16,
    pub random_row_access_pct: u8,
    pub is_2d_spatial: bool,
    pub target_line_bytes: u16,
    pub simd_or_warp_lanes: u16,
}

/// Output of [`select_optimal_layout`] naming the winning layout and its cache-line savings over `AoS`.
///
/// `aos_lines_per_lane` and `chosen_lines_per_lane` are reported in fixed-point milli-lines per
/// lane (`1000` = `1.000` cache line per lane).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LayoutRecommendation {
    pub chosen: LayoutKind,
    pub aos_lines_per_lane: u32,
    pub chosen_lines_per_lane: u32,
    pub cache_line_reduction_pct: u8,
}

#[inline]
fn sat_u32(val: u64) -> u32 {
    u32::try_from(val).unwrap_or(u32::MAX)
}

/// Selects the provably cheapest physical memory layout (`Aos`, `Soa`, `AoSoa`, or `Swizzled2D`)
/// for `profile` by comparing expected cache-line transactions per lane.
pub fn select_optimal_layout(profile: AccessProfile) -> LayoutRecommendation {
    let line = u64::from(profile.target_line_bytes.max(1));
    let lanes = u64::from(profile.simd_or_warp_lanes.max(1));
    let rec = u64::from(profile.record_bytes.max(1));
    let hot_bytes = u64::from(profile.hot_field_bytes.max(1)).min(rec);
    let hot_fields = u64::from(profile.hot_fields_touched.max(1));
    let _total_fields = u64::from(profile.total_fields.max(1)).max(hot_fields);
    let rand_pct = u64::from(profile.random_row_access_pct.min(100));
    let seq_pct = 100 - rand_pct;

    // In 1D linear layouts, a 2D spatial stencil accesses vertical neighbors across 3 separate
    // scanlines (`y - 1`, `y`, `y + 1`) that do not share cache lines.
    let spatial_1d_mult: u64 = if profile.is_2d_spatial { 3 } else { 1 };

    // 1. AoS cost (milli-lines per lane):
    //    - Sequential wave of `lanes` records spans `ceil(lanes * rec / line)` lines.
    //    - Random lookup hits one contiguous record: `ceil(rec / line)` lines per lane.
    let aos_seq = ((lanes * rec).div_ceil(line) * MILLI_SCALE).div_ceil(lanes) * spatial_1d_mult;
    let aos_rand = rec.div_ceil(line) * MILLI_SCALE * spatial_1d_mult;
    let aos_cost = (aos_seq * seq_pct + aos_rand * rand_pct) / 100;

    // 2. SoA cost (milli-lines per lane):
    //    - Sequential: pure hot-field bandwidth `(hot_bytes / line)` plus multi-stream overhead
    //      when maintaining `hot_fields > 1` disjoint column arrays per `lanes`-wide wave.
    //    - Random: every random row lookup probes `hot_fields` disjoint column arrays.
    let soa_bw = (hot_bytes * MILLI_SCALE).div_ceil(line);
    let soa_stream_overhead = ((hot_fields - 1) * MILLI_SCALE) / lanes;
    let soa_seq = (soa_bw + soa_stream_overhead) * spatial_1d_mult;
    let avg_field_bytes = hot_bytes.div_ceil(hot_fields);
    let soa_rand = hot_fields * avg_field_bytes.div_ceil(line) * MILLI_SCALE * spatial_1d_mult;
    let soa_cost = (soa_seq * seq_pct + soa_rand * rand_pct) / 100;

    // 3. AoSoA<W> cost (milli-lines per lane):
    //    - Lane width matches hardware SIMD/warp width (clamped to [2, 64], default 4 for scalar).
    //    - Sequential: hot fields within one chunk are contiguous (`W * hot_bytes`), paying whole
    //      lines per chunk plus a small TLB stride penalty when cold fields separate chunks.
    //    - Random: a single row's `hot_fields` are separated by `W * field_size` inside the chunk.
    let lane_width_u16: u16 = if profile.simd_or_warp_lanes >= 2 {
        profile.simd_or_warp_lanes.min(64)
    } else {
        4
    };
    let w = u64::from(lane_width_u16);
    let aosoa_seq_raw = if hot_bytes < rec {
        let chunk_lines = (w * hot_bytes).div_ceil(line);
        let cold_tlb_penalty = ((rec - hot_bytes) * 10) / rec;
        (chunk_lines * MILLI_SCALE).div_ceil(w) + cold_tlb_penalty
    } else {
        (rec * MILLI_SCALE).div_ceil(line)
    };
    let aosoa_seq = aosoa_seq_raw * spatial_1d_mult;
    let aosoa_rand_lines = (w * hot_bytes).div_ceil(line).min(hot_fields).max(1);
    let aosoa_rand = aosoa_rand_lines * MILLI_SCALE * spatial_1d_mult;
    let aosoa_cost = (aosoa_seq * seq_pct + aosoa_rand * rand_pct) / 100;

    // 4. Swizzled2D<tile_w, tile_h> cost (milli-lines per lane):
    //    - On 2D spatial workloads, Morton/XOR tiling keeps both X and Y neighbors inside shared
    //      cache lines (1x spatial factor instead of 3x scanline misses).
    //    - On 1D workloads, Morton jumps degrade linear prefetch predictability vs plain AoS.
    let (tile_w, tile_h): (u16, u16) = if lanes >= 8 { (8, 8) } else { (4, 4) };
    let swiz_cost = if profile.is_2d_spatial {
        let swiz_seq = (rec * MILLI_SCALE).div_ceil(line);
        let swiz_rand = rec.div_ceil(line) * MILLI_SCALE;
        (swiz_seq * seq_pct + swiz_rand * rand_pct) / 100
    } else {
        aos_cost + (MILLI_SCALE / 4)
    };

    // Choose minimum cost; break ties deterministically in favor of simpler layouts.
    let candidates = [
        (LayoutKind::Aos, aos_cost),
        (LayoutKind::Soa, soa_cost),
        (LayoutKind::AoSoa { lane_width: lane_width_u16 }, aosoa_cost),
        (LayoutKind::Swizzled2D { tile_w, tile_h }, swiz_cost),
    ];

    let mut chosen = candidates[0].0;
    let mut chosen_cost = candidates[0].1;
    for &(kind, cost) in &candidates[1..] {
        if cost < chosen_cost {
            chosen = kind;
            chosen_cost = cost;
        }
    }

    let reduction_pct = if aos_cost > 0 && chosen_cost < aos_cost {
        let pct = ((aos_cost - chosen_cost) * 100) / aos_cost;
        u8::try_from(pct.min(100)).unwrap_or(100)
    } else {
        0
    };

    LayoutRecommendation {
        chosen,
        aos_lines_per_lane: sat_u32(aos_cost),
        chosen_lines_per_lane: sat_u32(chosen_cost),
        cache_line_reduction_pct: reduction_pct,
    }
}
