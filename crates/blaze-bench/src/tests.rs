//! Deterministic unit & noisy-VM simulation tests for `blaze-bench`.
//!
//! 100% `#![no_std]`, zero `std`, zero OS sleeps, zero flakiness.

use crate::clock::{ClockSource, NativeClock, NoisyVmClock, NoisyVmProfile, SyntheticClock};
use crate::harness::{BenchConfig, BenchError, DEFAULT_SEED, InterleavedBench, PairSchedule};
use crate::math::{
    erfc, exp, f64_to_i64_round, fabs, ln, normal_two_sided_p, quantile_sorted, sort_f64, sqrt,
};
use crate::report::{BenchReportRow, format_blaze_tab, format_markdown_table};
use crate::silicon::{MicroArch, OpKind, SiliconCost, SiliconError};
use crate::stats::{
    BenchVerdict, GatePolicy, MAX_PAIRS, PairOrder, PairedSample, StatsError, analyze_paired,
    analyze_unpaired, hodges_lehmann_sorted, wilcoxon_signed_rank,
};

fn approx_eq(a: f64, b: f64, tol: f64) -> bool {
    fabs(a - b) <= tol
}

#[test]
fn noisy_vm_paired_abab_detects_5pct_speedup_while_naive_unpaired_fails() {
    // Shared hostile VM: ±30% low-frequency sinusoidal thermal drift, strong thermal throttle ramp
    // (+1.5%/ms), random +80% neighbor steal spikes, and ±0.5% micro-jitter.
    // True speedup of candidate B over baseline A: 5.0% (1000 ns vs 950 ns nominal).
    let profile = NoisyVmProfile::hostile_shared_vm(0xA11C_E55E_2040_0001);

    // 1. Paired interleaved AB/BA harness cancels all shared drift & neighbor spikes cleanly.
    let mut paired_clock = NoisyVmClock::new(profile);
    let mut config = BenchConfig::standard(DEFAULT_SEED);
    config.pairs = 128;
    config.min_warmup_iters = 16;
    config.max_warmup_iters = 64;
    config.min_resolution_multiple = 25;
    config.policy.bootstrap_resamples = 512;

    let bench = match InterleavedBench::new(config) {
        Ok(b) => b,
        Err(e) => panic!("valid bench config refused: {e:?}"),
    };

    let result = match bench.run_with_clock(
        &mut paired_clock,
        |clk| {
            clk.record_work(1_000.0);
            1u64
        },
        |clk| {
            clk.record_work(950.0);
            2u64
        },
        None,
        None,
    ) {
        Ok(r) => r,
        Err(e) => panic!("paired run failed: {e:?}"),
    };

    assert_eq!(result.stats.verdict, BenchVerdict::Faster);
    assert!(result.stats.wilcoxon.two_sided_p < 0.001);
    assert!(result.stats.speedup_pct > 3.5 && result.stats.speedup_pct < 6.5);
    assert!(result.stats.ci.lower_speedup_pct > 2.0);
    assert!(result.stats.ci.upper_speedup_pct < 8.0);
    assert_eq!(result.stats.ab_order_count, 64);
    assert_eq!(result.stats.ba_order_count, 64);

    // 2. Naive unpaired benchmark (run all 128 A batches first while CPU is cool, then all 128 B
    //    batches after thermal throttling ramps up) on the exact same hostile VM profile!
    let mut unpaired_clock = NoisyVmClock::new(profile);
    let batch = result.batch_iters;
    let mut base_unpaired = [0u64; 128];
    let mut cand_unpaired = [0u64; 128];

    let mut i = 0usize;
    while i < 128 {
        let t0 = match unpaired_clock.now_ns() {
            Ok(v) => v,
            Err(e) => panic!("clock error: {e:?}"),
        };
        let mut k = 0u64;
        while k < batch {
            unpaired_clock.record_work(1_000.0);
            k += 1;
        }
        let t1 = match unpaired_clock.now_ns() {
            Ok(v) => v,
            Err(e) => panic!("clock error: {e:?}"),
        };
        base_unpaired[i] = t1.saturating_sub(t0).max(1);
        i += 1;
    }

    let mut j = 0usize;
    while j < 128 {
        let t0 = match unpaired_clock.now_ns() {
            Ok(v) => v,
            Err(e) => panic!("clock error: {e:?}"),
        };
        let mut k = 0u64;
        while k < batch {
            unpaired_clock.record_work(950.0);
            k += 1;
        }
        let t1 = match unpaired_clock.now_ns() {
            Ok(v) => v,
            Err(e) => panic!("clock error: {e:?}"),
        };
        cand_unpaired[j] = t1.saturating_sub(t0).max(1);
        j += 1;
    }

    let unpaired = match analyze_unpaired(&base_unpaired, &cand_unpaired) {
        Ok(u) => u,
        Err(e) => panic!("unpaired analysis failed: {e:?}"),
    };
    // Because thermal throttling heated the VM between the A block and B block, naive unpaired
    // reports candidate B as SLOWER (negative speedup_pct) despite its true 5% speedup!
    assert!(unpaired.speedup_pct < 0.0);
}

#[test]
fn unpaired_reversing_nearly_equal_timings_preserves_the_null() {
    let low = 1u64 << 50;
    let mut samples = [low; 128];
    samples[64..].fill(low + 8);
    let mut reversed = samples;
    reversed.reverse();
    let stats = analyze_unpaired(&samples, &reversed).expect("positive samples");
    assert_eq!((stats.welch_t, stats.two_sided_p), (0.0, 1.0));
}

#[test]
fn unpaired_distinguishes_adjacent_constant_times_above_f64_precision() {
    let low = [u64::MAX - 1; 2];
    let high = [u64::MAX; 2];
    let slower = analyze_unpaired(&low, &high).expect("positive samples");
    let faster = analyze_unpaired(&high, &low).expect("positive samples");
    assert_eq!((slower.welch_t, slower.two_sided_p), (f64::MAX, 0.0));
    assert_eq!((faster.welch_t, faster.two_sided_p), (-f64::MAX, 0.0));
}

#[test]
fn unpaired_adjacent_times_retain_dispersion() -> Result<(), StatsError> {
    let hi = u64::MAX;
    let stats = analyze_unpaired(&[hi - 3, hi - 2], &[hi - 1, hi])?;
    assert_eq!(stats.baseline_iqr_ns, 0.5);
    assert_eq!(stats.candidate_iqr_ns, 0.5);
    assert!(stats.speedup_pct < 0.0);
    assert!(stats.welch_t > 0.0 && stats.welch_t < f64::MAX);
    let separated = analyze_unpaired(&[1, 1], &[hi - 1, hi])?;
    assert_eq!(separated.candidate_iqr_ns, 0.5);
    assert!(separated.welch_t > 0.0 && separated.welch_t < f64::MAX);
    Ok(())
}

#[test]
fn unpaired_quantized_times_keep_finite_statistics() {
    let singleton = analyze_unpaired(&[100], &[200, 201]).expect("positive samples");
    assert_eq!((singleton.welch_t, singleton.two_sided_p), (0.0, 1.0));
    assert_eq!(singleton.candidate_median_ns, 200.5);

    let same = analyze_unpaired(&[100; 2], &[100; 128]).expect("positive samples");
    assert_eq!((same.welch_t, same.two_sided_p), (0.0, 1.0));

    let slower = analyze_unpaired(&[1; 2], &[u64::MAX; 2]).expect("positive samples");
    let faster = analyze_unpaired(&[u64::MAX; 2], &[1; 2]).expect("positive samples");
    assert_eq!((slower.welch_t, slower.two_sided_p), (f64::MAX, 0.0));
    assert_eq!((faster.welch_t, faster.two_sided_p), (-f64::MAX, 0.0));
    assert!(slower.speedup_pct.is_finite() && faster.speedup_pct.is_finite());
}

#[test]
fn zero_diff_workload_returns_equivalent_with_zero_false_positives() {
    let seeds = [0x1111_2222_3333_4444u64, 0xDEAD_BEEF_CAFE_0002, 0x9988_7766_5544_3322];
    for seed in seeds {
        let mut clock = NoisyVmClock::new(NoisyVmProfile::hostile_shared_vm(seed));
        let mut config = BenchConfig::standard(seed);
        config.pairs = 96;
        config.min_warmup_iters = 8;
        config.max_warmup_iters = 32;
        config.min_resolution_multiple = 20;
        config.policy.bootstrap_resamples = 512;

        let bench = match InterleavedBench::new(config) {
            Ok(b) => b,
            Err(e) => panic!("config error: {e:?}"),
        };
        let res = match bench.run_with_clock(
            &mut clock,
            |clk| clk.record_work(1_000.0),
            |clk| clk.record_work(1_000.0),
            None,
            None,
        ) {
            Ok(r) => r,
            Err(e) => panic!("run failed: {e:?}"),
        };

        assert_eq!(res.stats.verdict, BenchVerdict::Equivalent);
        assert!(fabs(res.stats.speedup_pct) < 1.0);
    }
}

#[test]
fn three_percent_regression_is_detected_as_slower() {
    let mut clock = NoisyVmClock::new(NoisyVmProfile::hostile_shared_vm(0x510B_0000_0003));
    let mut config = BenchConfig::standard(0x510B_0000_0003);
    config.pairs = 128;
    config.min_warmup_iters = 16;
    config.max_warmup_iters = 64;
    config.min_resolution_multiple = 25;
    config.policy.bootstrap_resamples = 512;

    let bench = match InterleavedBench::new(config) {
        Ok(b) => b,
        Err(e) => panic!("config error: {e:?}"),
    };

    // Candidate is 3.0% slower (1030 ns vs 1000 ns).
    let res = match bench.run_with_clock(
        &mut clock,
        |clk| clk.record_work(1_000.0),
        |clk| clk.record_work(1_030.0),
        None,
        None,
    ) {
        Ok(r) => r,
        Err(e) => panic!("run failed: {e:?}"),
    };

    assert_eq!(res.stats.verdict, BenchVerdict::Slower);
    assert!(res.stats.wilcoxon.two_sided_p < 0.001);
    assert!(res.stats.speedup_pct < -2.0 && res.stats.speedup_pct > -4.5);
    assert!(res.stats.ci.upper_speedup_pct < 0.0);
}

#[test]
fn auto_batching_overcomes_coarse_timer_quantization() {
    // Coarse 1,000 ns clock resolution with a 40 ns workload: without auto-batching, every single
    // sample would quantize to 0 ns or 1,000 ns!
    let mut clock = SyntheticClock::new(10_000, 1_000);
    let mut config = BenchConfig::standard(0xB47C_0001);
    config.pairs = 64;
    config.min_warmup_iters = 4;
    config.max_warmup_iters = 16;
    config.min_resolution_multiple = 50; // target >= 50,000 ns per batch -> batch >= 1,250 iters!
    config.policy.bootstrap_resamples = 256;

    let bench = match InterleavedBench::new(config) {
        Ok(b) => b,
        Err(e) => panic!("config error: {e:?}"),
    };

    let res = match bench.run_with_clock(
        &mut clock,
        |clk| clk.advance_ns(40),
        |clk| clk.advance_ns(38), // 5% faster
        None,
        None,
    ) {
        Ok(r) => r,
        Err(e) => panic!("run failed: {e:?}"),
    };

    assert!(res.batch_iters >= 1_250);
    assert_eq!(res.stats.verdict, BenchVerdict::Faster);
    assert!(approx_eq(res.stats.speedup_pct, 5.0, 0.4));
    assert!(approx_eq(res.stats.baseline_median_ns, 40.0, 1.0));
    assert!(approx_eq(res.stats.candidate_median_ns, 38.0, 1.0));
}

#[test]
fn pair_schedule_is_deterministic_and_counterbalanced() {
    let s1 = PairSchedule::new(128, DEFAULT_SEED);
    let s2 = PairSchedule::new(128, DEFAULT_SEED);
    let s3 = PairSchedule::new(128, DEFAULT_SEED ^ 1);

    assert_eq!(s1, s2);
    assert_ne!(s1, s3);
    assert_eq!(s1.balance_counts(), (64, 64));

    let odd = PairSchedule::new(65, DEFAULT_SEED);
    let (ab, ba) = odd.balance_counts();
    assert_eq!(ab + ba, 65);
    assert!(ab.abs_diff(ba) == 1);
    assert_eq!(odd.order_at(65), None);
}

#[test]
fn schedule_lookup_stops_at_the_logical_end_and_the_last_word() {
    assert_eq!(PairSchedule::new(0, DEFAULT_SEED).order_at(0), None);
    let full = PairSchedule::new(usize::MAX, DEFAULT_SEED);
    assert_eq!(full.len(), MAX_PAIRS);
    for len in [63, 64, 65, MAX_PAIRS - 1, MAX_PAIRS] {
        let schedule = PairSchedule::new(len, DEFAULT_SEED);
        let last = schedule.order_at(len - 1);
        assert!(last.is_some());
        assert_eq!(last, full.order_at(len - 1));
        assert_eq!(schedule.order_at(len), None);
        assert_eq!(schedule.order_at(usize::MAX), None);
    }
}

#[test]
fn silicon_cost_model_and_code_size_regression_gate() {
    // Example rewrite: `(add (sub x y) y) => x` removes 2 integer ALU ops (8 bytes on AArch64).
    let base_a64 = SiliconCost::from_linear_ops(
        MicroArch::AppleMSeries,
        &[OpKind::IntAlu, OpKind::IntAlu],
    );
    let cand_a64 = SiliconCost::empty(MicroArch::AppleMSeries);
    let delta = match SiliconCost::diff(&base_a64, &cand_a64) {
        Ok(d) => d,
        Err(e) => panic!("same-arch diff failed: {e:?}"),
    };

    assert_eq!(delta.uops_delta, -2);
    assert_eq!(delta.critical_path_delta, -2);
    assert_eq!(delta.code_bytes_delta, -8);
    assert!(delta.is_strictly_better());
    assert!(delta.is_non_worse(0));

    // Also verify Neoverse & x86_64 deterministic modeling and mixed-arch refusal.
    let neo = SiliconCost::from_ops(
        MicroArch::ArmNeoverse,
        &[OpKind::Load, OpKind::IntMul, OpKind::Store],
        &[OpKind::Load, OpKind::IntMul],
    );
    assert_eq!(neo.code_bytes, 12);
    assert_eq!(neo.critical_path_cycles, 7);
    assert_eq!(
        SiliconCost::diff(&base_a64, &neo),
        Err(SiliconError::ArchMismatch {
            baseline: MicroArch::AppleMSeries,
            candidate: MicroArch::ArmNeoverse,
        })
    );

    let x86 = SiliconCost::from_linear_ops(
        MicroArch::X86_64Generic,
        &[OpKind::IntDiv, OpKind::IntAlu],
    );
    assert_eq!(x86.uops, 5);
    assert_eq!(x86.critical_path_cycles, 17);
    assert_eq!(x86.code_bytes, 6);

    // Code-size regression gate: even with identical runtime samples, +4 B bloat fails strict gate.
    let bloated = base_a64.with_exact_code_bytes(base_a64.code_bytes + 4);
    let bloat_delta = match SiliconCost::diff(&base_a64, &bloated) {
        Ok(d) => d,
        Err(e) => panic!("same-arch diff failed: {e:?}"),
    };
    assert!(!bloat_delta.is_non_worse(0));

    let samples = [PairedSample {
        baseline_ns: 10_000,
        candidate_ns: 10_000,
        order: PairOrder::Ab,
    }; 32];
    let mut policy = GatePolicy::strict();
    policy.bootstrap_resamples = 128;
    let stats = match analyze_paired(&samples, DEFAULT_SEED, &policy, Some(bloat_delta)) {
        Ok(s) => s,
        Err(e) => panic!("analysis failed: {e:?}"),
    };
    assert_eq!(stats.verdict, BenchVerdict::Slower);
}

#[test]
fn exact_regression_threshold_uses_the_observed_ratio() {
    // 1.0 + 0.14 rounds above 114 / 100 and would admit this exact boundary.
    let samples = [PairedSample { baseline_ns: 100, candidate_ns: 114, order: PairOrder::Ab }; 32];
    let mut policy = GatePolicy::strict();
    policy.max_regression_bps = 1_400;
    policy.bootstrap_resamples = 64;
    let stats = match analyze_paired(&samples, DEFAULT_SEED, &policy, None) {
        Ok(stats) => stats,
        Err(e) => panic!("valid threshold refused: {e:?}"),
    };
    assert_eq!(stats.verdict, BenchVerdict::Slower);
}

#[test]
fn math_and_hodges_lehmann_exactness() {
    assert_eq!(quantile_sorted(&[1.0, f64::INFINITY], 0.0), 1.0);
    assert_eq!(quantile_sorted(&[f64::INFINITY; 2], 0.25), f64::INFINITY);
    assert_eq!(quantile_sorted(&[-f64::MAX, f64::MAX], 0.5), 0.0);
    assert!(hodges_lehmann_sorted(&[1.0, f64::NAN]).is_nan());
    assert!(hodges_lehmann_sorted(&[f64::NEG_INFINITY, f64::INFINITY]).is_nan());
    assert_eq!(hodges_lehmann_sorted(&[-f64::MAX, f64::MAX]), 0.0);
    assert!(approx_eq(sqrt(0.0), 0.0, 1e-15));
    assert!(approx_eq(sqrt(2.0), core::f64::consts::SQRT_2, 1e-14));
    assert!(approx_eq(sqrt(1e-310), 1e-155, 1e-168));

    assert!(approx_eq(ln(1.0), 0.0, 1e-15));
    assert!(approx_eq(ln(core::f64::consts::E), 1.0, 1e-14));
    assert!(approx_eq(ln(0.95), -0.051_293_294_387_550_58, 1e-13));

    assert!(approx_eq(exp(0.0), 1.0, 1e-15));
    assert!(approx_eq(exp(1.0), core::f64::consts::E, 1e-14));
    assert!(approx_eq(exp(-0.051_293_294_387_550_58), 0.95, 1e-13));

    assert!(approx_eq(erfc(0.0), 1.0, 1e-6));
    assert!(approx_eq(normal_two_sided_p(1.959_964), 0.05, 1e-4));
    assert!(approx_eq(normal_two_sided_p(3.290_527), 0.001, 1e-4));

    assert_eq!(f64_to_i64_round(0.0), 0);
    assert_eq!(f64_to_i64_round(f64::from_bits(0x3fdf_ffff_ffff_ffff)), 0); // predecessor of 0.5
    assert_eq!(f64_to_i64_round(0.5), 1);
    assert_eq!(f64_to_i64_round(2.6), 3);
    assert_eq!(f64_to_i64_round(-2.6), -3);

    // Exact small-sample Wilcoxon signed-rank p-value: 4 distinct positive diffs -> 2 / 16 = 0.125.
    let small_pos = [0.01, 0.02, 0.03, 0.04];
    let w_small = wilcoxon_signed_rank(&small_pos);
    assert!(approx_eq(w_small.two_sided_p, 0.125, 1e-12));

    // Compare O(N log(1/eps)) Hodges-Lehmann against brute-force Walsh average median.
    let mut vals = [-0.08, -0.05, -0.04, -0.02, 0.01, 0.03];
    sort_f64(&mut vals);
    let mut walsh = [0.0f64; 21];
    let mut idx = 0usize;
    let mut i = 0usize;
    while i < vals.len() {
        let mut j = i;
        while j < vals.len() {
            walsh[idx] = 0.5 * (vals[i] + vals[j]);
            idx += 1;
            j += 1;
        }
        i += 1;
    }
    sort_f64(&mut walsh);
    let brute = walsh[10]; // median of 21 items
    let fast = hodges_lehmann_sorted(&vals);
    assert!(approx_eq(fast, brute, 1e-12));

    // Wilcoxon signed-rank on strictly negative diffs gives negative z and small p.
    let neg_diffs = [-0.05; 40];
    let w = wilcoxon_signed_rank(&neg_diffs);
    assert_eq!(w.non_zero_n, 40);
    assert_eq!(w.w_plus, 0.0);
    assert!(w.z_score < -5.0);
    assert!(w.two_sided_p < 1e-6);
}

#[test]
fn windows_qpc_conversion_is_exact_and_overflow_safe() {
    // 10 MHz QPC (standard modern Windows 10/11 invariant TSC frequency).
    assert_eq!(NativeClock::qpc_ticks_to_ns(10_000_000, 10_000_000), 1_000_000_000);
    assert_eq!(NativeClock::qpc_ticks_to_ns(1, 10_000_000), 100);
    // 100 days of uptime at 10 MHz: 86_400_000_000_000 ticks -> exact without u128 overflow.
    let ticks_100d = 86_400_000_000_000u64;
    assert_eq!(
        NativeClock::qpc_ticks_to_ns(ticks_100d, 10_000_000),
        8_640_000_000_000_000u64
    );
}

#[test]
fn formatters_emit_blaze_tab_and_markdown_tables() {
    let mut clock = SyntheticClock::new(1_000, 10);
    let mut config = BenchConfig::standard(DEFAULT_SEED);
    config.pairs = 48;
    config.min_warmup_iters = 4;
    config.max_warmup_iters = 8;
    config.min_resolution_multiple = 50;
    config.policy.bootstrap_resamples = 128;

    let bench = match InterleavedBench::new(config) {
        Ok(b) => b,
        Err(e) => panic!("config error: {e:?}"),
    };
    let base_s = SiliconCost::from_linear_ops(
        MicroArch::AppleMSeries,
        &[OpKind::IntAlu, OpKind::IntAlu],
    );
    let cand_s = SiliconCost::from_linear_ops(MicroArch::AppleMSeries, &[OpKind::IntAlu]);

    let res = match bench.run_with_clock(
        &mut clock,
        |clk| clk.advance_ns(100),
        |clk| clk.advance_ns(92),
        Some(base_s),
        Some(cand_s),
    ) {
        Ok(r) => r,
        Err(e) => panic!("run failed: {e:?}"),
    };

    let rows = [BenchReportRow { name: "sub_add_cancel", result: &res }];
    let tab = format_blaze_tab::<1024>(&rows);
    assert!(!tab.is_truncated());
    let tab_s = tab.as_str();
    assert!(tab_s.starts_with("[[name verdict speedup_pct"));
    assert!(tab_s.contains("[sub_add_cancel Faster "));
    assert!(tab_s.contains(" -1 -1 -4]"));

    let md = format_markdown_table::<1024>(&rows);
    assert!(!md.is_truncated());
    let md_s = md.as_str();
    assert!(md_s.contains("| Benchmark | Speedup | 99% CI | p-value |"));
    assert!(md_s.contains("| `sub_add_cancel` | +"));
    assert!(md_s.contains("-4 B | -1 / -1 cyc | **PASS (Faster)** |"));
}

#[test]
fn validation_refuses_invalid_inputs_cleanly() {
    let mut bad = BenchConfig::standard(DEFAULT_SEED);
    bad.pairs = 0;
    assert!(matches!(InterleavedBench::new(bad), Err(BenchError::InvalidConfig { .. })));

    let mut too_many = BenchConfig::standard(DEFAULT_SEED);
    too_many.pairs = MAX_PAIRS + 1;
    assert!(matches!(InterleavedBench::new(too_many), Err(BenchError::InvalidConfig { .. })));

    let policy = GatePolicy::strict();
    assert_eq!(analyze_paired(&[], DEFAULT_SEED, &policy, None), Err(StatsError::EmptySamples));

    let zero_sample = [PairedSample { baseline_ns: 0, candidate_ns: 100, order: PairOrder::Ab }];
    assert_eq!(
        analyze_paired(&zero_sample, DEFAULT_SEED, &policy, None),
        Err(StatsError::ZeroDuration { index: 0, baseline_ns: 0, candidate_ns: 100 })
    );

    // Frozen clock must fail loudly with BenchError::ClockFrozen instead of fabricating Equivalent.
    let mut frozen = SyntheticClock::new(10_000, 10);
    let mut cfg = BenchConfig::standard(DEFAULT_SEED);
    cfg.pairs = 32;
    cfg.max_batch_iters = 16;
    cfg.policy.bootstrap_resamples = 128;
    let bench = match InterleavedBench::new(cfg) {
        Ok(b) => b,
        Err(e) => panic!("config error: {e:?}"),
    };
    let frozen_res = bench.run_with_clock(&mut frozen, |_clk| 1u64, |_clk| 2u64, None, None);
    assert!(matches!(frozen_res, Err(BenchError::ClockFrozen { .. })));
}

#[test]
fn tied_signed_ranks_use_exact_small_sample_tails() {
    let tiny = f64::from_bits(1);
    let tied = wilcoxon_signed_rank(&[tiny, tiny, tiny, tiny, f64::NAN, f64::INFINITY]);
    assert_eq!(tied.non_zero_n, 4);
    assert_eq!(tied.two_sided_p, 0.125);
    // Ranks 1.5, 1.5, 3 give three of eight sign assignments in each tail.
    // Treating these as ranks 1, 2, 3 would give only two per tail.
    let mixed = wilcoxon_signed_rank(&[1.0, -1.0, 2.0]);
    assert_eq!((mixed.w_plus, mixed.w_minus, mixed.two_sided_p), (4.5, 1.5, 0.75));
    assert_eq!(wilcoxon_signed_rank(&[tiny, -tiny]).two_sided_p, 1.0);
    assert_eq!(normal_two_sided_p(-0.0), 1.0);
}

#[test]
fn paired_extreme_times_preserve_direction_and_finite_ci() -> Result<(), StatsError> {
    let mut policy = GatePolicy::strict();
    policy.bootstrap_resamples = 64;
    for baseline_ns in [1, u64::MAX - 1] {
        let sample = PairedSample { baseline_ns, candidate_ns: u64::MAX, order: PairOrder::Ab };
        let stats = analyze_paired(&[sample], DEFAULT_SEED, &policy, None)?;
        assert_eq!(stats.wilcoxon.non_zero_n, 1);
        assert!(stats.speedup_pct.is_finite() && stats.speedup_pct < 0.0);
        assert_eq!(stats.ci.lower_speedup_pct, stats.speedup_pct);
        assert_eq!(stats.ci.upper_speedup_pct, stats.speedup_pct);
        assert_eq!(stats.verdict, BenchVerdict::Inconclusive);
        if baseline_ns == 1 {
            assert_eq!(stats.speedup_bps, i64::MIN);
        }
    }
    assert_eq!(crate::log_ratio_to_speedup_pct(f64::MAX), -f64::MAX);
    assert!(crate::log_ratio_to_speedup_pct(f64::NAN).is_nan());
    Ok(())
}

#[test]
fn noisy_clock_rejects_invalid_work_and_saturates_unsigned_time() {
    let mut profile = NoisyVmProfile::hostile_shared_vm(1);
    profile.drift_period_us = f64::from_bits(1);
    let mut clock = NoisyVmClock::new(profile);
    let mut control = clock.clone();
    let start = clock.exact_now_ns();
    for invalid in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, -1.0, 0.0] {
        clock.record_work(invalid);
    }
    assert_eq!(clock.exact_now_ns(), start);
    control.record_work(100_000_000.0);
    clock.record_work(100_000_000.0);
    assert_eq!(clock.exact_now_ns(), control.exact_now_ns());
    assert!(clock.exact_now_ns() > start + 1);

    profile.throttle_ramp_per_ms = 0.0;
    profile.drift_amplitude = 0.0;
    profile.jitter_amplitude = 0.0;
    profile.spike_prob_bps = 0;
    let mut clock = NoisyVmClock::new(profile);
    let duration = 3u64 << 62;
    clock.record_work(crate::math::u64_to_f64(duration));
    assert_eq!(clock.exact_now_ns(), start + duration);
    clock.record_work(f64::MAX);
    assert_eq!(clock.exact_now_ns(), u64::MAX);
    assert!(fabs(crate::math::sin(f64::MAX)) <= 1.0);
}

#[test]
fn backward_batch_fails_before_calibration_retries() -> Result<(), BenchError> {
    let bench = InterleavedBench::new(BenchConfig::standard(DEFAULT_SEED))?;
    let mut clock = SyntheticClock::new(100, 1);
    let result = bench.run_with_clock(
        &mut clock,
        |c| *c = SyntheticClock::new(0, 1),
        |c| c.advance_ns(100),
        None,
        None,
    );
    assert!(matches!(result, Err(BenchError::ClockFrozen { batch_iters: 1, .. })));
    Ok(())
}
