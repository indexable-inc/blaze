//! The crate's promises, each with its oracle:
//!
//! - the exact functions (rounding, `abs`, `copysign`, `sqrt`) equal `core`'s intrinsics on
//!   drawn inputs, every bit;
//! - known values: exact where the method makes them exact, within the stated bound where not;
//! - symmetry (odd and even functions) and monotonicity on drawn inputs;
//! - every vector form equals its scalar twin lane for lane, bit for bit, at 1, 2, 4 and 8
//!   lanes, f64 and f32;
//! - [`Interval`] contains the exact result of `+ - * /` and `sqrt` on small drawn dyadic
//!   inputs, judged by exact integer arithmetic; a planted sum that is not widened and a planted
//!   product from two corners are each caught (controls);
//! - [`sin_cos_turns`] is exact at the quarter, eighth and twelfth turns.

use core::fmt;
use core::simd::Simd;
use core::simd::num::{SimdFloat, SimdInt};

use blaze_sim::{Broken, Config, NoPlant, Planted, Tape, check, controls};

use crate::{
    Interval, IntervalPlant, Real, TurnUnit, acos, asin, atan, atan2, cbrt, ceil, cos, exp, exp2, floor, hypot, ln, log2, next_down,
    next_up, pow, round, round_ties_even, sin, sin_cos_turns, sqrt, tan, trunc, ulp_distance,
};

const SPECIALS: [f64; 16] = [
    0.0,
    -0.0,
    1.0,
    -1.0,
    0.5,
    -0.5,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
    f64::MIN_POSITIVE,
    5e-324,
    -5e-324,
    1e300,
    -1e300,
    4_503_599_627_370_496.5,
    2.5,
];

/// A drawn f64: a special value, a value in a working range, or any bits.
fn draw(tape: &Tape) -> f64 {
    match tape.int_in(0u8..=3, "kind") {
        0 => *tape.one_of(&SPECIALS, "special"),
        1 => tape.f64_in(-10.0..=10.0, "small"),
        2 => tape.f64_in(-1e6..=1e6, "medium"),
        _ => tape.f64("any"),
    }
}

fn same(a: f64, b: f64) -> bool {
    a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
}

#[derive(Clone, Debug, PartialEq)]
enum MathBroken {
    /// A function differs from its reference.
    Differs { what: &'static str, x: f64, got: f64, want: f64 },
    /// A symmetry or order failed.
    Shape { what: &'static str, x: f64, y: f64 },
    /// An interval does not contain the exact result.
    Escapes { op: &'static str, a: (f64, f64), b: (f64, f64), got: (f64, f64) },
}

impl fmt::Display for MathBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MathBroken::Differs { what, x, got, want } => write!(f, "{what}({x:e}) = {got:e}, the reference says {want:e}"),
            MathBroken::Shape { what, x, y } => write!(f, "{what} fails at {x:e}, {y:e}"),
            MathBroken::Escapes { op, a, b, got } => write!(f, "{a:?} {op} {b:?} = {got:?} does not hold the exact result"),
        }
    }
}

#[test]
fn the_exact_functions_equal_cores_intrinsics() {
    check(Config::cases(4000), |tape| {
        let x = draw(tape);
        let y = draw(tape);
        let pairs: [(&'static str, f64, f64); 7] = [
            ("trunc", trunc(x), core::f64::math::trunc(x)),
            ("floor", floor(x), core::f64::math::floor(x)),
            ("ceil", ceil(x), core::f64::math::ceil(x)),
            ("round", round(x), core::f64::math::round(x)),
            ("round_ties_even", round_ties_even(x), core::f64::math::round_ties_even(x)),
            ("sqrt", sqrt(x), core::f64::math::sqrt(x)),
            ("copysign", crate::copysign(x, y), x.copysign(y)),
        ];
        for (what, got, want) in pairs {
            if !same(got, want) {
                return Err(Broken::Oracle(MathBroken::Differs { what, x, got, want }));
            }
        }
        Ok(())
    });
}

#[test]
fn sign_operations_preserve_payloads_and_arithmetic_nan_bits_match() {
    let xs = [f32::from_bits(0xff80_1234), -0.0, -1.0, 0.0];
    let lanes = Simd::from_array(xs);
    let magnitudes = crate::absf_lanes(lanes).to_array().map(f32::to_bits);
    assert_eq!(magnitudes, xs.map(crate::absf).map(f32::to_bits));
    assert_eq!(magnitudes[0], 0x7f80_1234);
    let roots = crate::sqrtf_lanes(lanes).to_array().map(f32::to_bits);
    assert_eq!(roots, xs.map(crate::sqrtf).map(f32::to_bits));
    assert_eq!(roots, [0x7fc0_0000, 0x8000_0000, 0x7fc0_0000, 0]);
    assert_eq!(pow(-0.0_f64, 1.0).to_bits(), (-0.0_f64).to_bits());
    assert_eq!(pow(f64::MAX, 1.0), f64::MAX);
}

#[test]
fn arithmetic_quiets_nan_payloads_in_scalar_and_vector_rounding_and_transcendentals() {
    let xs = [f64::from_bits(0xfff0_0000_0000_1234), f64::from_bits(0x7ff8_0000_0000_1234)];
    let lanes = Simd::from_array(xs);
    for values in [
        xs.map(trunc), xs.map(floor), xs.map(ceil), xs.map(round), xs.map(round_ties_even),
        xs.map(atan), xs.map(exp), xs.map(exp2),
        trunc(lanes).to_array(), floor(lanes).to_array(), ceil(lanes).to_array(),
        round(lanes).to_array(), round_ties_even(lanes).to_array(), atan(lanes).to_array(),
        exp(lanes).to_array(), exp2(lanes).to_array(),
    ] {
        assert_eq!(values.map(f64::to_bits), [0x7ff8_0000_0000_0000; 2]);
    }
    for zero in [trunc(-0.25_f64), ceil(-0.25_f64), round(-0.25_f64), round_ties_even(-0.5_f64), atan(-0.0_f64)] {
        assert_eq!(zero.to_bits(), (-0.0_f64).to_bits());
    }
}

#[test]
fn interval_singletons_and_signed_zero_endpoints() {
    let tiny = Interval::hull_of(f64::from_bits(1), f64::from_bits(5));
    assert_eq!(tiny.mid().to_bits(), 3);
    let wide = Interval::hull_of(-f64::MAX, f64::MAX);
    assert_eq!(wide.radius(), f64::MAX);
    assert_eq!(Interval::ENTIRE.radius(), f64::INFINITY);
    for x in [f64::NEG_INFINITY, f64::INFINITY, -0.0, 0.0] {
        let point = Interval::point(x);
        assert_eq!(point.mid().to_bits(), x.to_bits());
        assert_eq!(point.radius(), 0.0);
    }
    let neg = Interval::point(-0.0);
    let pos = Interval::point(0.0);
    assert_eq!(neg.abs().lo().to_bits(), 0);
    assert_eq!(Interval::hull_of(-1.0, 0.0).abs().lo().to_bits(), 0);
    for hull in [neg.hull(pos), pos.hull(neg)] {
        assert_eq!(hull.lo().to_bits(), (-0.0_f64).to_bits());
        assert_eq!(hull.hi().to_bits(), 0);
        assert_eq!(hull.div(neg), Interval::ENTIRE);
    }
    let fourth = Interval::hull_of(-3.0, 2.0).pow_const(4.0);
    assert_eq!(fourth.lo(), 0.0);
    assert!(fourth.contains(81.0));
}

#[test]
fn cbrt_quiets_signaling_nans_and_preserves_other_special_values() {
    let xs = [f64::from_bits(0xfff0_0000_0000_1234), -0.0, f64::INFINITY, f64::NEG_INFINITY];
    let expected = [0x7ff8_0000_0000_0000, (-0.0_f64).to_bits(), f64::INFINITY.to_bits(), f64::NEG_INFINITY.to_bits()];
    assert_eq!(xs.map(cbrt).map(f64::to_bits), expected);
    assert_eq!(cbrt(Simd::from_array(xs)).to_array().map(f64::to_bits), expected);

    let xs = [f32::from_bits(0xff80_1234), -0.0, f32::INFINITY, f32::NEG_INFINITY];
    let expected: [u32; 4] = [0x7fc0_0000, 0x8000_0000, 0x7f80_0000, 0xff80_0000];
    assert_eq!(xs.map(crate::cbrtf).map(f32::to_bits), expected);
    assert_eq!(crate::cbrtf_lanes(Simd::from_array(xs)).to_array().map(f32::to_bits), expected);
}

#[test]
fn odd_powers_widen_asymmetric_endpoints_independently() {
    let cube = Interval::hull_of(-2.0, 3.0).pow_const(3.0);
    assert!(cube.lo() > -9.0 && cube.lo() <= -8.0);
    assert!((27.0..28.0).contains(&cube.hi()));
}

#[test]
fn pow_rounds_after_applying_the_exponent_tail() {
    // The nearest f64 to -1075/3 is slightly greater than the exact quotient.
    // The high part of y ln 8 alone rounds below the tie at -1075 ln 2.
    let y = -1075.0_f64 / 3.0;
    let xs = [8.0, 8.0, 2.0, -2.0];
    let ys = [y, next_down(y), -1075.0, -1075.0];
    let expected = [1, 0, 0, (-0.0_f64).to_bits()];
    for ((x, y), bits) in xs.into_iter().zip(ys).zip(expected) {
        assert_eq!(pow(x, y).to_bits(), bits);
    }
    assert_eq!(pow(Simd::from_array(xs), Simd::from_array(ys)).to_array().map(f64::to_bits), expected);
}

#[test]
fn frobenius_preserves_range_and_special_values() {
    use crate::{Mat3, Vec3};

    let norm = |x: f64| Mat3::diagonal(Vec3::new(0.0, -x, 0.0)).frobenius();
    for x in [0.0, f64::from_bits(1), 1e-200, 1e200, f64::MAX, f64::INFINITY] {
        assert_eq!(norm(x), x);
    }
    assert!(norm(f64::NAN).is_nan());
    let scale = f64::from_bits((1023 + 600) << 52);
    assert_eq!(Mat3::diagonal(Vec3::new(3.0 * scale, 0.0, -4.0 * scale)).frobenius(), 5.0 * scale);
}

#[test]
fn extreme_vector_lengths_and_directions() {
    use crate::{Vec2, Vec3};

    for x in [f64::from_bits(1), 1e-200, 1e200, f64::MAX] {
        assert_eq!(Vec2::new(-x, 0.0).length(), x);
        let axis = Vec3::new(-x, -0.0, 0.0);
        assert_eq!(axis.length(), x);
        assert_eq!(axis.normalized().map(|v| v.to_array().map(f64::to_bits)), Some([-1.0_f64, -0.0, 0.0].map(f64::to_bits)));
        assert!(Vec3::splat(x).normalized().is_some_and(|v| (v.length() - 1.0).abs() <= f64::EPSILON));
    }
    for x in [-0.0, f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        assert!(Vec3::new(0.0, x, 0.0).normalized().is_none());
    }
}

#[test]
fn extreme_transforms_and_boxes_keep_conservative_bounds() {
    use crate::{Aabb3, Affine3, Mat3, Vec3};

    let tiny = Mat3::diagonal(Vec3::new(f64::from_bits(1), 1.0, 1.0));
    assert!(tiny.inverse().is_none());
    assert!(Affine3::general(Mat3::IDENTITY, Vec3::splat(f64::INFINITY)).is_err());
    assert_eq!(Affine3::IDENTITY.apply_box(&Aabb3::ALL), Aabb3::ALL);
    let point = Vec3::new(f64::INFINITY, f64::NEG_INFINITY, 0.0);
    let singleton = Aabb3::new(point, point);
    assert_eq!(singleton.octants(), [singleton; 8]);
    assert_eq!(singleton.half(), Vec3::ZERO);
    let extreme = Aabb3::new(
        Vec3::new(-f64::MAX, f64::MAX * 0.75, f64::from_bits(1)),
        Vec3::new(f64::MAX, f64::MAX, f64::from_bits(5)),
    );
    assert_eq!(extreme.half().x, f64::MAX);
    assert_eq!(extreme.center(), Vec3::new(0.0, f64::MAX * 0.875, f64::from_bits(3)));
    let origin = Aabb3::new(Vec3::ZERO, Vec3::ZERO);
    let far = Vec3::new(1e200, 0.0, 0.0);
    let lower = origin.gap(&Aabb3::new(far, far));
    assert!(lower > 0.0 && lower <= far.x);
}

#[test]
fn known_values() {
    assert_eq!(sin(0.0), 0.0);
    assert_eq!(cos(0.0), 1.0);
    assert_eq!(exp(0.0), 1.0);
    assert_eq!(ln(1.0), 0.0);
    assert_eq!(log2(8.0), 3.0);
    assert_eq!(log2(0.5), -1.0);
    assert_eq!(exp2(10.0), 1024.0);
    assert_eq!(exp2(-1074.0), 5e-324);
    assert_eq!(hypot(3.0, 4.0), 5.0);
    assert_eq!(atan(1.0), core::f64::consts::FRAC_PI_4);
    assert_eq!(asin(1.0), core::f64::consts::FRAC_PI_2);
    assert_eq!(acos(1.0), 0.0);
    assert_eq!(acos(-1.0), core::f64::consts::PI);
    assert_eq!(atan2(0.0, -1.0), core::f64::consts::PI);
    assert_eq!(atan2(-0.0, -1.0), -core::f64::consts::PI);
    assert_eq!(atan2(1.0, 0.0), core::f64::consts::FRAC_PI_2);
    assert_eq!(pow(2.0, 0.0), 1.0);
    assert_eq!(pow(-2.0, f64::INFINITY), f64::INFINITY);
    assert!(pow(-2.0, 0.5).is_nan());
    assert_eq!(pow(0.0, -1.0), f64::INFINITY);
    assert_eq!(pow(-0.0, -1.0), f64::NEG_INFINITY);
    assert_eq!(cbrt(-0.0).to_bits(), (-0.0f64).to_bits());
    assert_eq!(exp(1000.0), f64::INFINITY);
    assert_eq!(exp(-1000.0), 0.0);
    assert_eq!(ln(0.0), f64::NEG_INFINITY);
    assert!(ln(-1.0).is_nan());
    // Within the stated bound of the correctly rounded constants.
    let near = |got: f64, want: f64, ulps: u64| assert!(ulp_distance(got, want) <= ulps, "{got:e} against {want:e}");
    near(exp(1.0), core::f64::consts::E, 1);
    near(ln(core::f64::consts::E), 1.0, 1);
    near(sin(core::f64::consts::FRAC_PI_6), 0.5, 1);
    // Not 0.5: `FRAC_PI_3` (0x1.0c152382d7366p0) lies 1.07e-16 above pi/3, so its cosine is
    // 0.49999999999999990715..., whose correctly rounded value is 0.5 - 2^-53: two steps under 0.5,
    // because the spacing halves below 0.5. (`FRAC_PI_6` lies above pi/6 too, and its sine rounds
    // to 0.5 exactly.)
    near(cos(core::f64::consts::FRAC_PI_3), 0.499_999_999_999_999_9, 1);
    near(tan(core::f64::consts::FRAC_PI_4), 1.0, 3);
    near(cbrt(27.0), 3.0, 1);
    near(pow(2.0, 10.0), 1024.0, 12);
    near(pow(10.0, -2.0), 0.01, 6);
}

#[test]
fn whole_fractions_of_a_turn_are_exact() {
    let unit = TurnUnit::new(1_296_000_000_000).unwrap();
    let q = 324_000_000_000;
    let rt = 0.707_106_781_186_547_6;
    let r3 = 0.866_025_403_784_438_6;
    let cases: [(i64, (f64, f64)); 10] = [
        (0, (0.0, 1.0)),
        (q, (1.0, 0.0)),
        (2 * q, (0.0, -1.0)),
        (3 * q, (-1.0, 0.0)),
        (-q, (-1.0, 0.0)),
        (q / 2, (rt, rt)),
        (q / 3, (0.5, r3)),
        (2 * q / 3, (r3, 0.5)),
        (5 * q, (1.0, 0.0)),
        (-7 * q / 2, (rt, rt)),
    ];
    for (n, (s, c)) in cases {
        let (gs, gc) = sin_cos_turns(n, unit);
        assert_eq!((gs.to_bits(), gc.to_bits()), (s.to_bits(), c.to_bits()), "{n} parts");
    }
    assert!(TurnUnit::new(6).is_err());
}

#[test]
fn odd_even_and_ordered_on_drawn_inputs() {
    check(Config::cases(4000), |tape| {
        let x = tape.f64_in(-1e5..=1e5, "x");
        let y = tape.f64_in(-1e5..=1e5, "y");
        let odd: [(&'static str, fn(f64) -> f64); 5] = [("sin", sin), ("atan", atan), ("cbrt", cbrt), ("tan", tan), ("asin", asin)];
        for (what, f) in odd {
            let v = if what == "asin" { x / 1e5 } else { x };
            if !same(f(-v), -f(v)) {
                return Err(Broken::Oracle(MathBroken::Shape { what, x: v, y: -v }));
            }
        }
        if !same(cos(-x), cos(x)) {
            return Err(Broken::Oracle(MathBroken::Shape { what: "cos even", x, y: -x }));
        }
        let (lo, hi) = if x <= y { (x, y) } else { (y, x) };
        let ordered: [(&'static str, fn(f64) -> f64, f64, f64); 5] = [
            ("exp", exp, lo / 1e3, hi / 1e3),
            ("exp2", exp2, lo / 1e3, hi / 1e3),
            ("ln", ln, lo.abs().min(hi.abs()), lo.abs().max(hi.abs())),
            ("atan", atan, lo, hi),
            ("cbrt", cbrt, lo, hi),
        ];
        for (what, f, a, b) in ordered {
            if f(a) > f(b) {
                return Err(Broken::Oracle(MathBroken::Shape { what, x: a, y: b }));
            }
        }
        Ok(())
    });
}

fn lanes_equal_scalar<const N: usize>(tape: &Tape) -> Result<(), Broken<MathBroken>> {
    use crate::fns::{abs, copysign};

    let xs = core::array::from_fn(|_| draw(tape));
    let ys = core::array::from_fn(|_| draw(tape));
    let v = Simd::<f64, N>::from_array(xs);
    let w = Simd::<f64, N>::from_array(ys);
    let unary: [(&'static str, Simd<f64, N>, fn(f64) -> f64); 17] = [
        ("sin", sin(v), sin),
        ("cos", cos(v), cos),
        ("tan", tan(v), tan),
        ("asin", asin(v), asin),
        ("acos", acos(v), acos),
        ("atan", atan(v), atan),
        ("exp", exp(v), exp),
        ("exp2", exp2(v), exp2),
        ("ln", ln(v), ln),
        ("log2", log2(v), log2),
        ("cbrt", cbrt(v), cbrt),
        ("sqrt", sqrt(v), sqrt),
        ("floor", floor(v), floor),
        ("ceil", ceil(v), ceil),
        ("round", round(v), round),
        ("trunc", trunc(v), trunc),
        ("abs", abs(v), abs),
    ];
    for (what, lanes, scalar) in unary {
        for (x, got) in xs.into_iter().zip(lanes.to_array()) {
            let want = scalar(x);
            if !same(got, want) {
                return Err(Broken::Oracle(MathBroken::Differs { what, x, got, want }));
            }
        }
    }
    let binary: [(&'static str, Simd<f64, N>, fn(f64, f64) -> f64); 4] = [
        ("atan2", atan2(v, w), atan2),
        ("pow", pow(v, w), pow),
        ("hypot", hypot(v, w), hypot),
        ("copysign", copysign(v, w), copysign),
    ];
    for (what, lanes, scalar) in binary {
        for ((x, y), got) in xs.into_iter().zip(ys).zip(lanes.to_array()) {
            let want = scalar(x, y);
            if !same(got, want) {
                return Err(Broken::Oracle(MathBroken::Differs { what, x, got, want }));
            }
        }
    }
    Ok(())
}

fn lanes_case(tape: &Tape) -> Result<(), Broken<MathBroken>> {
    lanes_equal_scalar::<1>(tape)?;
    lanes_equal_scalar::<2>(tape)?;
    lanes_equal_scalar::<4>(tape)?;
    lanes_equal_scalar::<8>(tape)?;
    // The f32 forms.
    let v = Simd::<f64, 4>::from_array(core::array::from_fn(|_| draw(tape))).cast::<f32>();
    let xs = v.to_array();
    let pairs: [(&'static str, [f32; 4], fn(f32) -> f32); 4] = [
        ("sinf", crate::sinf_lanes(v).to_array(), crate::sinf),
        ("expf", crate::expf_lanes(v).to_array(), crate::expf),
        ("lnf", crate::lnf_lanes(v).to_array(), crate::lnf),
        ("atanf", crate::atanf_lanes(v).to_array(), crate::atanf),
    ];
    for (what, lanes, f) in pairs {
        for i in 0..4 {
            let s = f(xs[i]);
            if !same(f64::from(lanes[i]), f64::from(s)) {
                return Err(Broken::Oracle(MathBroken::Differs { what, x: f64::from(xs[i]), got: f64::from(lanes[i]), want: f64::from(s) }));
            }
        }
    }
    Ok(())
}

#[test]
fn every_vector_form_equals_its_scalar_twin_bit_for_bit() {
    check(Config::cases(1500), lanes_case);
}

/// An exact dyadic rational `m * 2^e`, for the containment oracle.
#[derive(Clone, Copy, Debug)]
struct Dyadic {
    m: i128,
    e: i32,
}

impl Dyadic {
    fn of(x: f64) -> Dyadic {
        if x == 0.0 {
            return Dyadic { m: 0, e: 0 };
        }
        let b = x.to_bits();
        let sign = if b >> 63 == 1 { -1 } else { 1 };
        let ex = i32::try_from((b >> 52) & 0x7ff).unwrap();
        let frac = i128::from(b & ((1 << 52) - 1));
        let (m, e) = if ex == 0 { (frac, -1074) } else { (frac | (1 << 52), ex - 1075) };
        Dyadic { m: sign * m, e }
    }

    fn add(self, o: Dyadic) -> Dyadic {
        let e = self.e.min(o.e);
        Dyadic { m: (self.m << (self.e - e)) + (o.m << (o.e - e)), e }
    }

    fn neg(self) -> Dyadic {
        Dyadic { m: -self.m, e: self.e }
    }

    fn mul(self, o: Dyadic) -> Dyadic {
        Dyadic { m: self.m * o.m, e: self.e + o.e }
    }

    /// The position of the top bit of `|m|` plus `e`: which binade the value is in.
    fn top(self) -> i64 {
        let bits = 128 - i64::from(self.m.unsigned_abs().leading_zeros());
        bits + i64::from(self.e)
    }

    /// `self <= o` exactly, for two values in one binade (the shift is then under 107 bits).
    fn le_same_binade(self, o: Dyadic) -> bool {
        self.add(o.neg()).m <= 0
    }
}

/// `a <= b` exactly: by sign and binade first, so the subtraction only meets values of one
/// binade and no shift overflows an i128.
fn dyadic_le(a: Dyadic, b: Dyadic) -> bool {
    let sa = a.m.signum();
    let sb = b.m.signum();
    if sa != sb {
        return sa < sb;
    }
    if sa == 0 {
        return true;
    }
    let (ta, tb) = (a.top(), b.top());
    if ta != tb {
        return if sa > 0 { ta < tb } else { ta > tb };
    }
    a.le_same_binade(b)
}

fn containment(tape: &Tape, plant: impl Planted<IntervalPlant>) -> Result<(), Broken<MathBroken>> {
    // Two kinds of end. Short: a 16-bit integer times 2^-12..=2^12; two of them add and
    // multiply EXACTLY, so alone they never show a missing outward step (that is how the
    // planted unwidened sum once escaped every case). Full: a whole 53-bit significand times
    // 2^-60..=2^8, so a sum across magnitudes or a product almost always rounds, and the planted
    // ends then miss the exact value on one side about half the time. Every exact value still
    // fits an i128: a Dyadic's exponent stays in -64..=8, so a sum shifts a 53-bit significand
    // by at most 72 bits (126 bits with the carry), and a product is 106 bits.
    let small = |t: &Tape| {
        if t.coin("full significand") {
            let m = t.int_in((1i64 << 52)..=((1i64 << 53) - 1), "m53");
            let e = t.int_in(-60i32..=8, "e53");
            let [m] = Simd::from_array([m]).cast::<f64>().to_array();
            let v = m * crate::exp2(f64::from(e));
            if t.coin("negative") { -v } else { v }
        } else {
            let m = t.int_in(-(1i64 << 16)..=(1 << 16), "m");
            let e = t.int_in(-12i32..=12, "e");
            f64::from(i32::try_from(m).unwrap()) * crate::exp2(f64::from(e))
        }
    };
    let ends = |t: &Tape| {
        let a = small(t);
        let b = small(t);
        if a <= b { (a, b) } else { (b, a) }
    };
    let (alo, ahi) = ends(tape);
    let (blo, bhi) = ends(tape);
    let a = Interval::new(alo, ahi).unwrap();
    let b = Interval::new(blo, bhi).unwrap();
    // A point of each: an end, or another small dyadic clamped into the interval.
    let pick = |t: &Tape, lo: f64, hi: f64| match t.int_in(0u8..=2, "at") {
        0 => lo,
        1 => hi,
        _ => small(t).clamp(lo, hi),
    };
    let x = pick(tape, alo, ahi);
    let y = pick(tape, blo, bhi);
    let (dx, dy) = (Dyadic::of(x), Dyadic::of(y));
    let inside = |r: Interval, exact: Dyadic| dyadic_le(Dyadic::of(r.lo()), exact) && dyadic_le(exact, Dyadic::of(r.hi()));
    let escapes = |op, got: Interval| MathBroken::Escapes { op, a: (alo, ahi), b: (blo, bhi), got: (got.lo(), got.hi()) };
    let sum = a.add_with(b, plant);
    if !inside(sum, dx.add(dy)) {
        return Err(Broken::Oracle(escapes("+", sum)));
    }
    let diff = a.sub(b);
    if !inside(diff, dx.add(dy.neg())) {
        return Err(Broken::Oracle(escapes("-", diff)));
    }
    let prod = a.mul_with(b, plant);
    if !inside(prod, dx.mul(dy)) {
        return Err(Broken::Oracle(escapes("*", prod)));
    }
    // x / y in q exactly when lo * y <= x <= hi * y (y > 0) or the reverse (y < 0).
    let q = a.div(b);
    if y != 0.0 && q.lo().is_finite() && q.hi().is_finite() {
        let (l, h) = (Dyadic::of(q.lo()).mul(dy), Dyadic::of(q.hi()).mul(dy));
        let ok = if y > 0.0 { dyadic_le(l, dx) && dyadic_le(dx, h) } else { dyadic_le(h, dx) && dyadic_le(dx, l) };
        if !ok {
            return Err(Broken::Oracle(escapes("/", q)));
        }
    }
    // sqrt x in r exactly when lo^2 <= x <= hi^2 (x >= 0).
    if x >= 0.0 {
        let r = a.sqrt();
        let (l, h) = (Dyadic::of(r.lo()), Dyadic::of(r.hi()));
        if !(dyadic_le(l.mul(l), dx) && dyadic_le(dx, h.mul(h))) {
            return Err(Broken::Oracle(escapes("sqrt", r)));
        }
    }
    Ok(())
}

blaze_sim::plants! {
    impl IntervalPlant breaks MathBroken {
        None,
        AddNotWidened => MathBroken::Escapes { op: "+", .. },
        MulTwoCorners => MathBroken::Escapes { op: "*", .. },
    }
}

#[test]
fn intervals_hold_the_exact_result() {
    check(Config::cases(6000), |tape| containment(tape, NoPlant));
}

#[test]
fn every_interval_plant_is_caught_by_its_invariant() {
    controls(Config::cases(6000), |tape, plant: IntervalPlant| containment(tape, plant));
}

#[test]
fn next_up_and_down_step_one_value() {
    assert_eq!(next_up(1.0), 1.0 + f64::EPSILON);
    assert_eq!(next_down(1.0), 1.0 - f64::EPSILON / 2.0);
    assert_eq!(next_up(-0.0), 5e-324);
    assert_eq!(next_down(0.0), -5e-324);
    assert_eq!(next_up(f64::INFINITY), f64::INFINITY);
    assert_eq!(next_up(f64::MAX), f64::INFINITY);
    assert_eq!(<f64 as Real>::splat(2.0), 2.0);
}
