//! The authored quantities, held exactly: [`Length`] in whole nanometres, [`Angle`] in whole
//! micro-arcseconds. One rounding at the constructor, one fixed conversion at the accessor.

use core::{
    marker::PhantomData,
    ops::{Add, Div, Mul, Neg, Sub},
};

use blaze_own::planted::{NoPlant, Planted, Plants};

use crate::{Area, kind::Kind, kind::Plain};

/// The bugs a control can plant in the rounding to the grid (D165, rule 78).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnitsPlant {
    /// The rounding as it is.
    None,
    /// A value is truncated toward zero instead of rounded to the nearest grid point.
    Truncates,
}

impl Plants for UnitsPlant {}

type GridResult<T> = Result<T, &'static str>;
const OUT_OF_RANGE: &str = "outside the range held";

/// Absolute value as an exact binary significand and exponent, including subnormals.
fn binary(x: f64) -> GridResult<(u128, i32)> {
    if !x.is_finite() {
        return Err("requires finite operands");
    }
    let bits = x.to_bits();
    let exponent = i32::try_from((bits >> 52) & 2047).map_err(|_| OUT_OF_RANGE)?;
    let fraction = u128::from(bits & ((1u64 << 52) - 1));
    if exponent == 0 {
        Ok((fraction, -1074))
    } else {
        Ok((fraction | (1u128 << 52), exponent - 1075))
    }
}

/// Apply the sign after rounding so that the extra negative endpoint is representable.
fn signed_grid(magnitude: u128, negative: bool) -> GridResult<i64> {
    if negative && magnitude == 1u128 << 63 {
        return Ok(i64::MIN);
    }
    let value = i64::try_from(magnitude).map_err(|_| OUT_OF_RANGE)?;
    Ok(if negative { -value } else { value })
}

/// An integer grid count times an exact binary scale. The product needs at most
/// 64 + 53 bits, so even a half step beside a large odd count survives until rounding.
fn to_grid(x: f64, count: i64, plant: impl Planted<UnitsPlant>) -> GridResult<i64> {
    let (sig, exp) = binary(x)?;
    let product = sig * u128::from(count.unsigned_abs());
    if product == 0 || exp <= -128 {
        return Ok(0);
    }
    let magnitude = if exp >= 0 {
        if exp.unsigned_abs() > product.leading_zeros() {
            return Err(OUT_OF_RANGE);
        }
        product << exp
    } else {
        let half = if plant.has(UnitsPlant::Truncates) { 0 } else { 1u128 << (-exp - 1) };
        (product + half) >> -exp
    };
    signed_grid(magnitude, (count < 0) != x.is_sign_negative())
}

/// Divide a grid count or binary significand by a finite, nonzero scale.
/// The numerator has at most 64 bits and the divisor at most 53 before shifting.
fn grid_quotient(n: u128, exp: i32, negative: bool, divisor: f64) -> GridResult<i64> {
    let (d, divisor_exp) = binary(divisor)?;
    if d == 0 {
        return Err("divides by zero");
    }
    let shift = exp - divisor_exp;
    if n == 0 || (shift < 0 && shift.unsigned_abs() > d.leading_zeros()) {
        // A denominator beyond u128 is more than twice any input numerator.
        return Ok(0);
    }
    // A numerator beyond u128 divided by a 53-bit significand cannot fit i64.
    if shift >= 0 && shift.unsigned_abs() > n.leading_zeros() {
        return Err(OUT_OF_RANGE);
    }
    let (num, den) = if shift >= 0 { (n << shift, d) } else { (n, d << -shift) };
    let magnitude = num / den + u128::from(num % den >= den / 2 + den % 2);
    signed_grid(magnitude, negative != divisor.is_sign_negative())
}

/// Exact constructors and operators reject invalid results at their public boundary.
#[track_caller]
fn grid_value(result: GridResult<i64>, what: &'static str) -> i64 {
    match result {
        Ok(value) => value,
        Err(cause) => panic!("{what}: {cause}"),
    }
}

/// Divide by an integral unit with a single round to nearest, ties to even.
#[blaze::pure]
fn from_grid(count: i64, unit: i64) -> f64 {
    let value = ratio(count.unsigned_abs(), unit.unsigned_abs());
    if (count < 0) != (unit < 0) { -value } else { value }
}

/// Round the ratio once, even when casting either operand would lose low bits.
#[blaze::pure]
pub(crate) fn ratio(magnitude: u64, divisor: u64) -> f64 {
    if magnitude == 0 || divisor == 0 || (magnitude <= 1u64 << 53 && divisor <= 1u64 << 53) {
        return magnitude as f64 / divisor as f64;
    }
    // Align the top bits 52 places apart. The quotient is in (2^51, 2^53),
    // so one more shift may be needed. The numerator uses at most 64 + 53 bits.
    let target = magnitude.leading_zeros() + 52;
    let leading = divisor.leading_zeros();
    let mut up = target.saturating_sub(leading);
    let down = leading.saturating_sub(target);
    let mut n = u128::from(magnitude) << up;
    let d = u128::from(divisor) << down;
    if n < d << 52 {
        n <<= 1;
        up += 1;
    }
    let q = n / d;
    let twice = (n % d) * 2;
    let rounded = q + u128::from(twice > d || (twice == d && q & 1 != 0));
    // Both the rounded significand (including a carry) and the scale are exact.
    rounded as f64 * (1u64 << down) as f64 / (1u128 << up) as f64
}

/// A length: a whole number of nanometres (see the crate's doc for why).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Length<K: Kind = Plain> {
    nm: i64,
    kind: PhantomData<K>,
}

impl<K: Kind> Length<K> {
    /// No length.
    pub const ZERO: Length<K> = Length { nm: 0, kind: PhantomData };

    /// `n` nanometres, exactly.
    pub const fn nm(n: i64) -> Length<K> {
        Length { nm: n, kind: PhantomData }
    }

    /// `x` micrometres, rounded to the nearest nanometre.
    ///
    /// # Panics
    ///
    /// When `x` is not finite or beyond +-9.2 * 10^15 micrometres.
    pub fn um(x: f64) -> Length<K> {
        Length::nm(grid_value(to_grid(x, 1_000, NoPlant), "blaze-units: Length::um"))
    }

    /// `x` millimetres, rounded to the nearest nanometre.
    ///
    /// # Panics
    ///
    /// When `x` is not finite or beyond +-9.2 * 10^12 millimetres.
    pub fn mm(x: f64) -> Length<K> {
        Length::nm(grid_value(to_grid(x, 1_000_000, NoPlant), "blaze-units: Length::mm"))
    }

    /// `x` metres, rounded to the nearest nanometre.
    ///
    /// # Panics
    ///
    /// When `x` is not finite or beyond +-9.2 * 10^9 metres.
    pub fn m(x: f64) -> Length<K> {
        Length::nm(grid_value(to_grid(x, 1_000_000_000, NoPlant), "blaze-units: Length::m"))
    }

    /// `x` millimetres through the plant seam, for the controls.
    ///
    /// # Panics
    ///
    /// When `x` is nonfinite or the result is outside the nanometre grid.
    pub fn mm_with(x: f64, plant: impl Planted<UnitsPlant>) -> Length<K> {
        Length::nm(grid_value(to_grid(x, 1_000_000, plant), "blaze-units: Length::mm"))
    }

    /// The whole nanometres: the value a key holds.
    pub const fn as_nm(self) -> i64 {
        self.nm
    }

    /// In micrometres: the nanometres as f64 divided by 10^3 (one rounding).
    pub fn as_um(self) -> f64 {
        from_grid(self.nm, 1_000)
    }

    /// In millimetres: the nanometres as f64 divided by 10^6 (one rounding).
    pub fn as_mm(self) -> f64 {
        from_grid(self.nm, 1_000_000)
    }

    /// In metres: the nanometres as f64 divided by 10^9 (one rounding): THE conversion the
    /// interpreters use, so one length is one f64 everywhere.
    pub fn as_m(self) -> f64 {
        from_grid(self.nm, 1_000_000_000)
    }

    /// The magnitude.
    ///
    /// # Panics
    ///
    /// At `i64::MIN` nanometres, which has none.
    pub fn abs(self) -> Length<K> {
        Length::nm(grid_value(self.nm.checked_abs().ok_or(OUT_OF_RANGE), "blaze-units: |Length|"))
    }

    /// Whether this is above zero.
    pub const fn is_positive(self) -> bool {
        self.nm > 0
    }

    /// The same length as a plain one: the one named way out of a kind.
    pub const fn plain(self) -> Length<Plain> {
        Length::nm(self.nm)
    }

    /// The same length as kind `K2`: the one named way into a kind.
    pub const fn of_kind<K2: Kind>(self) -> Length<K2> {
        Length::nm(self.nm)
    }
}

impl<K: Kind> Add for Length<K> {
    type Output = Length<K>;
    /// # Panics
    ///
    /// Beyond the range held.
    fn add(self, o: Length<K>) -> Length<K> {
        Length::nm(grid_value(self.nm.checked_add(o.nm).ok_or(OUT_OF_RANGE), "blaze-units: Length + Length"))
    }
}

impl<K: Kind> Sub for Length<K> {
    type Output = Length<K>;
    /// # Panics
    ///
    /// Beyond the range held.
    fn sub(self, o: Length<K>) -> Length<K> {
        Length::nm(grid_value(self.nm.checked_sub(o.nm).ok_or(OUT_OF_RANGE), "blaze-units: Length - Length"))
    }
}

impl<K: Kind> Neg for Length<K> {
    type Output = Length<K>;
    /// # Panics
    ///
    /// At `i64::MIN` nanometres.
    fn neg(self) -> Length<K> {
        Length::nm(grid_value(self.nm.checked_neg().ok_or(OUT_OF_RANGE), "blaze-units: -Length"))
    }
}

impl<K: Kind> Mul<f64> for Length<K> {
    type Output = Length<K>;
    /// The length scaled by a plain number, rounded to the nearest nanometre.
    ///
    /// # Panics
    ///
    /// When the scale is nonfinite or the result is outside the nanometre grid.
    fn mul(self, k: f64) -> Length<K> {
        Length::nm(grid_value(to_grid(k, self.nm, NoPlant), "blaze-units: Length * f64"))
    }
}

impl<K: Kind> Div<f64> for Length<K> {
    type Output = Length<K>;
    /// The length divided by a plain number, rounded to the nearest nanometre.
    ///
    /// # Panics
    ///
    /// When the divisor is zero or nonfinite, or the result is outside the nanometre grid.
    fn div(self, k: f64) -> Length<K> {
        Length::nm(grid_value(grid_quotient(u128::from(self.nm.unsigned_abs()), 0, self.nm < 0, k), "blaze-units: Length / f64"))
    }
}

impl<K: Kind> Div for Length<K> {
    type Output = f64;
    /// The ratio of two lengths of one kind: a plain number.
    fn div(self, o: Length<K>) -> f64 {
        from_grid(self.nm, o.nm)
    }
}

impl<K1: Kind, K2: Kind> Mul<Length<K2>> for Length<K1> {
    type Output = Area;
    /// The area of the rectangle the two make.
    fn mul(self, o: Length<K2>) -> Area {
        Area::m2(self.as_m() * o.as_m())
    }
}

/// Micro-arcseconds in a turn: 360 * 3600 * 10^6.
pub(crate) const MICROARCSEC_PER_TURN: i64 = 1_296_000_000_000;
/// 2 pi divided by [`MICROARCSEC_PER_TURN`], rounded to f64.
const RAD_PER_UNIT: f64 = 6.283_185_307_179_586 / 1_296_000_000_000.0;

/// An angle: a whole number of micro-arcseconds (1/1,296,000,000,000 of a turn). Not reduced to
/// one turn: a twist of two turns is two turns.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Angle<K: Kind = Plain> {
    units: i64,
    kind: PhantomData<K>,
}

impl<K: Kind> Angle<K> {
    /// No angle.
    pub const ZERO: Angle<K> = Angle { units: 0, kind: PhantomData };
    /// The parts of a turn the angle is counted in.
    pub const PER_TURN: i64 = MICROARCSEC_PER_TURN;

    /// `n` micro-arcseconds, exactly.
    pub const fn microarcsec(n: i64) -> Angle<K> {
        Angle { units: n, kind: PhantomData }
    }

    /// `x` degrees, rounded to the nearest micro-arcsecond: `30.0`, `22.5` and `0.25` land on
    /// the grid exactly, and any value with up to six decimals lands within half a unit.
    ///
    /// # Panics
    ///
    /// When `x` is not finite or beyond +-2.5 * 10^9 degrees.
    pub fn degrees(x: f64) -> Angle<K> {
        Angle::microarcsec(grid_value(to_grid(x, 3_600_000_000, NoPlant), "blaze-units: Angle::degrees"))
    }

    /// `x` turns, rounded to the nearest micro-arcsecond.
    ///
    /// # Panics
    ///
    /// When `x` is not finite or beyond the range held.
    pub fn turns(x: f64) -> Angle<K> {
        Angle::microarcsec(grid_value(to_grid(x, MICROARCSEC_PER_TURN, NoPlant), "blaze-units: Angle::turns"))
    }

    /// `x` radians, rounded to the nearest micro-arcsecond (a radian is not a whole number of
    /// them, so `radians(pi/2)` is a quarter turn only to within half a unit: write a quarter
    /// turn as `degrees(90.0)` or `turns(0.25)`).
    ///
    /// # Panics
    ///
    /// When `x` is not finite or beyond the range held.
    pub fn radians(x: f64) -> Angle<K> {
        let units = binary(x).and_then(|(sig, exp)| grid_quotient(sig, exp, x.is_sign_negative(), RAD_PER_UNIT));
        Angle::microarcsec(grid_value(units, "blaze-units: Angle::radians"))
    }

    /// The whole micro-arcseconds: the value a key holds, and what blaze-math's
    /// `sin_cos_turns(n, TurnUnit::new(Angle::PER_TURN))` takes for exact sines and cosines.
    pub const fn as_microarcsec(self) -> i64 {
        self.units
    }

    /// In degrees (one rounding).
    pub fn as_degrees(self) -> f64 {
        from_grid(self.units, 3_600_000_000)
    }

    /// In turns (one rounding).
    pub fn as_turns(self) -> f64 {
        from_grid(self.units, MICROARCSEC_PER_TURN)
    }

    /// In radians (two roundings: the integer to f64 is exact below 2^53, then one product).
    pub fn as_radians(self) -> f64 {
        self.units as f64 * RAD_PER_UNIT
    }

    /// The same angle as a plain one.
    pub const fn plain(self) -> Angle<Plain> {
        Angle::microarcsec(self.units)
    }
}

impl<K: Kind> Add for Angle<K> {
    type Output = Angle<K>;
    /// # Panics
    ///
    /// Beyond the range held.
    fn add(self, o: Angle<K>) -> Angle<K> {
        Angle::microarcsec(grid_value(self.units.checked_add(o.units).ok_or(OUT_OF_RANGE), "blaze-units: Angle + Angle"))
    }
}

impl<K: Kind> Sub for Angle<K> {
    type Output = Angle<K>;
    /// # Panics
    ///
    /// Beyond the range held.
    fn sub(self, o: Angle<K>) -> Angle<K> {
        Angle::microarcsec(grid_value(self.units.checked_sub(o.units).ok_or(OUT_OF_RANGE), "blaze-units: Angle - Angle"))
    }
}

impl<K: Kind> Neg for Angle<K> {
    type Output = Angle<K>;
    /// # Panics
    ///
    /// At `i64::MIN`.
    fn neg(self) -> Angle<K> {
        Angle::microarcsec(grid_value(self.units.checked_neg().ok_or(OUT_OF_RANGE), "blaze-units: -Angle"))
    }
}

impl<K: Kind> Mul<f64> for Angle<K> {
    type Output = Angle<K>;
    /// The angle scaled by a plain number, rounded to the nearest micro-arcsecond.
    ///
    /// # Panics
    ///
    /// When the scale is nonfinite or the result is outside the micro-arcsecond grid.
    fn mul(self, k: f64) -> Angle<K> {
        Angle::microarcsec(grid_value(to_grid(k, self.units, NoPlant), "blaze-units: Angle * f64"))
    }
}

impl<K: Kind> Div for Angle<K> {
    type Output = f64;
    /// The ratio of two angles of one kind.
    fn div(self, o: Angle<K>) -> f64 {
        from_grid(self.units, o.units)
    }
}
