//! The derived quantities, f64 in base units: [`Area`] (m^2), [`Volume`] (m^3), [`Mass`] (kg),
//! [`Density`] (kg/m^3). All stored results saturate at the finite endpoints and map NaN to zero.

use core::{
    marker::PhantomData,
    ops::{Add, Div, Mul, Neg, Sub},
};

use crate::{Length, kind::Kind, kind::Plain};

/// A finite base value with metre and kilogram exponents fixed by the public aliases.
#[derive(Clone, Copy, PartialEq, PartialOrd, Default)]
pub struct Quantity<K: Kind, const M: i8, const KG: i8> {
    value: f64,
    kind: PhantomData<K>,
}

/// An area, in square metres.
pub type Area<K = Plain> = Quantity<K, 2, 0>;

/// A volume, in cubic metres.
pub type Volume<K = Plain> = Quantity<K, 3, 0>;

/// A mass, in kilograms.
pub type Mass<K = Plain> = Quantity<K, 0, 1>;

/// A density, in kilograms per cubic metre.
pub type Density<K = Plain> = Quantity<K, -3, 1>;

impl<K: Kind, const M: i8, const KG: i8> Quantity<K, M, KG> {
    /// None of it.
    pub const ZERO: Self = Self { value: 0.0, kind: PhantomData };

    fn base(x: f64) -> Self {
        let value = if x.is_nan() { 0.0 } else { x.max(f64::MIN).min(f64::MAX) };
        Self { value, kind: PhantomData }
    }

    /// The magnitude.
    pub fn abs(self) -> Self {
        Self { value: self.value.abs(), kind: PhantomData }
    }

    /// The same quantity as a plain one.
    pub fn plain(self) -> Quantity<Plain, M, KG> {
        Quantity { value: self.value, kind: PhantomData }
    }
}

impl<K: Kind, const M: i8, const KG: i8> Add for Quantity<K, M, KG> {
    type Output = Self;

    fn add(self, rhs: Self) -> Self::Output {
        Self::base(self.value + rhs.value)
    }
}

impl<K: Kind, const M: i8, const KG: i8> Sub for Quantity<K, M, KG> {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self::Output {
        Self::base(self.value - rhs.value)
    }
}

impl<K: Kind, const M: i8, const KG: i8> Neg for Quantity<K, M, KG> {
    type Output = Self;

    fn neg(self) -> Self::Output {
        Self { value: -self.value, kind: PhantomData }
    }
}

impl<K: Kind, const M: i8, const KG: i8> Mul<f64> for Quantity<K, M, KG> {
    type Output = Self;

    fn mul(self, rhs: f64) -> Self::Output {
        Self::base(self.value * rhs)
    }
}

impl<K: Kind, const M: i8, const KG: i8> Div<f64> for Quantity<K, M, KG> {
    type Output = Self;

    fn div(self, rhs: f64) -> Self::Output {
        Self::base(self.value / rhs)
    }
}

impl<K: Kind, const M: i8, const KG: i8> Div for Quantity<K, M, KG> {
    type Output = f64;

    fn div(self, rhs: Self) -> Self::Output {
        self.value / rhs.value
    }
}

impl<K: Kind> core::fmt::Debug for Area<K> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Area").field("m2", &self.value).field("kind", &self.kind).finish()
    }
}

impl<K: Kind> Area<K> {
    /// `x` square metres.
    pub fn m2(x: f64) -> Self {
        Self::base(x)
    }

    /// In square metres.
    pub fn as_m2(self) -> f64 {
        self.value
    }

    /// `x` square millimetres.
    pub fn mm2(x: f64) -> Self {
        Self::base(x * 1e-6)
    }

    /// In square millimetres.
    pub fn as_mm2(self) -> f64 {
        self.value / 1e-6
    }
}

impl<K: Kind> core::fmt::Debug for Volume<K> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Volume").field("m3", &self.value).field("kind", &self.kind).finish()
    }
}

impl<K: Kind> Volume<K> {
    /// `x` cubic metres.
    pub fn m3(x: f64) -> Self {
        Self::base(x)
    }

    /// In cubic metres.
    pub fn as_m3(self) -> f64 {
        self.value
    }

    /// `x` cubic millimetres.
    pub fn mm3(x: f64) -> Self {
        Self::base(x * 1e-9)
    }

    /// In cubic millimetres.
    pub fn as_mm3(self) -> f64 {
        self.value / 1e-9
    }

    /// `x` litres.
    pub fn litres(x: f64) -> Self {
        Self::base(x * 1e-3)
    }

    /// In litres.
    pub fn as_litres(self) -> f64 {
        self.value / 1e-3
    }
}

impl<K: Kind> core::fmt::Debug for Mass<K> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Mass").field("kg", &self.value).field("kind", &self.kind).finish()
    }
}

impl<K: Kind> Mass<K> {
    /// `x` kilograms.
    pub fn kg(x: f64) -> Self {
        Self::base(x)
    }

    /// In kilograms.
    pub fn as_kg(self) -> f64 {
        self.value
    }

    /// `x` grams.
    pub fn g(x: f64) -> Self {
        Self::base(x * 1e-3)
    }

    /// In grams.
    pub fn as_g(self) -> f64 {
        self.value / 1e-3
    }

    /// `x` tonnes.
    pub fn tonnes(x: f64) -> Self {
        Self::base(x * 1e3)
    }

    /// In tonnes.
    pub fn as_tonnes(self) -> f64 {
        self.value / 1e3
    }
}

impl<K: Kind> core::fmt::Debug for Density<K> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Density").field("kg_per_m3", &self.value).field("kind", &self.kind).finish()
    }
}

impl<K: Kind> Density<K> {
    /// `x` kilograms per cubic metre.
    pub fn kg_per_m3(x: f64) -> Self {
        Self::base(x)
    }

    /// In kilograms per cubic metre.
    pub fn as_kg_per_m3(self) -> f64 {
        self.value
    }

    /// `x` grams per cubic centimetre.
    pub fn g_per_cm3(x: f64) -> Self {
        Self::base(x * 1e3)
    }

    /// In grams per cubic centimetre.
    pub fn as_g_per_cm3(self) -> f64 {
        self.value / 1e3
    }
}

impl<K1: Kind, K2: Kind> Mul<Length<K2>> for Area<K1> {
    type Output = Volume;
    /// The volume of the prism of this base and that height.
    fn mul(self, h: Length<K2>) -> Volume {
        Volume::m3(self.as_m2() * h.as_m())
    }
}

impl<K1: Kind, K2: Kind> Div<Length<K2>> for Area<K1> {
    type Output = f64;
    /// Not a length: an area over a length is a length only as f64 metres, and a length is
    /// authored, not derived, so the one way back to [`Length`] is `Length::m(..)` by name.
    fn div(self, l: Length<K2>) -> f64 {
        self.as_m2() / l.as_m()
    }
}

impl<K1: Kind, K2: Kind> Div<Volume<K2>> for Mass<K1> {
    type Output = Density;
    /// Mass per volume.
    fn div(self, v: Volume<K2>) -> Density {
        Density::kg_per_m3(self.as_kg() / v.as_m3())
    }
}

impl<K1: Kind, K2: Kind> Mul<Volume<K2>> for Density<K1> {
    type Output = Mass;
    /// The mass of that volume of this material.
    fn mul(self, v: Volume<K2>) -> Mass {
        Mass::kg(self.as_kg_per_m3() * v.as_m3())
    }
}

impl<K1: Kind, K2: Kind> Div<Density<K2>> for Mass<K1> {
    type Output = Volume;
    /// The volume this mass of that material fills.
    fn div(self, d: Density<K2>) -> Volume {
        Volume::m3(self.as_kg() / d.as_kg_per_m3())
    }
}
