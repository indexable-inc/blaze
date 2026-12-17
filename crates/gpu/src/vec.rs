//! Vectors: `#[repr(C)]` structs of `f32` (or `u32`, `i32`) whose layout is the components in
//! order, so a `Vec4` in a uniform is Metal's `float4` byte for byte. The device backend lowers
//! each to a vector by its path, so arithmetic on one is one instruction there; here, on the host,
//! it is the plain `#![no_std]` Rust below.
//!
//! The swizzles the shaders read are methods (`.xy()`, `.zw()`, `.xyz()`); a swizzle written to
//! is a struct literal, as in WGSL. A conversion between float and integer vectors is a method
//! named for what it makes (`.as_ivec2()`, `.as_vec2()`), GPU `int2(v)` and `float2(v)`.
//!
//! Integer lanes follow WGSL runtime arithmetic. They wrap modulo 2^32, mask shift
//! counts to five bits and return the dividend for zero or overflowing division.

use crate::math::{to_f32, to_u32};
use core::ops::{
    Add, AddAssign, BitAnd, BitAndAssign, BitOr, BitOrAssign, BitXor, BitXorAssign, Div, DivAssign, Mul, MulAssign,
    Neg, Not, Shl, ShlAssign, Shr, ShrAssign, Sub, SubAssign,
};

/// Component-wise binary arithmetic operators with `Self` and with a scalar on either side.
macro_rules! ops {
    ($v:ident, $s:ident, $($f:ident),+) => {
        ops!(@one $v, $s, Add, add, AddAssign, add_assign, +, $($f),+);
        ops!(@one $v, $s, Sub, sub, SubAssign, sub_assign, -, $($f),+);
        ops!(@one $v, $s, Mul, mul, MulAssign, mul_assign, *, $($f),+);
        ops!(@one $v, $s, Div, div, DivAssign, div_assign, /, $($f),+);
    };
    (@lane f32, $a:expr, $op:tt, $b:expr) => { $a $op $b };
    (@lane $s:ident, $a:expr, +, $b:expr) => { $a.wrapping_add($b) };
    (@lane $s:ident, $a:expr, -, $b:expr) => { $a.wrapping_sub($b) };
    (@lane $s:ident, $a:expr, *, $b:expr) => { $a.wrapping_mul($b) };
    (@lane $s:ident, $a:expr, /, $b:expr) => { $a.checked_div($b).unwrap_or($a) };
    (@one $v:ident, $s:ident, $tr:ident, $m:ident, $tra:ident, $ma:ident, $op:tt, $($f:ident),+) => {
        impl $tr for $v {
            type Output = $v;
            #[inline]
            fn $m(self, o: $v) -> $v {
                $v { $($f: ops!(@lane $s, self.$f, $op, o.$f)),+ }
            }
        }
        impl $tr<$s> for $v {
            type Output = $v;
            #[inline]
            fn $m(self, o: $s) -> $v {
                $v { $($f: ops!(@lane $s, self.$f, $op, o)),+ }
            }
        }
        impl $tr<$v> for $s {
            type Output = $v;
            #[inline]
            fn $m(self, o: $v) -> $v {
                $v { $($f: ops!(@lane $s, self, $op, o.$f)),+ }
            }
        }
        impl $tra for $v {
            #[inline]
            fn $ma(&mut self, o: $v) {
                *self = *self $op o;
            }
        }
        impl $tra<$s> for $v {
            #[inline]
            fn $ma(&mut self, o: $s) {
                *self = *self $op o;
            }
        }
    };
}

/// Component-wise bitwise operators (`!`, `&`, `|`, `^`, `<<`, `>>`) for integer vectors.
macro_rules! int_bit_ops {
    ($v:ident, $s:ty, $($f:ident),+) => {
        impl Not for $v {
            type Output = $v;
            #[inline]
            fn not(self) -> $v {
                $v { $($f: !self.$f),+ }
            }
        }
        int_bit_ops!(@one $v, $s, BitAnd, bitand, BitAndAssign, bitand_assign, &, $($f),+);
        int_bit_ops!(@one $v, $s, BitOr, bitor, BitOrAssign, bitor_assign, |, $($f),+);
        int_bit_ops!(@one $v, $s, BitXor, bitxor, BitXorAssign, bitxor_assign, ^, $($f),+);
        int_bit_ops!(@shift $v, $s, Shl, shl, ShlAssign, shl_assign, <<, $($f),+);
        int_bit_ops!(@shift $v, $s, Shr, shr, ShrAssign, shr_assign, >>, $($f),+);
    };
    (@one $v:ident, $s:ty, $tr:ident, $m:ident, $tra:ident, $ma:ident, $op:tt, $($f:ident),+) => {
        impl $tr for $v {
            type Output = $v;
            #[inline]
            fn $m(self, o: $v) -> $v {
                $v { $($f: self.$f $op o.$f),+ }
            }
        }
        impl $tr<$s> for $v {
            type Output = $v;
            #[inline]
            fn $m(self, o: $s) -> $v {
                $v { $($f: self.$f $op o),+ }
            }
        }
        impl $tra for $v {
            #[inline]
            fn $ma(&mut self, o: $v) {
                *self = *self $op o;
            }
        }
        impl $tra<$s> for $v {
            #[inline]
            fn $ma(&mut self, o: $s) {
                *self = *self $op o;
            }
        }
    };
    (@shift $v:ident, $s:ty, $tr:ident, $m:ident, $tra:ident, $ma:ident, $op:tt, $($f:ident),+) => {
        impl $tr for $v {
            type Output = $v;
            #[inline]
            fn $m(self, o: $v) -> $v {
                $v { $($f: self.$f $op (o.$f & 31)),+ }
            }
        }
        impl $tr<u32> for $v {
            type Output = $v;
            #[inline]
            fn $m(self, o: u32) -> $v {
                $v { $($f: self.$f $op (o & 31)),+ }
            }
        }
        impl $tra for $v {
            #[inline]
            fn $ma(&mut self, o: $v) {
                *self = *self $op o;
            }
        }
        impl $tra<u32> for $v {
            #[inline]
            fn $ma(&mut self, o: u32) {
                *self = *self $op o;
            }
        }
    };
}

macro_rules! vector {
    ($(#[$doc:meta])* $v:ident, $ctor:ident, $s:ident, $($f:ident),+) => {
        $(#[$doc])*
        #[repr(C)]
        #[derive(Copy, Clone, Debug, Default, PartialEq, crate::Pod)]
        pub struct $v {
            $(pub $f: $s),+
        }

        impl crate::Value for $v {
            const TY: crate::ValueTy = crate::ValueTy::$v;
        }

        impl crate::Varying for $v {
            const KIND: crate::FieldKind = crate::FieldKind::Value {
                ty: <Self as crate::Value>::TY,
                interp: crate::Interp::Perspective,
            };
        }

        /// The vector of these components (GPU `float4(..)` and the rest).
        #[inline]
        pub const fn $ctor($($f: $s),+) -> $v {
            $v { $($f),+ }
        }

        impl $v {
            /// Every component `s`.
            #[inline]
            pub const fn splat(s: $s) -> $v {
                $v { $($f: s),+ }
            }

            /// Component-wise minimum.
            #[inline]
            pub fn min(self, o: $v) -> $v {
                $v { $($f: if o.$f < self.$f { o.$f } else { self.$f }),+ }
            }

            /// Component-wise maximum.
            #[inline]
            pub fn max(self, o: $v) -> $v {
                $v { $($f: if o.$f > self.$f { o.$f } else { self.$f }),+ }
            }

            /// Each component clamped between `lo`'s and `hi`'s: `max(lo)` then `min(hi)`, matching GPU
            /// `clamp`, so `hi` wins where `hi < lo`.
            #[inline]
            pub fn clamp(self, lo: $v, hi: $v) -> $v {
                self.max(lo).min(hi)
            }
        }

        ops!($v, $s, $($f),+);
    };
}

macro_rules! float_vector {
    ($v:ident, $f0:ident $(, $f:ident)+) => {
        float_vector!(@ $v, $f0, $f0 $(, $f)+; $($f),+);
    };
    (@ $v:ident, $f0:ident, $($f:ident),+; $($rest:ident),+) => {
        impl $v {
            /// The dot product.
            #[inline]
            pub fn dot(self, o: $v) -> f32 {
                self.$f0 * o.$f0 $(+ self.$rest * o.$rest)+
            }

            /// Its length.
            #[inline]
            pub fn length(self) -> f32 {
                crate::math::sqrt(self.dot(self))
            }

            /// Distance to `o`.
            #[inline]
            pub fn distance(self, o: $v) -> f32 {
                (self - o).length()
            }

            /// It scaled to length 1 (GPU `normalize`; NaN for the zero vector).
            #[inline]
            pub fn normalize(self) -> $v {
                self * (1.0 / self.length())
            }

            /// Component-wise absolute value.
            #[inline]
            pub const fn abs(self) -> $v {
                $v { $($f: crate::math::abs(self.$f)),+ }
            }

            /// Component-wise floor.
            #[inline]
            pub fn floor(self) -> $v {
                $v { $($f: crate::math::floor(self.$f)),+ }
            }

            /// Component-wise ceiling.
            #[inline]
            pub fn ceil(self) -> $v {
                $v { $($f: crate::math::ceil(self.$f)),+ }
            }

            /// Component-wise round (half away from zero).
            #[inline]
            pub fn round(self) -> $v {
                $v { $($f: crate::math::round(self.$f)),+ }
            }

            /// Component-wise truncation toward zero.
            #[inline]
            pub fn trunc(self) -> $v {
                $v { $($f: crate::math::trunc(self.$f)),+ }
            }

            /// Component-wise fractional part (`x - floor(x)`).
            #[inline]
            pub fn fract(self) -> $v {
                $v { $($f: crate::math::fract(self.$f)),+ }
            }

            /// Component-wise sign: -1, 0 or 1 (GPU `sign`; 0 for a zero or NaN component, unlike
            /// `f32::signum`).
            #[inline]
            pub fn sign(self) -> $v {
                $v { $($f: crate::math::sign(self.$f)),+ }
            }

            /// Each component clamped to 0 to 1.
            #[inline]
            pub fn saturate(self) -> $v {
                self.clamp($v::splat(0.0), $v::splat(1.0))
            }
        }

        impl crate::math::FloatVec for $v {
            const ZERO: Self = $v::splat(0.0);
            #[inline]
            fn dot(self, o: $v) -> f32 {
                $v::dot(self, o)
            }
            #[inline]
            fn length(self) -> f32 {
                $v::length(self)
            }
            #[inline]
            fn normalize(self) -> $v {
                $v::normalize(self)
            }
        }

        impl Neg for $v {
            type Output = $v;
            #[inline]
            fn neg(self) -> $v {
                $v { $($f: -self.$f),+ }
            }
        }
    };
}

vector!(
    /// Metal `float2` / WGSL `vec2<f32>`.
    Vec2, vec2, f32, x, y
);
vector!(
    /// Metal `float3` / WGSL `vec3<f32>`. 12 bytes, so never a field of a uniform: Metal's `float3` there is 16.
    Vec3, vec3, f32, x, y, z
);
vector!(
    /// Metal `float4` / WGSL `vec4<f32>`.
    Vec4, vec4, f32, x, y, z, w
);
vector!(
    /// Metal `uint2` / WGSL `vec2<u32>`.
    UVec2, uvec2, u32, x, y
);
vector!(
    /// Metal `uint3` / WGSL `vec3<u32>`. 12 bytes, so never a field of a uniform, like `Vec3`.
    UVec3, uvec3, u32, x, y, z
);
vector!(
    /// Metal `uint4` / WGSL `vec4<u32>`.
    UVec4, uvec4, u32, x, y, z, w
);
vector!(
    /// Metal `int2` / WGSL `vec2<i32>`.
    IVec2, ivec2, i32, x, y
);
vector!(
    /// Metal `int3` / WGSL `vec3<i32>`. 12 bytes, so never a field of a uniform, like `Vec3`.
    IVec3, ivec3, i32, x, y, z
);
vector!(
    /// Metal `int4` / WGSL `vec4<i32>`.
    IVec4, ivec4, i32, x, y, z, w
);

impl Eq for UVec2 {}
impl Eq for UVec3 {}
impl Eq for UVec4 {}
impl Eq for IVec2 {}
impl Eq for IVec3 {}
impl Eq for IVec4 {}

float_vector!(Vec2, x, y);
float_vector!(Vec3, x, y, z);
float_vector!(Vec4, x, y, z, w);

int_bit_ops!(UVec2, u32, x, y);
int_bit_ops!(UVec3, u32, x, y, z);
int_bit_ops!(UVec4, u32, x, y, z, w);
int_bit_ops!(IVec2, i32, x, y);
int_bit_ops!(IVec3, i32, x, y, z);
int_bit_ops!(IVec4, i32, x, y, z, w);

// Integer vector subtraction wraps per lane, including at i32::MIN.
impl Neg for IVec2 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        0i32 - self
    }
}

impl Neg for IVec3 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        0i32 - self
    }
}

impl Neg for IVec4 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        0i32 - self
    }
}

#[inline]
fn to_i32(x: f32) -> i32 {
    let magnitude = to_u32(crate::math::abs(x));
    if x.is_sign_negative() {
        i32::try_from(-i64::from(magnitude)).unwrap_or(i32::MIN)
    } else {
        i32::try_from(magnitude).unwrap_or(i32::MAX)
    }
}

#[inline]
fn signed_to_f32(x: i32) -> f32 {
    let magnitude = to_f32(x.unsigned_abs());
    if x < 0 { -magnitude } else { magnitude }
}

impl Vec2 {
    /// It with a third component (`float3(v.xy, z)`); `.extend(z).extend(w)` is
    /// `float4(v.xy, z, w)`.
    #[inline]
    pub const fn extend(self, z: f32) -> Vec3 {
        vec3(self.x, self.y, z)
    }

    /// Each component converted to `i32`, toward zero (`int2(v)`). The host saturates
    /// out-of-range values and maps NaN to 0, where a GPU leaves it undefined.
    #[inline]
    pub fn as_ivec2(self) -> IVec2 {
        ivec2(to_i32(self.x), to_i32(self.y))
    }

    /// Each component converted to `u32`, toward zero.
    #[inline]
    pub fn as_uvec2(self) -> UVec2 {
        uvec2(to_u32(self.x), to_u32(self.y))
    }
}

impl IVec2 {
    /// Each component converted to `f32` (`float2(v)`).
    #[inline]
    pub fn as_vec2(self) -> Vec2 {
        vec2(signed_to_f32(self.x), signed_to_f32(self.y))
    }

    #[inline]
    pub const fn extend(self, z: i32) -> IVec3 {
        ivec3(self.x, self.y, z)
    }

    #[inline]
    pub const fn yx(self) -> IVec2 {
        ivec2(self.y, self.x)
    }
}

impl IVec3 {
    #[inline]
    pub const fn xy(self) -> IVec2 {
        ivec2(self.x, self.y)
    }

    #[inline]
    pub const fn extend(self, w: i32) -> IVec4 {
        ivec4(self.x, self.y, self.z, w)
    }

    #[inline]
    pub fn as_vec3(self) -> Vec3 {
        vec3(signed_to_f32(self.x), signed_to_f32(self.y), signed_to_f32(self.z))
    }
}

impl UVec2 {
    /// Each component converted to `f32` (`float2(v)`).
    #[inline]
    pub fn as_vec2(self) -> Vec2 {
        vec2(to_f32(self.x), to_f32(self.y))
    }

    #[inline]
    pub const fn extend(self, z: u32) -> UVec3 {
        uvec3(self.x, self.y, z)
    }
}

impl UVec3 {
    #[inline]
    pub const fn xy(self) -> UVec2 {
        uvec2(self.x, self.y)
    }

    #[inline]
    pub const fn extend(self, w: u32) -> UVec4 {
        uvec4(self.x, self.y, self.z, w)
    }

    #[inline]
    pub fn as_vec3(self) -> Vec3 {
        vec3(to_f32(self.x), to_f32(self.y), to_f32(self.z))
    }
}

impl UVec4 {
    #[inline]
    pub const fn xy(self) -> UVec2 {
        uvec2(self.x, self.y)
    }

    #[inline]
    pub const fn zw(self) -> UVec2 {
        uvec2(self.z, self.w)
    }
}

impl IVec4 {
    #[inline]
    pub const fn xy(self) -> IVec2 {
        ivec2(self.x, self.y)
    }

    #[inline]
    pub const fn zw(self) -> IVec2 {
        ivec2(self.z, self.w)
    }

    #[inline]
    pub const fn xyz(self) -> IVec3 {
        ivec3(self.x, self.y, self.z)
    }
}

impl Vec3 {
    /// Cross product `self × o`.
    #[inline]
    pub const fn cross(self, o: Vec3) -> Vec3 {
        vec3(
            self.y * o.z - self.z * o.y,
            self.z * o.x - self.x * o.z,
            self.x * o.y - self.y * o.x,
        )
    }

    /// It with a fourth component (`float4(v.xyz, w)`).
    #[inline]
    pub const fn extend(self, w: f32) -> Vec4 {
        vec4(self.x, self.y, self.z, w)
    }

    #[inline]
    pub const fn xy(self) -> Vec2 {
        vec2(self.x, self.y)
    }

    #[inline]
    pub fn as_ivec3(self) -> IVec3 {
        ivec3(to_i32(self.x), to_i32(self.y), to_i32(self.z))
    }
}

impl Vec4 {
    #[inline]
    pub const fn xy(self) -> Vec2 {
        vec2(self.x, self.y)
    }

    #[inline]
    pub const fn zw(self) -> Vec2 {
        vec2(self.z, self.w)
    }

    #[inline]
    pub const fn xyz(self) -> Vec3 {
        vec3(self.x, self.y, self.z)
    }

    /// `.xyz()` under the name a colour reads it by.
    #[inline]
    pub const fn rgb(self) -> Vec3 {
        self.xyz()
    }
}
