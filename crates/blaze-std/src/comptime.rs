//! Enum metadata for generated reflection code.

/// Minimum Blaze compiler major version supporting native comptime reflection derives.
pub const BLAZE_COMPTIME_MIN_VERSION: u32 = 2;

/// An enum with dense variant tags and their names.
pub trait TaggedEnum {
    const VARIANT_COUNT: usize;
    fn tag(&self) -> u16;
    fn variant_name(&self) -> &'static str;
}
