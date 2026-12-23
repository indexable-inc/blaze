// A literal that a macro passes on begins no type, so the arm with `$native:ty` fails and the next one is tried.
macro_rules! show { ($($t:tt)*) => { println!("{}", stringify!($($t)*)); } }
macro_rules! impl_endian {
    ( @$class:ident $native:ty $(= $prim:ty)?, $ne:ident = $ne_doc:literal ) => { impl_endian!(@$class $ne_doc NativeEndian<$native> as $ne $(= $prim)?); };
    (@$class:ident $doc:literal $endian:ident<$ne:ty> as $alias:ident $(= $prim:ty)?) => { show!($class $doc $endian $ne $alias $($prim)?) };
}
fn main() {
    impl_endian!( @nonzero NonZeroU16 = u16, NonZeroU16_ne = "`NativeEndian<NonZeroU16>`" );
    impl_endian!( @atomic AtomicU32 = u32, AtomicU32_ne = "`NativeEndian<AtomicU32>`" );
    impl_endian!( @signed_int i16, i16_ne = "`NativeEndian<i16>`" );
}
