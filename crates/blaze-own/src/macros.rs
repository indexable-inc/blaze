/// A [`Vec`](crate::Vec) of the values given, in the allocator given first:
/// `vec_in![alloc; a, b, c]`, or `vec_in![alloc; value; n]` for `n` clones of `value`. There is
/// no form without an allocator.
#[macro_export]
macro_rules! vec_in {
    ($alloc:expr $(;)?) => {
        $crate::Vec::new_in($alloc)
    };
    ($alloc:expr; $value:expr; $n:expr) => {
        $crate::Vec::from_elem_in($value, $n, $alloc)
    };
    ($alloc:expr; $($value:expr),* $(,)?) => {
        $crate::Vec::from_array_in([$($value),*], $alloc)
    };
}

/// `format!` into the allocator given first: `format_in!(frame, "{name}-{n}")` is a
/// [`String<&Frame>`](crate::String).
#[macro_export]
macro_rules! format_in {
    ($alloc:expr, $($arg:tt)*) => {
        $crate::text::format($alloc, ::core::format_args!($($arg)*))
    };
}

/// `format!` into the arena given first: `frame_format!(arena, "{name}-{n}")` is a
/// [`FrameString<'a>`](crate::FrameString) for an `arena: Arena<'a>` (or `&Arena<'a>`), the
/// unmanaged form of `format_in!` (`.into_str()` when it is finished). The whole text in one
/// call: `blaze_text::text_in_arena` when the parts are `Put` writes instead of `Display`.
#[macro_export]
macro_rules! frame_format {
    ($arena:expr, $($arg:tt)*) => {{
        // A coercion site: `&Arena` as it is, `&&Arena` by auto-deref.
        let arena: &$crate::Arena<'_> = &$arena;
        $crate::frame_string::frame_format(arena, ::core::format_args!($($arg)*))
    }};
}

/// `format!` appended to the caller's buffer, in place of a new string: `format_into!(&mut
/// buf, "{name}-{n}")` writes into `buf` (a [`String<A>`](crate::String) or any `fmt::Write`),
/// so a loop that formats reuses one buffer and allocates only when it grows.
#[macro_export]
macro_rules! format_into {
    ($out:expr, $($arg:tt)*) => {
        $crate::text::format_into($out, ::core::format_args!($($arg)*))
    };
}

/// Zero-proc-macro declarative macro that generates `From<Inner>` for each single-payload
/// variant of an enum without hand-writing repetitive `impl From<...> for ...` blocks.
///
/// Lives in `blaze-own` so every leaf crate can use `blaze_own::enum_from!` without depending on
/// `blaze-std` (which re-exports it as `bstd::enum_from!`).
///
/// # Examples
/// ```ignore
/// blaze_own::enum_from!(AppError { Io(IoErr), Parse(ParseErr) });
/// blaze_own::enum_from!(<'a, T: Copy> GenericErr<'a, T> { Borrowed(&'a str), Val(T) });
/// ```
#[macro_export]
macro_rules! enum_from {
    (
        $name:ident {
            $($variant:ident($ty:ty)),+ $(,)?
        }
    ) => {
        $(
            impl ::core::convert::From<$ty> for $name {
                #[inline]
                fn from(v: $ty) -> Self {
                    Self::$variant(v)
                }
            }
        )+
    };
    (
        <$lt:lifetime> $name:ident<$ga:lifetime> {
            $($variant:ident($ty:ty)),+ $(,)?
        }
    ) => {
        $(
            impl<$lt> ::core::convert::From<$ty> for $name<$ga> {
                #[inline]
                fn from(v: $ty) -> Self {
                    Self::$variant(v)
                }
            }
        )+
    };
    (
        <$t:ident> $name:ident<$gt:ident> {
            $($variant:ident($ty:ty)),+ $(,)?
        }
    ) => {
        $(
            impl<$t> ::core::convert::From<$ty> for $name<$gt> {
                #[inline]
                fn from(v: $ty) -> Self {
                    Self::$variant(v)
                }
            }
        )+
    };
    (
        <$lt:lifetime, $t:ident> $name:ident<$ga:lifetime, $gt:ident> {
            $($variant:ident($ty:ty)),+ $(,)?
        }
    ) => {
        $(
            impl<$lt, $t> ::core::convert::From<$ty> for $name<$ga, $gt> {
                #[inline]
                fn from(v: $ty) -> Self {
                    Self::$variant(v)
                }
            }
        )+
    };
    (
        <$lt:lifetime, $t:ident : $tb:path> $name:ident<$ga:lifetime, $gt:ident> {
            $($variant:ident($ty:ty)),+ $(,)?
        }
    ) => {
        $(
            impl<$lt, $t: $tb> ::core::convert::From<$ty> for $name<$ga, $gt> {
                #[inline]
                fn from(v: $ty) -> Self {
                    Self::$variant(v)
                }
            }
        )+
    };
    (
        <$t1:ident, $t2:ident> $name:ident<$g1:ident, $g2:ident> {
            $($variant:ident($ty:ty)),+ $(,)?
        }
    ) => {
        $(
            impl<$t1, $t2> ::core::convert::From<$ty> for $name<$g1, $g2> {
                #[inline]
                fn from(v: $ty) -> Self {
                    Self::$variant(v)
                }
            }
        )+
    };
}

#[cfg(test)]
mod enum_from_tests {
    #[derive(Debug, PartialEq, Eq)]
    struct Alpha(u32);
    #[derive(Debug, PartialEq, Eq)]
    struct Beta(u8);

    #[derive(Debug, PartialEq, Eq)]
    enum Simple {
        A(Alpha),
        B(Beta),
        Unit,
    }
    enum_from!(Simple { A(Alpha), B(Beta) });

    #[derive(Debug, PartialEq, Eq)]
    struct Wrap<T>(T);

    #[derive(Debug, PartialEq, Eq)]
    enum Generic<'a, T> {
        Text(&'a str),
        Owned(Wrap<T>),
    }
    enum_from!(<'a, T> Generic<'a, T> { Text(&'a str), Owned(Wrap<T>) });

    #[test]
    fn enum_from_generates_concrete_and_generic_impls() {
        let a: Simple = Alpha(7).into();
        let b: Simple = Beta(3).into();
        assert_eq!(a, Simple::A(Alpha(7)));
        assert_eq!(b, Simple::B(Beta(3)));
        assert_ne!(a, Simple::Unit);

        let t: Generic<'_, u64> = "hi".into();
        let o: Generic<'_, u64> = Wrap(42u64).into();
        assert_eq!(t, Generic::Text("hi"));
        assert_eq!(o, Generic::Owned(Wrap(42)));
    }
}
