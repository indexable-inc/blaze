//! Small utilities local to `syntax`, moved in when `stdx` was retired (D172).

use core::fmt;

/// `Left(L)` or `Right(R)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Either<L, R> {
    Left(L),
    Right(R),
}

impl<L, R> Either<L, R> {
    #[inline]
    pub fn is_left(&self) -> bool {
        matches!(self, Either::Left(_))
    }

    #[inline]
    pub fn left(self) -> Option<L> {
        match self {
            Either::Left(l) => Some(l),
            Either::Right(_) => None,
        }
    }

    #[inline]
    pub fn as_ref(&self) -> Either<&L, &R> {
        match self {
            Either::Left(l) => Either::Left(l),
            Either::Right(r) => Either::Right(r),
        }
    }

    /// `left(l)` or `right(r)`, whichever side holds the value.
    #[inline]
    pub fn either<T>(self, left: impl FnOnce(L) -> T, right: impl FnOnce(R) -> T) -> T {
        match self {
            Either::Left(l) => left(l),
            Either::Right(r) => right(r),
        }
    }
}

impl<L: Iterator, R: Iterator<Item = L::Item>> Iterator for Either<L, R> {
    type Item = L::Item;

    #[inline]
    fn next(&mut self) -> Option<L::Item> {
        match self {
            Either::Left(l) => l.next(),
            Either::Right(r) => r.next(),
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            Either::Left(l) => l.size_hint(),
            Either::Right(r) => r.size_hint(),
        }
    }
}

impl<L: fmt::Display, R: fmt::Display> fmt::Display for Either<L, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Either::Left(l) => l.fmt(f),
            Either::Right(r) => r.fmt(f),
        }
    }
}

/// Iterator adaptors used inside `syntax`.
pub(crate) trait IterExt: Iterator {
    /// The items' `Display` forms with `sep` between them.
    #[cfg(test)]
    fn join(&mut self, sep: &str) -> String
    where
        Self::Item: fmt::Display,
    {
        use core::fmt::Write as _;

        let mut out = String::new();
        if let Some(first) = self.next() {
            write!(out, "{first}").expect("a write to a String does not fail");
            for item in self {
                out.push_str(sep);
                write!(out, "{item}").expect("a write to a String does not fail");
            }
        }
        out
    }

    /// Merges iterators each sorted by `less` into one sorted by it; of equal heads, the
    /// earlier iterator's comes first.
    fn kmerge_by<F>(self, less: F) -> KMergeBy<<Self::Item as IntoIterator>::IntoIter, F>
    where
        Self: Sized,
        Self::Item: IntoIterator,
        F: FnMut(
            &<Self::Item as IntoIterator>::Item,
            &<Self::Item as IntoIterator>::Item,
        ) -> bool,
    {
        let heads = self
            .filter_map(|it| {
                let mut it = it.into_iter();
                it.next().map(|head| (head, it))
            })
            .collect();
        KMergeBy { heads, less }
    }
}

impl<I: Iterator + ?Sized> IterExt for I {}

/// [`IterExt::kmerge_by`]: each live iterator with its next item. A step scans the heads,
/// which is the cheapest form for the few iterators its callers merge (a token's ancestors).
pub(crate) struct KMergeBy<I: Iterator, F> {
    heads: Vec<(I::Item, I)>,
    less: F,
}

impl<I: Iterator, F: FnMut(&I::Item, &I::Item) -> bool> Iterator for KMergeBy<I, F> {
    type Item = I::Item;

    fn next(&mut self) -> Option<I::Item> {
        let mut least = 0;
        for at in 1..self.heads.len() {
            if (self.less)(&self.heads[at].0, &self.heads[least].0) {
                least = at;
            }
        }
        let (_, rest) = self.heads.get_mut(least)?;
        match rest.next() {
            Some(next) => Some(core::mem::replace(&mut self.heads[least].0, next)),
            None => Some(self.heads.remove(least).0),
        }
    }
}

/// Asserts that the condition is true and evaluates to it, so always to `true`: a false one
/// panics, with `format!`-style arguments when given.
macro_rules! always {
    ($cond:expr) => {
        $crate::util::always!($cond, "assertion failed: {}", stringify!($cond))
    };

    ($cond:expr, $fmt:literal $($arg:tt)*) => {{
        let cond: bool = $cond;
        assert!(cond, $fmt $($arg)*);
        cond
    }};
}
pub(crate) use always;

/// Appends formatted text to any `core::fmt::Write`.
macro_rules! format_to {
    ($buf:expr) => ();
    ($buf:expr, $lit:literal $($arg:tt)*) => {
        {
            use ::core::fmt::Write as _;
            // We can't do ::core::fmt::Write::write_fmt($buf, format_args!($lit $($arg)*))
            // unfortunately, as that loses out on autoref behavior.
            _ = $buf.write_fmt(format_args!($lit $($arg)*))
        }
    };
}
pub(crate) use format_to;

/// Appends formatted text to any `core::fmt::Write` and returns it.
#[cfg(test)]
macro_rules! format_to_acc {
    ($buf:expr, $lit:literal $($arg:tt)*) => {
        {
            use ::core::fmt::Write as _;
            // We can't do ::core::fmt::Write::write_fmt($buf, format_args!($lit $($arg)*))
            // unfortunately, as that loses out on autoref behavior.
            _ = $buf.write_fmt(format_args!($lit $($arg)*));
            $buf
        }
    };
}
#[cfg(test)]
pub(crate) use format_to_acc;

/// Generates `From` impls that wrap values in an enum.
macro_rules! impl_from {
    ($($variant:ident $(($($sub_variant:ident),*))?),* for $enum:ident) => {
        $(
            impl From<$variant> for $enum {
                fn from(it: $variant) -> $enum {
                    $enum::$variant(it)
                }
            }
            $($(
                impl From<$sub_variant> for $enum {
                    fn from(it: $sub_variant) -> $enum {
                        $enum::$variant($variant::$sub_variant(it))
                    }
                }
            )*)?
        )*
    };
}
pub(crate) use impl_from;
