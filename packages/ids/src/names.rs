//! Name ordering for determinism (docs/plan.md, "Sorting and ordering"). With the `radix` feature:
//! a radix sort of each name's [`order_key`], then the bytes only within a run of one key.
//!
//! Names that are interned symbols carry their order key already (`intern::Symbol::cmp_order`);
//! this is for byte strings that aren't: linker symbol names, paths, test names.
//!
//! Cost: one 8-byte load per name per pass of `radix::sort_by_key`, then a comparison sort of
//! each run of names sharing their first 8 bytes.

#[cfg(feature = "radix")]
use core::cmp::Ordering;

#[cfg(feature = "radix")]
use crate::radix;

/// The order key of a name: its first 8 bytes big-endian, zero-padded. Two keys compare as the
/// names' first 8 bytes do, so `order_key(a) < order_key(b)` implies `a < b` and only equal
/// keys need the bytes compared. `intern` re-exports it as `intern::order_key`.
#[inline]
pub const fn order_key(bytes: &[u8]) -> u64 {
    let mut remaining = bytes;
    let mut key = 0u64;
    let mut shift = 64;
    while let [byte, rest @ ..] = remaining {
        shift -= 8;
        key |= blaze_int::Cast::<u8, u64>::widen(*byte) << shift;
        if shift == 0 {
            break;
        }
        remaining = rest;
    }
    key
}

/// Sorts `items` by the bytes of `name`, stably: the order of
/// `items.sort_by(|a, b| name(a).cmp(name(b)))`. At most 2^32 items.
#[cfg(feature = "radix")]
pub fn sort_by_name<T>(items: &mut [T], name: impl Fn(&T) -> &[u8]) {
    sort_by_key_then(items, |it| order_key(name(it)), |a, b| name(a).cmp(name(b)));
}

/// [`sort_by_name`] for names kept outside the items, such as indices into a table of names.
#[cfg(feature = "radix")]
pub fn sort_by_name_in<'n, T>(items: &mut [T], name: impl Fn(&T) -> &'n [u8]) {
    sort_by_key_then(items, |it| order_key(name(it)), |a, b| name(a).cmp(name(b)));
}

/// Sorts `items` stably by `cmp`, of which `key` is a coarser order: `key(a) < key(b)` implies
/// `cmp(a, b)` is `Less`.
#[cfg(feature = "radix")]
fn sort_by_key_then<T>(items: &mut [T], key: impl Fn(&T) -> u64, cmp: impl Fn(&T, &T) -> Ordering) {
    if items.len() <= radix::SMALL {
        items.sort_by(&cmp);
        return;
    }
    radix::sort_by_key(items, &key);
    let mut remaining = items;
    while let Some((first, rest)) = remaining.split_first() {
        let run = key(first);
        let len = 1 + rest.iter().take_while(|item| key(*item) == run).count();
        let (group, tail) = remaining.split_at_mut(len);
        if len > 1 {
            group.sort_by(&cmp);
        }
        remaining = tail;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rng::SplitMix64;

    /// `n` names over few bytes and lengths around 8, so that many share an order key and
    /// many are equal, each with its place in the input to check stability.
    fn names(seed: u64, n: usize) -> Vec<(Vec<u8>, usize)> {
        let mut rng = SplitMix64::new(seed);
        let alphabet = [0u8, b'a', b'b', 0x7f, 0xff];
        (0..n)
            .map(|at| {
                let len = rng.index(13);
                ((0..len).map(|_| alphabet[rng.index(alphabet.len())]).collect(), at)
            })
            .collect()
    }

    #[test]
    fn order_keys() {
        assert_eq!(order_key(b""), 0);
        assert_eq!(order_key(b"a"), 0x61 << 56);
        assert_eq!(order_key(b"abcdefgh"), u64::from_be_bytes(*b"abcdefgh"));
        assert_eq!(order_key(b"abcdefghij"), u64::from_be_bytes(*b"abcdefgh"));
        assert_eq!(order_key(b"a\0"), order_key(b"a"));
    }

    #[test]
    fn order_keys_agree_with_bytes() {
        let names = names(1, if cfg!(miri) { 200 } else { 2_000 });
        for (a, _) in &names {
            for (b, _) in names.iter().step_by(7) {
                let (ka, kb) = (order_key(a), order_key(b));
                if ka != kb {
                    assert_eq!(ka.cmp(&kb), a.cmp(b), "{a:?} against {b:?}");
                }
            }
        }
    }

    #[test]
    fn sorts_as_a_stable_byte_sort() {
        // Under Miri, each side of the radix sort's small cut and one size past it.
        let most = if cfg!(miri) { 2 * radix::SMALL + 3 } else { 70_000 };
        let sizes = [0, 1, 2, 40, radix::SMALL, radix::SMALL + 1, 3_000.min(most), most];
        for (seed, n) in (2..).zip(sizes) {
            let mut ours = names(seed, n);
            let mut reference = ours.clone();
            sort_by_name(&mut ours, |it| it.0.as_slice());
            reference.sort_by(|a, b| a.0.cmp(&b.0));
            assert_eq!(ours, reference, "{n} names");
        }
    }

    #[test]
    fn sorts_indices_by_the_names_they_point_at() {
        for n in [10, 500] {
            let names = names(10, n);
            let mut ours: Vec<u32> = (0..u32::try_from(names.len()).unwrap()).rev().collect();
            let mut reference = ours.clone();
            sort_by_name_in(&mut ours, |&it| names[blaze_int::idx(it)].0.as_slice());
            reference.sort_by(|&a, &b| names[blaze_int::idx(a)].0.cmp(&names[blaze_int::idx(b)].0));
            assert_eq!(ours, reference, "{n} names");
        }
    }
}
