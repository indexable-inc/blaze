//! unicase = "=2.10.0"
use std::{collections::{BTreeSet, HashSet}, hash::{BuildHasher, BuildHasherDefault, DefaultHasher}};
use unicase::{Ascii, UniCase};
fn main() {
    let h = BuildHasherDefault::<DefaultHasher>::default();
    for (a, b) in [("Maße", "MASSE"), ("ΣΟΣ", "σος"), ("abc", "ABC"), ("ﬄ", "FFL"), ("İ", "i̇"), ("k", "\u{212a}"), ("x", "xy"), ("", "")] {
        let (x, y) = (UniCase::new(a), UniCase::new(b)); println!("{a} {b} {} {:?} {} {} {}", x == y, x.cmp(&y), h.hash_one(x) == h.hash_one(y), Ascii::new(a) == Ascii::new(b), x.to_folded_case());
    }
    println!("{:?}", ["b", "A", "a", "B", "é", "É", "Z"].into_iter().map(UniCase::new).collect::<BTreeSet<_>>());
    println!("{}", ["b", "A", "a", "B", "é", "É"].into_iter().map(UniCase::new).collect::<HashSet<_>>().len()); println!("{} {:?}", unicase::eq("Straße", "STRASSE"), UniCase::ascii("Q").into_inner());
}
