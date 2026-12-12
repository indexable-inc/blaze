use core::cmp::Ordering;

fn main() {
    // Storage order opposes lexical order. The integer case also exposes
    // bytewise comparisons on little-endian hosts.
    let text = "za";
    let a = (&text[1..], 256u32);
    let z = (&text[..1], 1u32);
    assert!(a < z);
    assert!(a.cmp(&z) == Ordering::Less);
    assert!(("a", 1u32).cmp(&a) == Ordering::Less);
    let mut names = [z, a];
    let slice = &mut names[..];
    slice.sort_unstable_by(|x, y| x.cmp(y));
    assert!(names[0] == a);
}
