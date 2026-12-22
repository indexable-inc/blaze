//! inventory = "=0.3.27"
struct Flag { short: char, name: &'static str }
inventory::collect!(Flag);
inventory::submit! { Flag { short: 'v', name: "verbose" } }
inventory::submit! { Flag { short: 'q', name: "quiet" } }
struct Hook(fn() -> usize);
inventory::collect!(Hook);
mod inner {
    inventory::submit! { super::Hook(|| 5) }
    inventory::submit! { super::Flag { short: 'h', name: "help" } }
}
struct Unused;
inventory::collect!(Unused);
fn main() {
    let mut flags: Vec<_> = inventory::iter::<Flag>.into_iter().map(|f| (f.short, f.name)).collect();
    flags.sort();
    println!("{flags:?}");
    println!("{} {}", inventory::iter::<Hook>.into_iter().map(|h| h.0()).sum::<usize>(), inventory::iter::<Unused>.into_iter().count());
}
