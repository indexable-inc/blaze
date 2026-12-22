// What `tools/fast.sh steady` builds: constants with padding and with parts that have no value.
use std::collections::BTreeMap;
use std::mem::MaybeUninit;

#[derive(Debug, Clone, Copy)]
enum Mixed {
    Small(u8),
    Wide(u64),
    Pair(u8, u32),
}

static TABLE: [Mixed; 3] = [Mixed::Small(1), Mixed::Wide(2), Mixed::Pair(3, 4)];
static ROOM: MaybeUninit<[u64; 8]> = MaybeUninit::uninit();

fn main() {
    let mut words = BTreeMap::new();
    for row in &TABLE {
        words.insert(format!("{row:?}"), 1.5f64);
    }
    println!("{words:?} {:?}", std::hint::black_box(&ROOM).as_ptr().is_null());
}
