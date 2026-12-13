struct Key {
    high: u128,
    low: i128,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Digest([u8; 32]);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct ItemKey(Digest);

enum Token {
    Pair(Key, u128),
    Unit,
}

fn wide(a: u128, b: u128) -> u128 {
    a.wrapping_mul(b)
}

fn check_slice_sort() {
    let mut comparisons = 0usize;
    let mut values = [0usize; 256];
    for i in 0..256usize {
        values[i] = i / 2;
    }
    values[..0].sort_unstable_by(|x, y| { comparisons += 1; y.cmp(x) });
    values[..1].sort_unstable_by(|x, y| { comparisons += 1; y.cmp(x) });
    assert!(comparisons == 0);
    values[..].sort_unstable_by(|x, y| { comparisons += 1; y.cmp(x) });
    for i in 0..256usize {
        assert!(values[i] == (255 - i) / 2);
    }
    // Four comparisons per element per level leaves room for heapsort.
    // Insertion sort takes 32,640 comparisons in this reverse order.
    assert!(comparisons > 0 && comparisons <= 4 * 256 * 8);

    let mask = 1usize;
    values[..].sort_unstable_by_key(|x| *x ^ mask);
    for i in 0..256usize {
        assert!(values[i] == ((i / 2) ^ mask));
    }
    // Both stable entry points must preserve the input order within each key.
    let mut rows = [(0usize, 0usize); 64];
    for i in 0..64usize {
        rows[i] = (i % 2, 63 - i);
    }
    rows[..].sort_by_key(|row| row.0 ^ mask);
    for i in 0..32usize {
        assert!(rows[i] == (1, 62 - 2 * i));
        assert!(rows[i + 32] == (0, 63 - 2 * i));
    }
    rows[..].sort_by(|x, y| x.0.cmp(&y.0));
    for i in 0..32usize {
        assert!(rows[i] == (0, 63 - 2 * i));
        assert!(rows[i + 32] == (1, 62 - 2 * i));
    }
}

fn main() {
    check_slice_sort();
    let high = 1u128 << 100u32;
    assert!(wide(high, 3) == (high + high + high));
    let mut bits = high | 5u128;
    bits &= !1u128;
    bits >>= 2u32;
    assert!(bits == ((high >> 2u32) + 1u128));
    assert!(bits / 3u128 * 3u128 + bits % 3u128 == bits);

    let negative = -(1i128 << 100u32);
    assert!((negative >> 96u32) == -16i128);
    assert!((negative & 7i128) == 0i128);
    assert!((!negative & 7i128) == 7i128);
    assert!(((negative as u128) as i128) == negative);
    assert!((high as u64) == 0u64);
    assert!(u128::from_le_bytes([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) == (1u128 << 64u32));

    let a = Key { high, low: negative };
    let b = Key { high, low: -1i128 };
    assert!(&a != &b);
    assert!((&a, "name") < (&b, "name"));
    let x = Token::Pair(a, high);
    let y = Token::Pair(Key { high, low: negative }, high);
    assert!(&x == &y);
    assert!(x != Token::Unit);

    let signed = Key { high: 3u128, low: -4i128 };
    assert!(matches!(&signed, Key { high: 3, low: -5..=-4 }));
    assert!(!matches!(&signed, Key { high: 3, low: -5..-4 }));
    assert!(matches!(negative, ..=-4));
    assert!(matches!(high, 4..));
    assert!(matches!(Token::Pair(signed, 3u128), Token::Pair(Key { high: 3, .. }, ..)));
    assert!(matches!(u128::MAX, u128::MAX));
    assert!(matches!(i128::MIN, i128::MIN));

    let mut keys = [(high, -1i128), (3u128, 9i128), (high, negative)];
    keys[..].sort_unstable();
    assert!(keys[0] == (3u128, 9i128));
    assert!(keys[1] == (high, negative));
    assert!(keys[2] == (high, -1i128));

    // OriginColumn sorts 84-byte marks. Exercise duplicate keys across partitions,
    // unsigned ordering at the first byte and ties broken at the last byte.
    let mut marks = [[0u8; 84]; 64];
    for i in 0..64usize {
        marks[i][0] = if i % 2 == 0 { 255u8 } else { 0u8 };
        marks[i][83] = ((63 - i) / 4) as u8;
    }
    marks[..0].sort();
    marks[..].sort_unstable();
    for i in 0..64usize {
        assert!(marks[i][0] == if i < 32 { 0u8 } else { 255u8 });
        assert!(marks[i][83] == ((i % 32) / 2) as u8);
    }

    let mut wrapped = [ItemKey(Digest([0u8; 32])); 64];
    for i in 0..64usize {
        wrapped[i].0.0[31] = (255 - i) as u8;
    }
    wrapped[..].sort();
    for i in 0..64usize {
        assert!(wrapped[i].0.0[31] == (192 + i) as u8);
    }

    let name = "name";
    let name_ref = &name;
    assert!(core::ptr::eq(*name_ref, name) || *name_ref == name);
}
