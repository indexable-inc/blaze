struct Key {
    high: u128,
    low: i128,
}

enum Token {
    Pair(Key, u128),
    Unit,
}

fn wide(a: u128, b: u128) -> u128 {
    a.wrapping_mul(b)
}

fn main() {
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

    let name = "name";
    let name_ref = &name;
    assert!(core::ptr::eq(*name_ref, name) || *name_ref == name);
}
