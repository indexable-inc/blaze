fn advance(count: &mut u32) -> Option<u32> {
    *count += 1;
    Some(*count)
}

fn main() {
    // The mutable capture is used only in the guard scrutinee. Its result
    // shadows the capture in the body, but not in the call to advance.
    let mut count = 0u32;
    let mut next = || true.match {
        true if let Some(count) = advance(&mut count) => count,
        _ => 0u32,
    };
    assert_eq!(next(), 1u32);
    assert_eq!(count, 1u32);

    // All contextual integer hints come from guard expressions.
    let bytes = [5u8, 7u8];
    let index = 1;
    let (offset, marker) = (2, true);
    let mut total = 0;
    let hit = match marker {
        true if let Some(n) = Some(bytes[index] + (offset + 1u8)) => n,
        _ => 0u8,
    };
    let updated = match hit {
        10 if { total += 3u64; true } => true,
        _ => false,
    };
    assert!(updated);
    assert_eq!(total, 3u64);
}
