fn update(row: &mut [u32]) {
    let mut live = 0u32;
    for pair in row.rchunks_exact_mut(2) {
        let [read, write] = pair else { panic!("incomplete instruction") };
        live += *write;
        *read = live;
    }
}

fn main() {
    let mut row = [9u32, 1, 2, 3, 4, 5, 6];
    let mut pairs = row.rchunks_exact(2);
    assert_eq!(pairs.len(), 3usize);
    assert_eq!(pairs.next().unwrap()[0], 5u32);
    assert_eq!(pairs.next_back().unwrap()[0], 1u32);
    assert_eq!(pairs.next().unwrap()[1], 4u32);
    assert!(pairs.next_back().is_none());
    assert_eq!(pairs.remainder()[0], 9u32);
    let mut forward = row.chunks_exact(2);
    assert_eq!(forward.next_back().unwrap()[0], 4u32);
    assert_eq!(forward.remainder()[0], 6u32);
    update(&mut row);
    assert_eq!(row[0], 9u32);
    assert_eq!(row[1], 12u32);
    assert_eq!(row[3], 10u32);
    assert_eq!(row[5], 6u32);
    let mut chunks = row.rchunks_exact_mut(3);
    chunks.next_back().unwrap()[2] = 8;
    chunks.into_remainder()[0] = 7;
    assert_eq!(row[0], 7u32);
    assert_eq!(row[3], 8u32);
    let mut short = row.rchunks_exact(8);
    assert!(short.next().is_none());
    assert_eq!(short.remainder().len(), 7usize);
    let empty: &[u32] = &row[..0];
    assert_eq!(empty.rchunks_exact(2).len(), 0usize);
}
