fn ends() {
    let data = [1u8, 2, 3];
    let mut iter = data.iter();
    assert!(*iter.next_back().unwrap() == 3);
    assert!(*iter.next().unwrap() == 1);
    assert!(*iter.next_back().unwrap() == 2);
    assert!(iter.next().is_none());

    let mut data = [1u8, 2, 3];
    let mut iter = data.iter_mut();
    *iter.next_back().unwrap() = 4;
    *iter.next().unwrap() = 5;
    assert!(data[0] == 5 && data[2] == 4);

    let mut chars = "aé".chars();
    assert!(chars.next_back().unwrap() == 'é');
    assert!(chars.next().unwrap() == 'a');
    assert!(chars.next_back().is_none());

    let mut iter = data.iter().copied().enumerate();
    let last = iter.next_back().unwrap();
    assert!(last.0 == 2 && last.1 == 4);
    assert!(iter.next().unwrap().0 == 0);
}

fn skipped_enumeration() {
    let mut data = [0usize, 1, 2, 3];
    let mut count = 0usize;
    for (i, &v) in data.iter().skip(1).enumerate() {
        assert!(i + 1 == v);
        count += 1;
    }
    for (i, &v) in data.iter().enumerate().skip(1).skip(1) {
        assert!(i == v);
        count += 1;
    }
    assert!(count == 5);

    // The register allocator uses this shape to link its free list.
    for (i, slot) in data.iter_mut().enumerate().skip(1) {
        *slot = i + 1;
    }
    assert!(data[0] == 0 && data[1] == 2 && data[2] == 3 && data[3] == 4);
    for (i, slot) in data.iter_mut().skip(1).enumerate().skip(1).skip(1) {
        *slot = i;
    }
    assert!(data[0] == 0 && data[1] == 2 && data[2] == 3 && data[3] == 2);
}

fn sources() {
    let mut iter = core::iter::empty::<u8>().chain(core::iter::once(9u8));
    assert!(iter.next_back().unwrap() == 9);
    assert!(iter.next().is_none());
    let mut total = 0u8;
    for value in core::iter::once(3u8).chain(core::iter::once(5u8)) {
        total += value;
    }
    assert!(total == 8);

    let value = Some(6u8);
    assert!(*value.iter().next_back().unwrap() == 6);
    assert!(value.into_iter().next().unwrap() == 6);
    let data = [1u8, 2, 3];
    let slice = &data[..];
    assert!(*slice.into_iter().next_back().unwrap() == 3);
    assert!(data.iter().skip(1).zip([4u8, 5]).all(|pair| *pair.0 + 2 == pair.1));

    let mut total = 0u8;
    for value in data.iter().filter(|value: &&u8| **value >= 2) {
        total += *value;
    }
    assert!(total == 5);
}

fn range_queries() {
    let mut range = 1usize..4;
    assert!(!range.is_empty() && range.len() == 3 && range.contains(&2));
    assert!(!range.contains(&4));
    assert!(range.next_back().unwrap() == 3);
    let hint = range.size_hint();
    assert!(hint.0 == 2 && hint.1.unwrap() == 2);
    assert!((4usize..1).is_empty());

    let mut peek = (0u8..3).map(|value| value + 1).peekable();
    assert!(peek.next_if_eq(&2).is_none());
    assert!(peek.next_if_eq(&1).unwrap() == 1);
    assert!(peek.next().unwrap() == 2);
}

struct Row(u32);

fn chained_rows(rows: &[Row]) -> impl Iterator<Item = (usize, u32)> + '_ {
    rows.iter().enumerate().flat_map(|(i, row)| {
        let prior = rows.get(i.wrapping_sub(1)).and_then(|prev| {
            (prev.0 < row.0).then_some((i, 0))
        });
        prior.into_iter().chain(core::iter::once((i, row.0)))
    })
}

fn flat_map_items() {
    let rows = [Row(1), Row(2), Row(3)];
    let expected = [1u32, 0, 2, 0, 3];
    let mut len = 0usize;
    for (index, (_, value)) in chained_rows(&rows).enumerate() {
        assert!(value == expected[index]);
        len += 1;
    }
    assert!(len == expected.len());

    let words = &[1u32, 2, 3][..];
    let bits = words.iter().copied().enumerate().flat_map(|(index, mut word)| {
        word &= 1;
        core::iter::once((index, word))
    });
    assert!(bits.count() == 3);
}

fn read_array(bytes: &[u8]) -> Result<[u8; 3], u8> {
    let result: [u8; 3] = bytes.try_into().map_err(|_| 1u8)?;
    Ok(result)
}

fn count_pairs<I: IntoIterator<Item = (usize, u8)>>(pairs: I) -> usize {
    pairs.into_iter().count()
}

fn slice_keys() {
    let data = [1u8, 2, 2];
    assert!(data.is_sorted_by_key(|&x| x));
    assert!(!data[..].is_sorted_by_key(|&x| 3u8 - x));
    assert!(data[..0].is_sorted_by_key(|&x| x));
    assert!(read_array(&data[..]).unwrap()[1] == 2);
    assert!(read_array(&data[..2]).is_err());
    assert!(count_pairs(data.iter().copied().enumerate()) == 3);
    let mut iter = data.iter().copied().enumerate();
    let pair = iter.next().unwrap();
    assert!(pair.0 == 0 && pair.1 == 1);
}

// Arena::put_iter reserves its destination using the mapped iterator's length.
fn chunk_lengths<I: ExactSizeIterator<Item = usize> + DoubleEndedIterator>(mut items: I) {
    assert_eq!(items.len(), 3usize);
    assert_eq!(items.next(), Some(2usize));
    assert_eq!(items.len(), 2usize);
    assert_eq!(items.next_back(), Some(1usize));
    assert_eq!(items.len(), 1usize);
    assert_eq!(items.next(), Some(2usize));
    assert_eq!(items.len(), 0usize);
}

fn mapped_slices() {
    let mut bytes = [1u8, 2, 3, 4, 5];
    chunk_lengths(bytes.chunks(2).map(|part| part.len()));
    chunk_lengths(bytes[..].chunks_mut(2).map(|part| part.len()));
    assert_eq!(bytes.chunks_exact(2).map(|part| part.len()).len(), 2usize);
    assert_eq!(bytes[..].windows(3).map(|part| part.len()).len(), 3usize);
    assert_eq!(bytes[..].windows(6).map(|part| part.len()).len(), 0usize);
}

fn prefix() -> impl Iterator<Item = usize> {
    (0usize..5).map_while(|i| if i == 2 { None } else { Some(i) })
}

#[derive(Clone, Copy)]
struct Total(u32);

fn combine(a: Total, b: Total) -> Total {
    Total(a.0 + b.0)
}

fn sum_totals(values: &[Total]) -> Option<Total> {
    let (&first, rest) = values.split_first()?;
    Some(rest.iter().copied().fold(first, combine))
}

fn main() {
    let totals = [Total(7), Total(35)];
    assert_eq!(sum_totals(&totals).unwrap().0, 42);
    assert_eq!(totals.iter().copied().fold(0u32, |sum, t: Total| sum + t.0), 42);
    assert_eq!(totals.iter().fold(0u32, |sum, t| sum + t.0), 42);
    let mut total = 0usize;
    for i in prefix() {
        total += i;
    }
    assert_eq!(total, 1usize);
    mapped_slices();
    skipped_enumeration();
    slice_keys();
    ends();
    sources();
    range_queries();
    flat_map_items();
}
