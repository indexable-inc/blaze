fn words(text: &str) -> impl DoubleEndedIterator<Item = &str> {
    text.split_whitespace()
}

fn ends() {
    let mut words = words(" first\tsecond　café ");
    assert_eq!(words.next_back(), Some("café"));
    assert_eq!(words.next(), Some("first"));
    assert_eq!(words.next_back(), Some("second"));
    assert!(words.next().is_none());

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
    let mut stepped = (0usize..6usize).step_by(2usize);
    assert!(stepped.len() == 3);
    assert!(stepped.next_back() == Some(4usize));
    assert!(stepped.next() == Some(0usize));
    assert!(stepped.len() == 1);
    assert!(stepped.next_back() == Some(2usize));
    assert!(stepped.len() == 0 && stepped.next_back().is_none());
    let mut odd = (0usize..7usize).step_by(3usize).rev();
    assert!(odd.next() == Some(6usize));
    assert!(odd.next() == Some(3usize));
    assert!(odd.next() == Some(0usize));
    assert!(odd.next().is_none());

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

fn main() {
    slice_keys();
    ends();
    sources();
    range_queries();
    flat_map_items();
}
