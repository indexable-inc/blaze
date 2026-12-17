#[derive(Copy)]
struct Stamp(u8);
impl Clone for Stamp {
    fn clone(&self) -> Self { Stamp(self.0 + 1) }
}

static mut TOKEN_DROPS: u8 = 0;
struct Token(u8);
impl Clone for Token {
    fn clone(&self) -> Self { Token(self.0 + 1) }
}
impl Drop for Token {
    fn drop(&mut self) {
        assert!(self.0 != 0);
        unsafe { TOKEN_DROPS += 1; }
    }
}

struct Counter {
    front: u8,
    end: u8,
}

impl Iterator for Counter {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        if self.front == self.end {
            return None;
        }
        let value = self.front;
        self.front += 1;
        Some(value)
    }
}

impl DoubleEndedIterator for Counter {
    fn next_back(&mut self) -> Option<u8> {
        if self.front == self.end {
            return None;
        }
        self.end -= 1;
        Some(self.end)
    }
}

fn counter() -> Counter {
    Counter { front: 0, end: 5 }
}

struct Refs<'a> {
    item: Option<&'a u8>,
}

impl<'a> Iterator for Refs<'a> {
    type Item = &'a u8;

    fn next(&mut self) -> Option<&'a u8> {
        let item = self.item;
        self.item = None;
        item
    }
}

fn subtract(acc: u8, value: u8) -> u8 {
    acc - value
}

fn some_sum(acc: u8, value: u8) -> Option<u8> {
    if value == 3 { None } else { Some(acc + value) }
}

fn ok_sum(acc: u8, value: u8) -> Result<u8, u8> {
    if value == 3 { Err(value) } else { Ok(acc + value) }
}

fn ranges() {
    let values: Vec<u8> = (0..5u8).filter(|x| *x % 2 == 0).map(|x| x + 1).collect();
    assert!(values.len() == 3);
    assert!(values.as_slice()[0] == 1 && values.as_slice()[1] == 3 && values.as_slice()[2] == 5);
    assert!((0..5u8).any(|x| x == 3));
    assert!((0..5u8).all(|x| x < 5));
    assert!((0..5u8).count() == 5);
    assert!((0..5u8).sum::<u8>() == 10);
    assert!((0..5u8).fold(1u8, |acc, x| acc + x) == 11);
    let values = [9u8, 3, 2];
    assert!(matches!(values.iter().copied().reduce(subtract), Some(4)));
    let reduced = [[1u8], [2u8]].into_iter().reduce(|_, b| b);
    assert!(matches!(reduced, Some(row) if row[0] == 2));
    assert!((0..0u8).reduce(|a, b| a + b).is_none());
    assert!(matches!((7..8u8).reduce(|a, b| a + b), Some(7)));
    assert!(matches!([..3usize].iter().copied().next(), Some(r) if r.end == 3));
    assert!(matches!([..=3usize].iter().copied().next(), Some(r) if r.end == 3));
    assert!((0..=5u8).count() == 6);
    assert!((253..=255u8).count() == 3);
    assert!((255..=255u8).rev().next().unwrap() == 255);
    let mut empty = 255..=253u8;
    assert!(empty.next().is_none());
    assert!((253..=255u8).last().unwrap() == 255);
    assert!((253..=255u8).rev().last().unwrap() == 253);
}

fn custom() {
    assert!(counter().map(|x| x + 1).filter(|x| *x > 2).count() == 3);
    assert!(counter().enumerate().any(|pair| pair.0 == 3 && pair.1 == 3));
    assert!(counter().all(|x| x < 5));
    assert!(counter().chain(counter()).count() == 10);
    assert!(counter().zip(5..10u8).all(|pair| pair.0 + 5 == pair.1));
    assert!(counter().filter_map(|x| if x < 2 { Some(x + 1) } else { None }).sum::<u8>() == 3);
    assert!(counter().skip(1).take(2).sum::<u8>() == 3);
    assert!(counter().flat_map(|x| 0..x).count() == 10);
    assert!((0..0u8).flat_map(|_| core::iter::once(Token(1))).count() == 0);
    assert!((0u8..2u8).flat_map(|_| core::iter::once(Token(1)).take(0)).count() == 0);
    unsafe { assert!(TOKEN_DROPS == 2); }
    let mut peekable = counter().peekable();
    assert!(*peekable.peek().unwrap() == 0);
    assert!(*peekable.peek().unwrap() == 0);
    assert!(peekable.next().unwrap() == 0);
    assert!(peekable.next().unwrap() == 1);
    assert!(counter().find(|x| *x == 2).unwrap() == 2);
    assert!(counter().find_map(|x| if x == 2 { Some(x + 1) } else { None }).unwrap() == 3);
    assert!(counter().position(|x| x == 3).unwrap() == 3);
    assert!(counter().fold(0u8, |acc, x| acc + x) == 10);
    let values = counter().collect::<Vec<u8>>();
    assert!(values.len() == 5 && values.as_slice()[4] == 4);
    assert!(counter().rev().next().unwrap() == 4);
    let value = 42u8;
    assert!((Refs { item: Some(&value) }).copied().next().unwrap() == 42);
    assert!((Refs { item: Some(&value) }).cloned().next().unwrap() == 42);
    let stamps = [Stamp(41)];
    assert!(stamps.iter().copied().next().unwrap().0 == 41);
    assert!(stamps.iter().cloned().next().unwrap().0 == 42);
    let nested: Result<Option<([Stamp; 2], u8)>, u8> = Ok(Some(([Stamp(40), Stamp(41)], 3)));
    match core::iter::once(&nested).cloned().next() {
        Some(Ok(Some((pair, tag)))) => assert!(pair[0].0 == 41 && pair[1].0 == 42 && tag == 3),
        _ => assert!(false),
    }
    let tokens = [Token(41)];
    assert!(tokens.iter().cloned().next().unwrap().0 == 42);
    assert!(core::iter::once(&tokens[0]).cloned().next().unwrap().0 == 42);
    assert!(tokens[0].0 == 41);
    let mut total = 0u8;
    counter().for_each(|x| total += x);
    assert!(total == 10);
}

fn terminals() {
    assert!(counter().min().unwrap() == 0);
    assert!(counter().max().unwrap() == 4);
    assert!(counter().nth(2).unwrap() == 2);
    assert!(counter().into_iter().eq(0..5u8));
    assert!(!counter().eq(0..4u8));
    assert!(!counter().eq(1..6u8));
    let mut it = counter();
    assert!(it.by_ref().take(2).count() == 2);
    assert!(it.next().unwrap() == 2);

    let mut opts = 0..5u8;
    assert!(opts.try_fold(0u8, some_sum).is_none());
    assert!(opts.next().unwrap() == 4);
    assert!((0..3u8).try_fold(0u8, some_sum).unwrap() == 3);
    let mut results = 0..5u8;
    assert!(results.try_fold(0u8, ok_sum).is_err());
    assert!(results.next().unwrap() == 4);
    assert!((0..3u8).try_fold(0u8, ok_sum).unwrap() == 3);

    let mut total = 0u8;
    'outer: for x in counter().enumerate() {
        for y in 0..=1u8 {
            if x.0 == 0 { continue 'outer; }
            if x.0 == 4 { break 'outer; }
            if y == 0 { continue; }
            total += x.1;
            break;
        }
    }
    assert!(total == 6);
}

fn built_in_sources() {
    let bytes = [1u8, 2, 3, 4, 5];
    let slice = &bytes[..];
    let mut chunks = slice.chunks(2).map(|chunk| chunk.len());
    assert!(chunks.len() == 3);
    assert!(chunks.next().unwrap() == 2 && chunks.len() == 2);
    assert!(slice.chunks_exact(2).map(|chunk| chunk.len()).len() == 2);
    assert!(slice.windows(2).map(|pair| pair[0]).len() == 4);
    assert!(slice.windows(6).map(|pair| pair[0]).len() == 0);
    let mut exact = slice.chunks_exact(2);
    assert!(exact.len() == 2 && slice.chunks(2).len() == 3 && slice.windows(2).len() == 4);
    let mut sum = 0u8;
    for chunk in &mut exact {
        sum += chunk[0];
        break;
    }
    for chunk in &mut exact {
        sum += chunk[0];
    }
    assert!(sum == 4 && exact.remainder()[0] == 5);
    assert!(slice.chunks(2).rev().next().unwrap()[0] == 5);
    assert!(slice.windows(2).rev().next().unwrap()[0] == 4);
    assert!(slice.split(|byte| *byte == 3).count() == 2);

    let mut bytes = [1u8, 2, 3, 4, 5];
    assert!((&mut bytes[..]).chunks_mut(2).len() == 3);
    assert!(bytes.chunks_exact_mut(2).len() == 2);
    for chunk in bytes.chunks_exact_mut(2) {
        chunk[0] += 10;
    }
    for chunk in (&mut bytes[..]).chunks_mut(2) {
        chunk[0] += 1;
    }
    assert!(bytes[0] == 12 && bytes[2] == 14 && bytes[4] == 6);

    assert!("a,b,".split(',').count() == 3);
    assert!("a\r\nb\n".lines().count() == 2);
    assert!("aé".chars().rev().next().unwrap() == 'é');
    assert!("aé".char_indices().last().unwrap().0 == 1);
    let invalid = &[b'a', 255u8, b'b'][..];
    let mut chunks = 0usize;
    for chunk in invalid.utf8_chunks() {
        assert!(chunk.valid().len() == 1);
        chunks += 1;
    }
    assert!(chunks == 2);
    let seq = core::iter::successors(Some(1u8), |x| if *x < 3 { Some(*x + 1) } else { None });
    assert!(seq.sum::<u8>() == 6);
    let mut links = [1usize, 2usize, 3usize];
    let next = links.as_mut_slice();
    let chain = core::iter::successors(Some(0usize), |i| next.get(*i).copied());
    assert!(chain.clone().sum::<usize>() == 6);
    assert!(chain.count() == 4);
}

struct Byte(u8);

impl Byte {
    fn value(&self) -> u8 { self.0 }
}

enum Entry { Value(u8) }

fn read_byte(value: &u8) -> u8 { *value }

fn retain_byte(value: &u8) -> Option<u8> {
    if *value > 1 { Some(*value) } else { None }
}

fn byte_range(value: &u8) -> core::ops::Range<u8> { 0..*value }

fn repeated_byte(value: &u8) -> [u8; 2] { [*value, *value] }

fn discard_byte(_value: &u8) {}

fn numbered() -> core::iter::Map<core::ops::Range<u8>, fn(u8) -> Byte> {
    let ctor: fn(u8) -> Byte = Byte;
    (1u8..4u8).map(ctor)
}

struct Batch(u8);

impl IntoIterator for Batch {
    type Item = u8;
    type IntoIter = Counter;

    fn into_iter(self) -> Counter { Counter { front: 0, end: self.0 } }
}

struct Keys<'a, T, F> {
    rows: &'a [T],
    key: F,
}

impl<'a, T, K: PartialEq, F: FnMut(&T) -> K> Iterator for Keys<'a, T, F> {
    type Item = K;

    fn next(&mut self) -> Option<K> {
        let (row, rest) = self.rows.split_first()?;
        self.rows = rest;
        Some((self.key)(row))
    }
}

fn keys<'a, T, K: PartialEq, F: FnMut(&T) -> K>(rows: &'a [T], key: F) -> Keys<'a, T, F> {
    Keys { rows, key }
}

fn adapters() {
    let data = [1u8, 2, 3, 2];
    assert!(keys(&data, |&v| v + 1).sum::<u8>() == 12);
    let (at, _) = data.iter().enumerate().skip(1).rfind(|(_, x)| **x == 2).unwrap();
    assert!(at == 3);
    let slices: [&[u8]; 2] = [&[], &data];
    assert!(slices.iter().filter(|part| !part.is_empty()).count() == 1);
    let mut runs = "left*middle*right".rsplit('*');
    assert!(runs.next().unwrap() == "right");
    assert!(runs.rev().next().unwrap() == "left");
    assert!("aλb".split('λ').rev().next().unwrap() == "b");
    let mut rows = Vec::new();
    rows.push((1u8, 2u8));
    rows.push((3u8, 4u8));
    let last: (u8, u8) = rows.into_iter().rev().next().unwrap();
    assert!(last.0 == 3);
    assert!((1u8..4u8).flat_map(|n| Batch(n)).sum::<u8>() == 4);
    let mut iter = numbered();
    assert!(iter.next().unwrap().0 == 1);
    let mut bytes = [1u8, 2, 3];
    for (i, x) in bytes.iter_mut().enumerate().rev() {
        if i == 2 { *x = 4; }
    }
    assert!(bytes.iter().cycle().take(5).copied().sum::<u8>() == 10);
    assert!("ab".chars().cycle().take(3).eq("aba".chars()));
    assert!(core::iter::once(0u8..2u8).cycle().take(2).flat_map(|range| range)
        .eq([0u8, 1, 0, 1].into_iter()));
    assert!((0u8..3u8).cycle().take(4).eq([0u8, 1, 2, 0].into_iter()));
    assert!((0u8..4u8).take(2).cycle().take(5).sum::<u8>() == 2);
    let mut stack = bytes.iter().rev();
    assert!(stack.by_ref().take(2).copied().sum::<u8>() == 6);
    assert!(stack.next() == Some(&1u8));
    assert!(core::iter::repeat(4u8).take(2).sum::<u8>() == 8);
    assert!((1u8..4u8).rev().scan(0u8, |sum, x| {
        *sum += x;
        Some(*sum)
    }).sum::<u8>() == 14);
    assert!(bytes.iter().flat_map(|x| -> Result<u8, u8> {
        if *x == 2 { Err(0) } else { Ok(*x) }
    }).sum::<u8>() == 5);
}

fn callables() {
    let bytes = [1u8, 2, 3];
    assert!(bytes.iter().map(read_byte).sum::<u8>() == 6);
    assert!([Byte(1), Byte(2)].iter().map(Byte::value).sum::<u8>() == 3);
    assert!(bytes.iter().filter_map(retain_byte).sum::<u8>() == 5);
    assert!(bytes.iter().flat_map(retain_byte).sum::<u8>() == 5);
    assert!(bytes.iter().flat_map(byte_range).count() == 6);
    assert!(bytes.iter().flat_map(repeated_byte).sum::<u8>() == 12);
    assert!(bytes.iter().map(discard_byte).count() == 3);

    let val = Some(3u8).map(Byte).unwrap();
    assert!(val.0 == 3);
    assert!(Some(&val).map(Byte::value).unwrap() == 3);
    let result: Result<u8, u8> = Ok(7u8);
    match result.map(Entry::Value).unwrap() {
        Entry::Value(n) => assert!(n == 7),
    }
}

fn split_unquoted(text: &str) -> impl DoubleEndedIterator<Item = &str> {
    let mut quoted = false;
    text.split(move |ch: char| {
        if ch == '"' { quoted = !quoted; }
        ch == '|' && !quoted
    })
}

fn first_n<const N: usize>(text: &[u8]) -> Option<&[u8]> {
    text.get(..N)
}

fn main() {
    let mut pieces = split_unquoted("a|\"b|c\"|d");
    assert!(pieces.next() == Some("a"));
    assert!(pieces.next() == Some("\"b|c\""));
    assert!(pieces.next() == Some("d"));
    assert!(pieces.next().is_none());
    assert!(split_unquoted("a|\"b|c\"").next_back() == Some("\"b|c\""));
    let input = [1u8, 2, 3];
    assert!(input.get(1..).and_then(first_n::<2>).is_some());
    let bytes = [200u8, 50u8, 30u8];
    assert!(bytes.iter().copied().fold(0u8, u8::saturating_add) == 255u8);
    assert!(bytes.iter().map(|x| *x).try_fold(0u8, u8::checked_add).is_none());
    built_in_sources();
    ranges();
    custom();
    terminals();
    callables();
    adapters();
}
