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

fn main() {
    built_in_sources();
    ranges();
    custom();
    terminals();
    callables();
}
