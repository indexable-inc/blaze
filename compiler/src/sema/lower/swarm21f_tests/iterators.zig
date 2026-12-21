const run = @import("mod.zig").run;

test "swarm21f exact chunk count" {
    try run(
        \\#[test] fn check() {
        \\    let data = [1u8, 2, 3, 4, 5];
        \\    assert_eq!(data.chunks_exact(2).len(), 2);
        \\}
    );
}

test "swarm21f chained inclusive ranges" {
    try run(
        \\#[test] fn check() {
        \\    let mut digits = 0u32;
        \\    for id in (1u32..=4).chain(6..=8) { digits = digits * 10 + id; }
        \\    assert_eq!(digits, 1234678);
        \\}
    );
}

test "swarm21f position of missing option" {
    try run(
        \\#[test] fn check() {
        \\    let slots = [Some(4u32), None, Some(7)];
        \\    assert_eq!(slots.iter().position(Option::is_none).unwrap(), 1);
        \\}
    );
}

test "swarm21f flat map little endian bytes" {
    try run(
        \\#[test] fn check() {
        \\    let bytes: Vec<u8> = (0..3i16).flat_map(i16::to_le_bytes).collect();
        \\    assert_eq!(bytes.len(), 6);
        \\    assert_eq!(bytes[2], 1);
        \\    assert_eq!(bytes[4], 2);
        \\    assert_eq!(bytes[5], 0);
        \\}
    );
}

test "swarm21f mutable map values" {
    try run(
        \\use std::collections::BTreeMap;
        \\#[test] fn check() {
        \\    let mut map = BTreeMap::new();
        \\    map.insert(1u32, 8u32);
        \\    map.insert(2u32, 9u32);
        \\    for value in map.values_mut() { *value += 3; }
        \\    assert_eq!(*map.get(&1u32).unwrap(), 11);
        \\    assert_eq!(*map.get(&2u32).unwrap(), 12);
        \\}
    );
}

test "swarm21f returned exact size iterator" {
    try run(
        \\struct Numbers { xs: [u32; 3] }
        \\impl Numbers {
        \\    fn items(&self) -> impl ExactSizeIterator<Item = &u32> {
        \\        self.xs.iter()
        \\    }
        \\}
        \\#[test] fn check() {
        \\    let numbers = Numbers { xs: [5u32, 6, 7] };
        \\    let it = numbers.items();
        \\    let copy: Vec<u32> = it.cloned().collect();
        \\    assert_eq!(copy.len(), 3);
        \\    assert_eq!(copy[1], 6);
        \\}
    );
}

test "swarm21f mapped string slices" {
    try run(
        \\#[test] fn check() {
        \\    let names = [String::from("first"), String::from("last")];
        \\    assert_eq!(names.iter().map(String::as_str).next().unwrap(), "first");
        \\}
    );
}

test "swarm21f slice chunks, repetition and array references" {
    try run(
        \\#[test] fn check() {
        \\    let bytes: &[u8] = b"abcde";
        \\    let copies = bytes.repeat(2);
        \\    assert_eq!(copies.len(), 10);
        \\    assert_eq!(copies[5], b'a');
        \\    let (first, tail) = bytes.split_first_chunk::<4>().unwrap();
        \\    assert_eq!(first[3], b'd');
        \\    assert_eq!(tail[0], b'e');
        \\    let (pairs, rest) = bytes.as_chunks::<2>();
        \\    assert_eq!(pairs.len(), 2);
        \\    assert_eq!(pairs[1][0], b'c');
        \\    assert_eq!(rest[0], b'e');
        \\    let nums = [3u32, 5, 7];
        \\    let refs = nums.each_ref();
        \\    assert_eq!(*refs[1], 5);
        \\}
    );
}

test "swarm21f vector conversion infers width from the consumer" {
    try run(
        \\fn second(pair: [&str; 2]) -> Result<usize, u8> { Ok(pair[1].len()) }
        \\fn decode(line: &str) -> Result<usize, u8> {
        \\    let fields = line.split('\t').collect::<Vec<_>>().try_into().map_err(|_| 7u8)?;
        \\    second(fields)
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(decode("a\txyz").unwrap(), 3usize);
        \\    assert!(decode("a").is_err());
        \\    assert!(decode("a\tb\tc").is_err());
        \\}
    );
}

test "swarm21f mapped optional array supports iteration" {
    try run(
        \\#[test] fn check() {
        \\    let a = 1u64;
        \\    let b = 2u64;
        \\    let items = [&a, &b].map(|x| Some(*x));
        \\    assert!(items.iter().all(|item| item.unwrap_or(0) > 0));
        \\    assert!(!items.iter().all(|item| item.unwrap_or(0) == 1));
        \\}
    );
}

test "swarm21f array conversion follows a destructured closure parameter" {
    try run(
        \\fn parse(line: &str, consume: impl Fn([&str; 2]) -> Result<usize, u8>) -> Result<usize, u8> {
        \\    let fields = line.split('\t').collect::<Vec<_>>().try_into().map_err(|_| 1u8)?;
        \\    consume(fields)
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(parse("x\tyz", |[a, b]| Ok(a.len() + b.len())).unwrap(), 3usize);
        \\    let short: Result<[u8; 2], Vec<u8>> = vec![9u8].try_into();
        \\    let original = short.unwrap_err();
        \\    assert_eq!(original.len(), 1usize);
        \\    assert_eq!(original[0], 9u8);
        \\}
    );
}

test "swarm21f hex pairs collect and convert" {
    try run(
        \\fn decode(s: &str) -> Result<Vec<u8>, u8> {
        \\    let digit = |b: u8| -> Result<u32, u8> { (b as char).to_digit(16).ok_or(1u8) };
        \\    s.as_bytes().chunks_exact(2).map(|p| Ok((digit(p[0])? * 16 + digit(p[1])?) as u8)).collect()
        \\}
        \\fn bytes<const N: usize>(s: &str) -> [u8; N] {
        \\    std::convert::TryInto::try_into(decode(s).unwrap()).unwrap()
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(bytes::<3>("aF1300"), [175u8, 19, 0]);
        \\    assert!(decode("0g").is_err());
        \\}
    );
}

test "swarm21f overlapping and partial slices" {
    try run(
        \\#[test] fn check() {
        \\    let v = vec![1u8, 2, 3];
        \\    assert!(v.windows(2).any(|w| w == [2u8, 3]));
        \\    assert_eq!((&v).windows(4).len(), 0usize);
        \\    let a = [1u8, 2, 3];
        \\    assert_eq!(a.windows(2).rev().next().unwrap()[0], 2u8);
        \\    assert_eq!((&a).chunks(2).count(), 2usize);
        \\    let s: &[u8] = &a;
        \\    assert_eq!(s.chunks_exact(2).count(), 1usize);
        \\}
    );
}

test "swarm21f local closure infers mapped array elements for iteration" {
    try run(
        \\#[test] fn check() {
        \\    let sizes = || [1u32, 2u32].map(|x| Some(x * 10));
        \\    let values = sizes();
        \\    let mut it = values.iter();
        \\    assert_eq!(*it.next().unwrap(), Some(10u32));
        \\    assert_eq!(*it.next().unwrap(), Some(20u32));
        \\}
    );
}

test "swarm21f Reverse sorts descending and destructures by value and mutable reference" {
    try run(
        \\use std::cmp::Reverse;
        \\#[test] fn check() {
        \\    let mut items = Vec::new();
        \\    items.push((Reverse(3u128), 1u8));
        \\    items.push((Reverse(9u128), 2u8));
        \\    items.sort();
        \\    let mut order = 0u8;
        \\    for (Reverse(mut v), id) in items {
        \\        assert_eq!(v, if id == 2 { 9u128 } else { 3u128 });
        \\        v += 1;
        \\        assert!(v == 10 || v == 4);
        \\        order = order * 10 + id;
        \\    }
        \\    assert_eq!(order, 21);
        \\    let mut key = Reverse(7u128);
        \\    let Reverse(r) = &mut key;
        \\    *r += 2;
        \\    assert_eq!(key.0, 9);
        \\}
    );
}

test "swarm21f producer determines mutable closure argument and iteration type" {
    try run(
        \\fn apply<T>(mut make: impl FnMut() -> T, mut visit: impl FnMut(&mut T)) {
        \\    let mut data = make();
        \\    visit(&mut data);
        \\}
        \\fn each<T>(make: impl FnMut() -> Vec<T>, mut visit: impl FnMut(&mut T)) {
        \\    apply(make, |values| {
        \\        assert_eq!(values.len(), 2);
        \\        for value in values { visit(value); }
        \\    });
        \\}
        \\fn check_value(value: &mut u32) { assert_eq!(*value, 7); }
        \\#[test] fn check() {
        \\    each(|| vec![7u32, 7], &check_value);
        \\}
    );
}

test "swarm21f keyed extrema keep first minimum and last maximum" {
    try run(
        \\#[test] fn check() {
        \\    let values = [(3u8,1u8), (3u8,2u8)];
        \\    assert_eq!(values.iter().min_by_key(|row| row.0).unwrap().1, 1);
        \\    assert_eq!(values.iter().max_by_key(|row| row.0).unwrap().1, 2);
        \\}
    );
}

test "swarm21f slice extension constrains later unsuffixed pushes" {
    try run(
        \\fn encode(input: &[u8]) -> Vec<u8> {
        \\    let mut data = Vec::new();
        \\    data.extend_from_slice(input);
        \\    data.push(0);
        \\    data
        \\}
        \\#[test] fn check() { assert_eq!(encode(b"abc"), b"abc\0"); }
    );
}

test "nested flatten and integer distances" {
    try run(
        \\#[test] fn check() {
        \\    let mut parts: Vec<Option<Vec<u8>>> = vec![Some(vec![3u8]), None, Some(vec![4u8, 5u8])];
        \\    let bytes: Vec<u8> = parts.drain(..).flatten().flatten().collect();
        \\    assert_eq!(bytes, vec![3u8, 4u8, 5u8]);
        \\    assert_eq!(3u8.wrapping_neg(), 253u8);
        \\    assert_eq!((-128i8).abs_diff(127i8), 255u8);
        \\    assert_eq!(3u128.abs_diff(8u128), 5u128);
        \\}
    );
}

test "swarm21f array loop preserves record stride when a closure shadows a function" {
    try run(
        \\struct Record { first: u64, last: u64 }
        \\fn accept(x: u8) -> bool { x == 1 }
        \\#[test] fn check() {
        \\    let a = Record { first: 1, last: 2 };
        \\    let b = Record { first: 3, last: 4 };
        \\    let accept = |r: Record| r.last == r.first + 1;
        \\    for record in [a, b] { assert!(accept(record)); }
        \\}
    );
}

test "swarm21f iterator predicates infer a closure boolean result" {
    try run(
        \\#[test] fn check() {
        \\    let items = [2u8, 4];
        \\    let contains = |id| items.iter().any(|x| *x == id);
        \\    assert!(contains(4u8));
        \\    assert!(!contains(3u8));
        \\}
    );
}

test "swarm21f window predicate constrains unsuffixed array literals" {
    try run(
        \\#[test] fn check() {
        \\    let bytes = vec![0u8, 7, 9, 11];
        \\    let needle = [7, 9];
        \\    assert!(bytes.windows(needle.len()).any(|part| part == needle));
        \\}
    );
}

test "swarm21f wide range iterator carries through the low word" {
    try run(
        \\#[test] fn check() {
        \\    let start = 18446744073709551615u128;
        \\    let ids = (start..=start + 2).map(|id| id).collect::<Vec<_>>();
        \\    assert_eq!(ids.len(), 3);
        \\    assert_eq!(ids[1], 18446744073709551616u128);
        \\}
    );
}

test "swarm21f local closures preserve annotated and chained return types" {
    try run(
        \\#[test] fn check() {
        \\    let parse_opt = |b: u8| -> Option<u8> { if b == 0 { None } else { Some(b) } };
        \\    assert_eq!(parse_opt(7).unwrap(), 7);
        \\    assert!(parse_opt(0).is_none());
        \\    let digit = |b: u8| (b as char).to_digit(16).ok_or(1u8);
        \\    assert_eq!(digit(b'f').unwrap(), 15u32);
        \\    assert_eq!(digit(b'g'), Err(1u8));
        \\}
    );
}

test "swarm21f local closure infers struct variant and coerces borrowed fields in a tuple" {
    try run(
        \\enum Addr { V4 { ip: [u8; 4], port: u16 } }
        \\#[test] fn check() {
        \\    let mk = |p: u16| Addr::V4 { ip: [127, 0, 0, 1], port: p };
        \\    let addr = mk(8080);
        \\    let Addr::V4 { ip, port } = &addr;
        \\    let parts: (u8, &[u8], u16) = (4, ip, *port);
        \\    assert_eq!(parts.0, 4);
        \\    assert_eq!(parts.1.len(), 4);
        \\    assert_eq!(parts.1[0], 127);
        \\    assert_eq!(parts.2, 8080);
        \\}
    );
}

test "array trait methods bind receiver width" {
    try run(
        \\trait Width { fn width(&self) -> usize; fn zeros() -> Self; }
        \\impl<const N: usize> Width for [u8; N] {
        \\    fn width(&self) -> usize { N }
        \\    fn zeros() -> Self { [0u8; N] }
        \\}
        \\#[test] fn check() {
        \\    let x: [u8; 3] = Width::zeros();
        \\    let y: [u8; 5] = Width::zeros();
        \\    assert_eq!(x.width(), 3);
        \\    assert_eq!(y.width(), 5);
        \\}
    );
}

test "array pattern and returned fields constrain sequential generic reads" {
    try run(
        \\struct Packet { left: Option<[u8; 2]>, right: Option<[u8; 3]> }
        \\fn read<const N: usize>(s: &mut &[u8]) -> Result<[u8; N], u8> {
        \\    let mut bytes = [0u8; N];
        \\    std::io::Read::read_exact(s, &mut bytes).map_err(|_| 1u8)?;
        \\    Ok(bytes)
        \\}
        \\fn parse(mut s: &[u8]) -> Result<Packet, u8> {
        \\    let present = match read(&mut s)? { [1] => true, [0] => false, _ => return Err(2) };
        \\    let (left, right) = if present {
        \\        (Some(read(&mut s)?), Some(read(&mut s)?))
        \\    } else { (None, None) };
        \\    if !s.is_empty() { return Err(3); }
        \\    Ok(Packet { left, right })
        \\}
        \\#[test] fn check() {
        \\    let p = parse(&[1u8, 2, 3, 4, 5, 6]).unwrap();
        \\    assert_eq!(p.left.unwrap(), [2u8, 3]);
        \\    assert_eq!(p.right.unwrap(), [4u8, 5, 6]);
        \\}
    );
}

test "projected array arguments constrain captured tuple layout" {
    try run(
        \\fn check_parts(a: &[u8; 3], b: &[u8; 2]) {
        \\    assert_eq!(a[2], 3);
        \\    assert_eq!(b[0], 4);
        \\}
        \\#[test] fn check() {
        \\    let mut pair = ([0; 3], [0; 2]);
        \\    let mut update = || { pair = ([1u8, 2, 3], [4u8, 5]); };
        \\    update();
        \\    check_parts(&pair.0, &pair.1);
        \\}
    );
}
