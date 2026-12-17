// Exercise contextual argument types, inferred closure results, pattern
// binding modes, and operations on borrowed values through C99 emission.
use alloc::borrow::Cow;
use core::cmp::Reverse;
use core::ops::{Deref, DerefMut};

fn at<T: Copy>(values: &[T], index: usize, default: T) -> T {
    match values.get(index) {
        Some(value) => *value,
        None => default,
    }
}

fn visit<E>(value: u32, accept: &mut impl FnMut(u32) -> Result<(), E>) -> Result<(), E> {
    accept(value)
}

fn with_value<T>(entry: Option<u32>, f: impl FnOnce(Option<u32>) -> T) -> Result<T, u32> {
    Ok(f(entry))
}

fn result_from_closure(entry: Option<u32>) -> Result<u32, u8> {
    with_value(entry, |entry| {
        let Some(value) = entry else { return Ok(42); };
        if value == 0 {
            return Err(7u8);
        }
        Ok(value)
    }).map_err(|_| 8u8)?
}

enum ReadError { Byte(u8) }
enum LoadError { Read(ReadError), Row(u32) }

impl From<ReadError> for LoadError {
    fn from(error: ReadError) -> Self { LoadError::Read(error) }
}

impl From<u32> for LoadError {
    fn from(row: u32) -> Self { LoadError::Row(row) }
}

fn load_byte(input: Result<u8, u8>) -> Result<u8, LoadError> {
    let byte = input.map_err(ReadError::Byte)?;
    Ok(byte)
}

fn convert_errors(input: Result<u8, ReadError>, row: Result<u8, u32>) -> Result<u8, LoadError> {
    input.map_err(LoadError::from)?;
    row.map_err(LoadError::from)
}

trait Sample {
    fn sample() -> Self;
}

impl Sample for u16 {
    fn sample() -> Self {
        9
    }
}

fn sample<T: Sample>() -> Result<T, u32> {
    Ok(T::sample())
}

fn sample_or_error<T: Sample>(accept: bool) -> Result<T, u32> {
    let value = match accept {
        true => sample(),
        false => Err(7u32),
    }?;
    Ok(value)
}

struct CallbackArg<T: Sample = u16> {
    value: T,
}

struct Callback(fn(&mut CallbackArg));

fn replace_sample<T: Sample>(arg: &mut CallbackArg<T>) {
    arg.value = T::sample();
}

fn choose_callback<T: Sample>(enable: bool) -> Option<fn(&mut CallbackArg<T>)> {
    let chosen = match enable {
        true => replace_sample,
        false => return None,
    };
    Some(chosen)
}

fn call_chosen() -> u16 {
    let callback = choose_callback(true).map(Callback).unwrap();
    let mut arg = CallbackArg { value: 0u16 };
    (callback.0)(&mut arg);
    arg.value
}

fn run_picker(pick: fn(u32) -> Option<u32>, value: u32) -> Option<u32> {
    pick(value)
}

fn captureless_picker() {
    let pick = |value: u32| match value {
        0 => None,
        _ => Some(value),
    };
    assert!(run_picker(pick, 7) == Some(7));
    assert!(pick(8) == Some(8));
    assert!(run_picker(pick, 0).is_none());
    assert!(run_picker(|value| Some(value + 1), 9) == Some(10));
}

fn is_min_normal_f64(value: f64) -> bool {
    value == 2.2250738585072014e-308
}

fn is_min_normal_f32(value: f32) -> bool {
    value == 1.17549435e-38
}

fn single(values: &[u32]) -> Option<(u32, u32)> {
    match values {
        &[value] => Some((0, value)),
        _ => None,
    }
}

fn first(parent: Option<u32>, count: u32) -> Option<u32> {
    match parent {
        Some(value) if value < count => Some(value),
        Some(_) => None,
        None => (count != 0).then_some(0),
    }
}

fn first_false(values: &[bool]) -> Option<usize> {
    values.iter().position(|value| !value)
}

fn complement(value: &u128) -> u128 {
    !value
}

fn cow_len(text: Cow<'_, str>) -> usize {
    let slice = &*text;
    slice.len()
}

fn increment_vec() -> u32 {
    let mut items = Vec::new();
    items.push(1u32);
    for value in &mut *items {
        *value += 1;
    }
    items[0]
}

fn match_before_assignment(value: &mut u8) {
    match true {
        true => (),
        false => (),
    }
    *value = 2;
}

fn matching_values(value: u8) -> usize {
    matches!(value, 2) as usize + matches!(value, 3) as usize
}

struct Flags(u8);

impl core::ops::BitOr for Flags {
    type Output = Flags;

    fn bitor(self, other: Flags) -> Flags {
        Flags(self.0 | other.0)
    }
}

impl core::ops::BitOrAssign for Flags {
    fn bitor_assign(&mut self, other: Flags) {
        self.0 |= other.0;
    }
}

fn local_number(value: u32) -> u32 {
    enum Local { Value(u32) }
    match Local::Value(value) {
        Local::Value(number) => number + 1,
    }
}

fn local_text(value: &str) -> usize {
    enum Local<'a> { Value(&'a str) }
    match Local::Value(value) {
        Local::Value(text) => text.len(),
    }
}

fn delimiter_end(text: &str, search: bool) -> Option<usize> {
    match search {
        true => text.find(':').map(|end| end + 1),
        false => None,
    }
}

struct Word<'a>(&'a str);

impl<'a> PartialEq<&str> for Word<'a> {
    fn eq(&self, rhs: &&str) -> bool {
        self.0 == *rhs
    }
}

fn sum_offsets() -> usize {
    let mut sum = 0usize;
    for k in 0..6 {
        sum = sum + k * 8;
    }
    let width = match true {
        true => 2,
        false => 4,
    };
    for k in 1..width {
        sum = sum + k;
    }
    sum
}

struct Buffer {
    data: [u32; 2],
}

impl Deref for Buffer {
    type Target = [u32];

    fn deref(&self) -> &[u32] {
        &self.data
    }
}

impl DerefMut for Buffer {
    fn deref_mut(&mut self) -> &mut [u32] {
        &mut self.data
    }
}

enum Borrowed<'a> {
    Items(&'a [u32]),
    Text(&'a str),
    Value(&'a u32),
}

enum Field {
    Number { value: u32 },
}

enum Record<'a> {
    Named { field: Field, text: &'a str },
    Tuple(&'a str),
}

fn borrowed_record(record: &Record<'_>) -> u32 {
    match record {
        Record::Named { field: Field::Number { value }, text } => {
            assert!(*text == "named");
            *value
        }
        Record::Tuple(text) => {
            assert!(*text == "tuple");
            0
        }
    }
}

impl Buffer {
    fn contains_first(&self, values: &[u32]) -> bool {
        self.data[0] == values[0]
    }
}

fn text_len(text: &str) -> usize {
    text.len()
}

fn read_value(value: &u32) -> u32 {
    *value
}

fn count_fallback(calls: &mut u32) -> u32 {
    *calls += 1;
    99
}

fn inserted_values(value: u32) -> u32 {
    let mut calls = 0u32;
    let mut first = None;
    *first.get_or_insert(value) += 1;
    first.get_or_insert(count_fallback(&mut calls));

    let mut slots = [None; 2];
    let slot = 1usize;
    *slots[slot].get_or_insert(value) += 2;
    slots[slot].get_or_insert(count_fallback(&mut calls));
    assert!(calls == 2);
    first.unwrap() + slots[slot].unwrap()
}

fn do_once(mut action: impl FnMut()) {
    action();
}

fn inferred_options(value: u32) -> u32 {
    let mut previous = None;
    do_once(|| {
        if previous.is_none() {
            previous = Some(value);
        }
    });
    let mut first = None;
    for next in value..value + 1 {
        first = first.or(Some(next));
    }
    previous.unwrap() + first.unwrap()
}

fn option_match(omit: bool, candidate: Option<u32>) -> u32 {
    let selected = match omit {
        true => None,
        false => candidate,
    };
    selected.unwrap_or(0)
}

fn first_offset(items: &[(u32, u8)]) -> u32 {
    items[0].0
}

fn inferred_offsets() -> u32 {
    let items = [(24, 8u8)];
    first_offset(&items)
}

fn increment(target: &mut u32) {
    *target += 1;
}

mod unqualified {
    pub fn own_text() -> bool {
        let text = String::from("blaze");
        text.as_str() == "blaze"
    }
}

mod shadowed {
    struct Owned(u8);

    impl Owned {
        fn from(number: u8) -> Self {
            Self(number)
        }
    }

    type String = Owned;

    pub fn own_number() -> u8 {
        String::from(7).0
    }
}

fn borrowed_values() {
    let mut value = 8u32;
    let reference = &mut value;
    assert!(read_value(reference) == 8);
    {
        let mut reference = &mut value;
        increment(&mut reference);
        increment(&mut reference);
    }
    assert!(read_value(&value) == 10);
    value = 8;
    let reference = &mut value;
    let array = [8u32, 13];
    let buffer = Buffer { data: array };
    assert!(buffer.contains_first(&array));
    assert!(buffer.contains_first(&buffer));

    let mut vector = Vec::new();
    vector.push(8u32);
    assert!(at(&vector, 0, 0) == 8);
    assert!(buffer.contains_first(&vector));

    let string = String::from("blaze");
    let cow: Cow<'_, str> = Cow::Borrowed("rust");
    let owned: Cow<'_, str> = Cow::Owned(String::from("owned"));
    let view = &owned;
    assert!(cow.as_ref() == "rust");
    assert!(view.as_ref() == "owned");
    assert!(text_len(&string) == 5);
    assert!(text_len(&cow) == 4);

    let items = Borrowed::Items(&array);
    let text = Borrowed::Text(&string);
    let number = Borrowed::Value(reference);
    match (items, text, number) {
        (Borrowed::Items(items), Borrowed::Text(text), Borrowed::Value(number)) => {
            assert!(items[1] == 13 && text.len() == 5 && *number == 8);
        }
        _ => assert!(false),
    }
}

// blaze-roots/src/roots.rs: infer output through a nested match and assignment.
enum RootKind {
    Tree,
    Output,
}

struct Root {
    kind: RootKind,
}

#[derive(Copy, Clone)]
struct RootId(usize);

enum RootsError {
    TwoOutputs { first: RootId, second: RootId },
}

fn root_output(roots: &[Root]) -> Result<Option<RootId>, RootsError> {
    let mut output = None;
    for (at, root) in roots.iter().enumerate() {
        let id = RootId(at);
        match root.kind {
            RootKind::Output => match output {
                Some(first) => return Err(RootsError::TwoOutputs { first, second: id }),
                None => output = Some(id),
            },
            RootKind::Tree => {}
        }
    }
    Ok(output)
}

// blaze-meter/src/print.rs: find borrows an already borrowed Copy enum.
#[derive(Copy, Clone)]
enum Call {
    Open,
    Stat,
}

impl Call {
    const ALL: [Call; 2] = [Call::Open, Call::Stat];
}

fn find_call(index: usize) -> Option<&'static Call> {
    Call::ALL.iter().find(|call| **call as usize == index)
}

// blaze-export/src/linker_diff.rs: infer the mapped string and find's borrow.
struct Symbol {
    name: String,
}

fn find_symbol_containing<'a>(symbols: &'a [Symbol], needle: &str) -> Option<&'a str> {
    symbols.iter().map(|symbol| symbol.name.as_str()).find(|name| name.contains(needle))
}

fn valid_arity(tag: u8, arity: usize) -> bool {
    let (fixed_arity, size) = match tag {
        0 => (None, 4),
        _ => (Some(2), 3),
    };
    fixed_arity.is_some_and(|required| arity == required) && size != 0
}

fn increasing_tokens(tokens: &[u32]) -> bool {
    let mut previous = None;
    for &token in tokens {
        if previous.is_some_and(|at| token <= at) {
            return false;
        }
        previous = Some(token);
    }
    true
}

fn init_root_slot(index: usize) -> Option<usize> {
    let mut entries = [None; 2];
    *entries.get_mut(index)? = Some(RootId(4));
    let entry = entries[index]?;
    Some(entry.0)
}

fn forward_char(value: Result<char, u8>) -> Result<char, u8> {
    value
}

fn checked_char(value: u32) -> Result<char, u8> {
    let result = if value > 0x10FFFF {
        Err(7u8)
    } else {
        char::from_u32(value).ok_or(9u8)
    };
    forward_char(result)
}

fn produce_error<T: Copy>() -> Result<T, u8> {
    Err(7u8)
}

fn visit_result<T: Copy>(fail: bool, value: T, mut accept: impl FnMut(Result<T, u8>)) {
    let selected = match fail {
        true => produce_error(),
        false => Ok(value),
    };
    accept(selected);
}

trait KeyHash<K> {
    fn hash(&self, key: &K) -> u64;
}

struct Hasher;

impl KeyHash<u32> for Hasher {
    fn hash(&self, key: &u32) -> u64 {
        *key as u64
    }
}

fn by_key<K, V, H: KeyHash<K>>(hasher: &H) -> impl Fn(&(K, V)) -> u64 + '_ {
    move |pair| hasher.hash(&pair.0)
}

struct Table<T> {
    entry: T,
}

impl<T> Table<T> {
    fn insert(&mut self, value: T, hash: impl Fn(&T) -> u64) -> u64 {
        self.entry = value;
        hash(&self.entry)
    }
}

fn assert_literal(args: core::fmt::Arguments<'_>) {
    assert!(args.as_str() == Some("literal"));
}

fn append_arguments(out: &mut String, args: core::fmt::Arguments<'_>) {
    assert!(out.write_fmt(args).is_ok());
}

fn format_arguments() {
    assert_literal(format_args!("literal"));
    let n = 7i32;
    let owned = if n == 0 { String::new() } else { format!("{n}/{}", "path") };
    assert!(owned.as_str() == "7/path");
    let mut out = String::new();
    append_arguments(&mut out, format_args!("{n}: {} {named} {{}} {0} {}", "hello", true, named = 'q'));
    assert!(out.as_str() == "7: hello q {} hello true");
}

fn write_string(out: &mut impl core::fmt::Write) -> core::fmt::Result {
    out.write_str("x")?;
    out.write_char('é')
}

struct NumberReader;

impl NumberReader {
    fn number<T: core::str::FromStr>(&mut self, word: &str) -> Result<T, ()> {
        word.parse().map_err(|_| ())
    }
}

struct ParsedNumber {
    value: u128,
}

fn parse_number(reader: &mut NumberReader) -> Result<ParsedNumber, ()> {
    let value = reader.number("18446744073709551616")?;
    Ok(ParsedNumber { value })
}

fn parse_into_vec(reader: &mut NumberReader, output: &mut alloc::vec::Vec<u32>) -> Result<(), ()> {
    let value = reader.number("42")?;
    output.push(value);
    Ok(())
}

struct MaybeByte(Option<u8>);

impl MaybeByte {
    fn read(&self) -> Result<Option<u8>, bool> {
        Ok(self.0)
    }

    fn widened(&self) -> Option<u32> {
        match self.read() {
            Err(_) => None,
            Ok(None) => None,
            Ok(Some(n)) => Some(n as u32),
        }
    }
}

struct Dispatch;

struct Keys<T, A> { last: Option<T>, arena: A }
type Entries<T> = Keys<T, u32>;

impl<T, A> Keys<T, A> {
    fn new_in(arena: A) -> Keys<T, A> { Keys { last: None, arena } }
    fn insert(&mut self, value: T) { self.last = Some(value); }
}

struct Rows<T>([T; 1]);

impl<T> Deref for Rows<T> {
    type Target = [T];
    fn deref(&self) -> &[T] { &self.0 }
}

fn last_key(lines: Option<Rows<(u16, bool)>>) -> bool {
    let lines = lines.as_ref();
    lines.filter(|lines| {
        let mut known = Entries::new_in(3u32);
        for line in lines.iter() { known.insert(line.0); }
        known.last == Some(7u16)
    }).is_some()
}

impl Dispatch {
    fn run<T>(f: impl FnOnce(u32) -> T) -> T { f(42) }
}

fn main() {
    assert!(last_key(Some(Rows([(7u16, false)]))));
    // The early Err supplies only E. The callback supplies T in Result<T, E>.
    let validate = |valid: bool| {
        if !valid { return Err(7u8); }
        Dispatch::run(|n| Ok(n))
    };
    assert!(validate(true) == Ok(42u32));
    assert!(validate(false) == Err(7u8));
    format_arguments();
    let mut formatted = String::new();
    write_string(&mut formatted).unwrap();
    assert!(formatted.as_str() == "xé");
    assert!(formatted.len() == 3 && formatted.as_bytes()[0] == b'x');
    let mut reader = NumberReader;
    assert!(parse_number(&mut reader).unwrap().value == (1u128 << 64));
    let mut numbers = alloc::vec::Vec::<u32>::new();
    parse_into_vec(&mut reader, &mut numbers).unwrap();
    assert!(numbers[0] == 42);
    assert!(MaybeByte(Some(3u8)).widened() == Some(3u32));
    assert!(MaybeByte(None).widened().is_none());
    assert!(matches!(checked_char(65), Ok('A')));
    assert!(matches!(checked_char(0xD800), Err(9)));
    assert!(matches!(checked_char(0x110000), Err(7)));
    visit_result(true, 3u32, |result| assert!(matches!(result, Err(7))));
    visit_result(false, 3u32, |result| assert!(matches!(result, Ok(3))));
    let mut table = Table { entry: (0u32, false) };
    assert!(table.insert((6u32, true), by_key(&Hasher)) == 6u64);
    assert!(valid_arity(1, 2));
    assert!(!valid_arity(1, 3));
    assert!(!valid_arity(0, 3));
    assert!(increasing_tokens(&[1, 2]));
    assert!(!increasing_tokens(&[1, 1]));
    assert!(init_root_slot(0) == Some(4));
    assert!(init_root_slot(3).is_none());
    let roots = [
        Root { kind: RootKind::Tree },
        Root { kind: RootKind::Output },
        Root { kind: RootKind::Tree },
        Root { kind: RootKind::Output },
    ];
    assert!(matches!(root_output(&[]), Ok(None)));
    assert!(matches!(root_output(&roots[..1]), Ok(None)));
    assert!(matches!(root_output(&roots[..3]), Ok(Some(RootId(1)))));
    assert!(matches!(root_output(&roots),
        Err(RootsError::TwoOutputs { first: RootId(1), second: RootId(3) })));
    assert!(matches!(find_call(0), Some(Call::Open)));
    assert!(matches!(find_call(1), Some(Call::Stat)));
    assert!(find_call(2).is_none());
    let symbols = [
        Symbol { name: String::from("_start") },
        Symbol { name: String::from("blaze_entry") },
        Symbol { name: String::from("blaze_exit") },
    ];
    assert!(find_symbol_containing(&symbols, "blaze") == Some("blaze_entry"));
    assert!(find_symbol_containing(&symbols, "exit") == Some("blaze_exit"));
    assert!(find_symbol_containing(&symbols, "missing").is_none());
    assert!(find_symbol_containing(&[], "blaze").is_none());
    assert!(inserted_values(10) == 23);
    assert!(inferred_options(17) == 34);
    assert!(option_match(false, Some(12)) == 12);
    assert!(option_match(true, Some(12)) == 0);
    assert!(inferred_offsets() == 24);
    assert!(unqualified::own_text());
    assert!(shadowed::own_number() == 7);
    assert!(borrowed_record(&Record::Named { field: Field::Number { value: 4 }, text: "named" }) == 4);
    assert!(borrowed_record(&Record::Tuple("tuple")) == 0);
    borrowed_values();
    let values = [10u8, 20, 30];
    assert!(at(&values, 1, 0) == 20);
    assert!(at(&values, 9, 0) == 0);
    assert!(single(&[21]) == Some((0, 21)));
    assert!(single(&[21, 22]).is_none());
    assert!(first(None, 1) == Some(0));
    assert!(first(Some(9), 1).is_none());
    assert!(first_false(&[true, false]) == Some(1));
    assert!(complement(&0u128) == u128::MAX);
    assert!(cow_len(Cow::Borrowed("four")) == 4);
    assert!(cow_len(Cow::Owned(String::from("six"))) == 3);
    assert!(increment_vec() == 2);
    let mut buffer = Buffer { data: [10, 20] };
    for value in &mut *buffer {
        *value += 1;
    }
    let slice = &*buffer;
    assert!(slice[0] == 11 && slice[1] == 21);
    let mut value = 0u8;
    match_before_assignment(&mut value);
    assert!(value == 2);
    assert!(matching_values(2) == 1 && matching_values(4) == 0);
    let twice = match true {
        true => (2u8,),
        false => (3u8,),
    }.0 * 2;
    assert!(twice == 4);
    assert!(result_from_closure(None).unwrap() == 42);
    assert!(result_from_closure(Some(0)) == Err(7));
    assert!(matches!(load_byte(Err(3)), Err(LoadError::Read(ReadError::Byte(3)))));
    assert!(matches!(convert_errors(Err(ReadError::Byte(4)), Ok(1)), Err(LoadError::Read(ReadError::Byte(4)))));
    assert!(matches!(convert_errors(Ok(1), Err(5)), Err(LoadError::Row(5))));
    assert!(sample_or_error::<u16>(true) == Ok(9u16));
    assert!(sample_or_error::<u16>(false) == Err(7));
    assert!(call_chosen() == 9);
    captureless_picker();
    assert!(is_min_normal_f64(f64::MIN_POSITIVE));
    assert!(is_min_normal_f32(f32::MIN_POSITIVE));
    assert!((Flags(1) | Flags(4)).0 == 5);
    let mut flags = Flags(1);
    flags |= Flags(4);
    flags |= Flags(1);
    assert!(flags.0 == 5);
    assert!(local_number(7) == 8);
    assert!(local_text("é") == 2);
    assert!(delimiter_end("é:tail", true) == Some(3));
    assert!(delimiter_end(":", true) == Some(1));
    assert!(delimiter_end("missing", true).is_none());
    assert!(delimiter_end(":", false).is_none());
    assert!(sum_offsets() == 121);
    let higher = (2u64, Reverse(0usize));
    let lower = (0, Reverse(0usize));
    assert!(higher > lower);
    assert!(Word("blaze") == "blaze");
    assert!(Word("blaze") != "rust");
    let mut total = 0u32;
    assert!(visit(42, &mut |value| -> Result<(), u8> {
        total += value;
        Ok(())
    }).is_ok());
    assert!(total == 42);
    let mut reject = |value: u32| -> Result<(), u8> { Err(value as u8) };
    assert!(visit(7, &mut reject) == Err(7));
}
