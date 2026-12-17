//! `value!` in the forms today's `json!` call sites use, typed reading's paths, and the map
//! against a model with its planted-bug control.

use core::fmt;

use blaze_own::{Alloc, String, Vec, planted::Planted, text::format};
use blaze_sim::{Broken, Config, Expect, NoPlant, Plant, Tape, controls};

use crate::{Cursor, DataPlant, FromValue, Int, Kind, Map, Shape, ShapeError, ToValue, Value};

/// The tests' allocator: blaze-own's test heap.
pub(crate) type Heap = Alloc<'static>;

pub(crate) fn shown(value: impl fmt::Display) -> String<Heap> {
    format(heap(), format_args!("{value}"))
}

pub(crate) fn heap() -> Heap {
    blaze_own::testing::heap().alloc()
}

#[test]
fn extracting_list_and_bytes_transfers_the_original_buffers() {
    let bytes = Vec::from_slice_in(b"hi", heap());
    let data = bytes.as_ptr();
    let list = Vec::from_array_in([Value::Null, Value::Bytes(bytes)], heap());
    let items = list.as_ptr();
    let mut children = Value::List(list).into_list().unwrap();
    assert_eq!(children.as_ptr(), items);
    let bytes = children.pop().unwrap().into_bytes().unwrap();
    assert_eq!(bytes.as_ptr(), data);
    assert_eq!(bytes.as_slice(), b"hi");
    assert!(children.pop().unwrap().into_bytes().is_none());
    assert!(Value::<Heap>::Null.into_list().is_none());
}

#[test]
fn invalid_names_the_type_and_the_reason() {
    let value = value!(in heap(); {"v": "x"});
    let root = Cursor::root(&value, heap());
    let error = root.field("v").unwrap().invalid("version", &"no digits at byte 0");
    assert_eq!(error.shape, Shape::Invalid { ty: "version" });
    assert_eq!(shown(error), "v: not a version: no digits at byte 0");
}

pub(crate) fn text(s: &str) -> String<Heap> {
    String::from_str_in(s, heap())
}

#[test]
fn the_macro_takes_the_forms_the_tree_uses() {
    let pid = 7u32;
    let name = text("link");
    let none: Option<u64> = None;
    let key = "dynamic";
    let on = true;
    let v = value!(in heap(); {
        "ph": "X",
        "pid": pid,
        "name": name,
        "args": [1, 2.5, null, true, "x", -3, [], {}],
        "none": none,
        (key): if on { "yes" } else { "no" },
        "nested": {"a": {"b": [false, {"c": null}]}},
        "op": if pid == 0 { Value::Null } else { value!(in heap(); "text") },
    });
    assert_eq!(v.get("ph").unwrap(), &"X");
    assert_eq!(*v.get("pid").unwrap(), 7u64);
    assert_eq!(v.get("name").unwrap(), "link", "a String is read by reference, not moved");
    assert_eq!(name.as_str(), "link");
    let args = v.get("args").unwrap().as_list().unwrap();
    assert_eq!(args.len(), 8);
    assert_eq!(args[1].as_f64(), Some(2.5));
    assert!(args[2].is_null());
    assert_eq!(args[5].as_i64(), Some(-3));
    assert_eq!(args[6].as_list().map(<[_]>::len), Some(0));
    assert_eq!(args[7].as_map().map(Map::len), Some(0));
    assert!(v.get("none").unwrap().is_null());
    assert_eq!(v.get("dynamic").unwrap(), &"yes");
    assert_eq!(v.get("op").unwrap(), &"text");
    let keys = Vec::from_iter_in(v.as_map().unwrap().iter().map(|(k, _)| k), heap());
    assert_eq!(keys, ["ph", "pid", "name", "args", "none", "dynamic", "nested", "op"], "insertion order");
    let sorted = Vec::from_iter_in(v.as_map().unwrap().sorted().map(|(k, _)| k), heap());
    assert_eq!(sorted, ["args", "dynamic", "name", "nested", "none", "op", "ph", "pid"]);
    assert!(value!(in heap(); null).is_null());
    assert_eq!(value!(in heap(); [1, 2,]).as_list().map(<[_]>::len), Some(2), "a trailing comma");
    assert_eq!(value!(in heap(); {"a": 1, "a": 2}).get("a").unwrap(), &2u64, "the later key wins");
    let inner = value!(in heap(); {"k": [1]});
    let outer = value!(in heap(); {"inner": inner, "again": inner});
    assert_eq!(outer.get("again").unwrap(), &inner);
}

#[test]
fn debug_is_cbor_diagnostic_notation() {
    let mut bytes = Vec::new_in(heap());
    bytes.extend_from_slice(&[0, 255]);
    let mut v = value!(in heap(); {"a": [1, 2.5, null, "q\""], "z": {}});
    v.as_map_mut().unwrap().insert(text("b"), Value::Bytes(bytes));
    assert_eq!(format(heap(), format_args!("{v:?}")), r#"{"a": [1, 2.5, null, "q\""], "z": {}, "b": h'00ff'}"#);
    assert_eq!(format(heap(), format_args!("{:?}", Value::<Heap>::Float(f64::NAN))), "NaN");
}

#[test]
fn integers_are_exact_and_floats_compare_by_bits() {
    assert_eq!(Int::from_i64(5), Int::from_u64(5), "one representation per number");
    assert_eq!(Int::from_u64(u64::MAX).as_i64(), None);
    assert_eq!(Int::from_i64(i64::MIN).as_u64(), None);
    assert!(Int::from_i64(-1) < Int::from_u64(u64::MAX));
    assert_eq!(Int::from_u64(1 << 53).as_f64_exact(), Some(9007199254740992.0));
    assert_eq!(Int::from_u64((1 << 53) + 1).as_f64_exact(), None);
    assert_eq!(Value::<Heap>::Float(f64::NAN), Value::<Heap>::Float(f64::NAN));
    assert_ne!(Value::<Heap>::Float(0.0), Value::<Heap>::Float(-0.0));
    assert_ne!(Value::<Heap>::Float(1.0), value!(in heap(); 1), "a float is not an integer");
}

/// A test type read and written by hand, as reflection will.
#[derive(Debug, PartialEq)]
struct Run {
    suite: String<Heap>,
    timeout_minutes: u32,
    ids: Vec<String<Heap>, Heap>,
}

impl FromValue<Heap> for Run {
    fn from_value(c: &Cursor<'_, '_, Heap>) -> Result<Run, ShapeError<Heap>> {
        c.fields(|f| {
            let suite = f.take("suite")?;
            let timeout_minutes = f.take_opt("timeout_minutes")?.unwrap_or(300);
            let ids = f.take_opt("ids")?.unwrap_or_else(|| Vec::new_in(heap()));
            Ok(Run { suite, timeout_minutes, ids })
        })
    }
}

fn read(v: &Value<Heap>) -> Result<Run, String<Heap>> {
    Cursor::root(v, heap()).get::<Run>().map_err(shown)
}

#[test]
fn typed_reading_names_the_path() {
    let run = read(&value!(in heap(); {"suite": "uv", "ids": ["a"]})).unwrap();
    assert_eq!(run, Run { suite: text("uv"), timeout_minutes: 300, ids: Vec::from_array_in([text("a")], heap()) });
    assert_eq!(read(&value!(in heap(); [1])).unwrap_err(), "the value: expected map, found list");
    assert_eq!(read(&value!(in heap(); {})).unwrap_err(), "suite: missing");
    assert_eq!(
        read(&value!(in heap(); {"suite": "uv", "zeta": 1})).unwrap_err(),
        r#"the value: unknown field "zeta"; known: "suite", "timeout_minutes", "ids""#
    );
    assert_eq!(
        read(&value!(in heap(); {"suite": "uv", "ids": ["a", 2]})).unwrap_err(),
        "ids[1]: expected text, found integer"
    );
    assert_eq!(
        read(&value!(in heap(); {"suite": "uv", "timeout_minutes": 5000000000u64})).unwrap_err(),
        "timeout_minutes: out of range for u32"
    );
    let deep = value!(in heap(); {"a": {"b": [0, 1, 2, {"x.y": true}]}});
    let root = Cursor::root(&deep, heap());
    let a = root.field("a").unwrap();
    let b = a.field("b").unwrap();
    let three = b.index(3).unwrap();
    let error = three.field("x.y").unwrap().text().unwrap_err();
    assert_eq!(shown(error), r#"a.b[3]."x.y": expected text, found bool"#);
    assert_eq!(b.index(9).unwrap_err().shape, Shape::NoIndex { len: 4 });
    assert_eq!(root.field("a").unwrap().expected(Kind::Text).shape, Shape::Expected { expected: Kind::Text, found: Kind::Map });
}

/// A plain struct through `fields!`: both fields optional, so only the unknown-field check
/// speaks.
struct Paint<A: core::alloc::Allocator> {
    color: Option<String<A>>,
    size: Option<u32>,
}
fields!(for<A> Paint<A> { ; color, size });

/// One required field, for the missing-but-near case.
struct Pen<A: core::alloc::Allocator> {
    color: String<A>,
}
fields!(for<A> Pen<A> { color });

fn at_a_b<T: FromValue<Heap>>(v: &Value<Heap>) -> Result<T, String<Heap>> {
    let root = Cursor::root(v, heap());
    let a = root.field("a").map_err(shown)?;
    let b = a.field("b").map_err(shown)?;
    b.get::<T>().map_err(shown)
}

#[test]
fn reading_is_strict_by_default() {
    let paint = at_a_b::<Paint<Heap>>(&value!(in heap(); {"a": {"b": {"color": "red", "size": 3}}})).unwrap();
    assert_eq!((paint.color.as_deref(), paint.size), (Some("red"), Some(3)));
    assert_eq!(
        at_a_b::<Paint<Heap>>(&value!(in heap(); {"a": {"b": {"colour": "red", "size": 3}}})).err().unwrap(),
        r#"a.b: unknown field "colour" (did you mean "color"?); known: "color", "size""#,
        "the exact text: every extra key, the nearest known name, the known names"
    );
    assert_eq!(
        at_a_b::<Paint<Heap>>(&value!(in heap(); {"a": {"b": {"colour": 1, "zzz": 2}}})).err().unwrap(),
        r#"a.b: unknown fields "colour" (did you mean "color"?), "zzz"; known: "color", "size""#
    );
    assert_eq!(
        at_a_b::<Pen<Heap>>(&value!(in heap(); {"a": {"b": {"colour": "red"}}})).err().unwrap(),
        r#"a.b.color: missing (found unknown field "colour")"#
    );
    let written = Paint::<Heap> { color: None, size: Some(2) }.to_value(heap());
    assert_eq!(written, value!(in heap(); {"size": 2}), "`None` is left out");

    // The opt-out is named at the call and hands the extra keys back.
    let v = value!(in heap(); {"color": "red", "extra": 1});
    let (color, extra) = Cursor::root(&v, heap())
        .fields_allowing_extra(|f| f.take::<String<Heap>>("color"))
        .unwrap();
    assert_eq!((color.as_str(), extra.keys.as_slice()), ("red", ["extra"].as_slice()));

    // No coercion between kinds; an integer outside its type is refused.
    let one = value!(in heap(); 1);
    let get = |v: &Value<Heap>| Cursor::root(v, heap()).get::<bool>().map_err(shown);
    assert_eq!(get(&one).unwrap_err(), "the value: expected bool, found integer", "`1` is no `true`");
    let text_one = value!(in heap(); "1");
    assert_eq!(
        shown(Cursor::root(&text_one, heap()).get::<u32>().unwrap_err()),
        "the value: expected integer, found text",
        "a number in a string is text"
    );
    let float_one = value!(in heap(); 1.0);
    assert_eq!(
        shown(Cursor::root(&float_one, heap()).get::<i64>().unwrap_err()),
        "the value: expected integer, found float"
    );
    assert_eq!(
        shown(Cursor::root(&one, heap()).get::<f64>().unwrap_err()),
        "the value: expected float, found integer"
    );
    assert_eq!(Cursor::root(&one, heap()).f64_or_int().unwrap(), 1.0, "only when asked by name");
    let big = value!(in heap(); 300);
    assert_eq!(shown(Cursor::root(&big, heap()).get::<u8>().unwrap_err()), "the value: out of range for u8");

    // An enum's unknown name lists the known ones.
    let blue = value!(in heap(); "Blue");
    assert_eq!(
        shown(Cursor::root(&blue, heap()).one_of(&["red", "blue"]).unwrap_err()),
        r#"the value: unknown variant "Blue" (did you mean "blue"?); known: "red", "blue""#
    );
    let red = value!(in heap(); "red");
    assert_eq!(Cursor::root(&red, heap()).one_of(&["red", "blue"]).unwrap(), 0);
}

/// Exercise the same depths on the runner stack and, with the std adapter, on 64 KiB.
pub(crate) fn deep_case(body: impl FnOnce() + Send + 'static) {
    #[cfg(feature = "std")]
    crate::std_types::on_small_stack(body);
    #[cfg(not(feature = "std"))]
    body();
}

/// A value `n` deep, lists and maps by turns, built without recursion.
fn deep(n: usize) -> Value<Heap> {
    let mut v = Value::Null;
    for i in 0..n {
        v = match i % 2 {
            0 => Value::List(Vec::from_array_in([v], heap())),
            _ => {
                let mut map = Map::new_in(heap());
                map.insert(text("k"), v);
                Value::Map(map)
            }
        };
    }
    v
}

/// The most containers open at once, walked.
fn depth_of(v: &Value<Heap>) -> usize {
    let mut walk = crate::Walk::new_in(v, crate::Order::Sorted, heap());
    let mut most = 0;
    while walk.next().is_some() {
        most = most.max(walk.depth());
    }
    most
}

#[test]
fn map_growth_failure_keeps_the_index_and_take_needs_no_growth() {
    for refusal in [0, 1] {
        let alloc = blaze_own::testing::FailAt::never(heap());
        let mut map = Map::new_in(&alloc);
        let key = String::from_str_in("key", &alloc);
        alloc.fail_at(alloc.seen() + refusal);
        assert!(map.try_insert(key, Value::Null).is_err());
        assert!(map.is_empty());
        assert!(map.get("key").is_none());
        assert!(map.try_insert(String::from_str_in("key", &alloc), Value::Null).unwrap().is_none());
        let before = alloc.seen();
        let taken = map.take();
        assert_eq!(alloc.seen(), before);
        assert!(map.get("key").is_none());
        assert_eq!(taken.position("key"), Some(0));
    }
}

#[test]
fn nested_map_clone_preserves_entries_and_sorted_index() {
    let mut map = Map::new_in(heap());
    map.insert(text("z"), Value::Null);
    map.insert(text("m"), Value::Bool(true));
    map.insert(text("a"), Value::Bool(false));
    // Reinserting by key would collapse this pair and lose its sorted order.
    map.insert_planted(text("a"), Value::Null, DataPlant::DuplicateOnHit);
    let original = Value::List(Vec::from_array_in([Value::Map(map)], heap()));
    let copy = original.clone();
    let source = original.at(0).unwrap().as_map().unwrap();
    let cloned = copy.at(0).unwrap().as_map().unwrap();
    assert!(cloned.iter().eq(source.iter()));
    assert!(cloned.sorted().eq(source.sorted()));
    assert_eq!(cloned.get("m").unwrap().as_bool(), Some(true));
}

#[test]
fn builder_bounds_capacity_hints_and_walks_deep_values() {
    deep_case(|| {
        let mut build = crate::Build::new_in(heap(), heap());
        build.start_map(usize::MAX);
        assert_eq!(build.key(text("k")), Ok(()));
        build.start_list(usize::MAX);
        for _ in 0..4096 {
            build.start_list(1);
        }
        build.value(Value::Null);
        for _ in 0..4098 {
            build.end();
        }
        assert!(!build.alloc_failed());
        let doc = build.finish().unwrap();
        assert_eq!(depth_of(&doc), 4098);
        assert_eq!(doc, doc.clone());
    });
}

#[test]
fn deep_values_clone() {
    deep_case(|| {
        for n in [4_000, 4_001] {
            let original = deep(n);
            let copy = original.clone();
            assert_eq!(depth_of(&original), n);
            assert_eq!(depth_of(&copy), n);
        }
    });
}

#[test]
fn deep_values_copy_and_drop() {
    for n in [128, 1_000_000] {
        deep_case(move || {
            let v = deep(n);
            let copy = v.copy_in(heap());
            assert_eq!(depth_of(&copy), n);
            drop(v);
            drop(copy);
        });
    }
}

#[test]
fn to_value_covers_the_standard_shapes() {
    let list = [1u8, 2, 3];
    assert_eq!(list.to_value(heap()), value!(in heap(); [1, 2, 3]));
    assert_eq!('é'.to_value(heap()), value!(in heap(); "é"));
    assert_eq!(Some(1i64).to_value(heap()), value!(in heap(); 1));
    assert_eq!(None::<i64>.to_value(heap()), Value::<Heap>::Null);
    assert_eq!(i64::MIN.to_value(heap()).as_i64(), Some(i64::MIN));
}

/// How the map parted from its model.
#[derive(Clone, PartialEq, Eq, Debug)]
enum MapBroken {
    /// A remove handed back another value than the model's.
    RemoveDiffers { key: &'static str, got: Option<u64>, want: Option<u64> },
    /// The sorted view is not the model's entries.
    SortedDiffers { sorted: Vec<(String<Heap>, u64), Heap>, want: Vec<(String<Heap>, u64), Heap> },
    /// Insertion order is not the order the model first saw the keys in.
    OrderDiffers { order: Vec<String<Heap>, Heap>, want: Vec<String<Heap>, Heap> },
    /// A lookup is not the model's.
    GetDiffers { key: &'static str },
}

impl fmt::Display for MapBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MapBroken::RemoveDiffers { key, got, want } => {
                write!(f, "remove {key:?} gave {got:?}, unlike the model's {want:?}")
            }
            MapBroken::SortedDiffers { sorted, want } => {
                write!(f, "the sorted view {sorted:?} differs from the model {want:?}")
            }
            MapBroken::OrderDiffers { order, want } => {
                write!(f, "insertion order {order:?} differs from the model {want:?}")
            }
            MapBroken::GetDiffers { key } => write!(f, "get {key:?} differs from the model"),
        }
    }
}

/// The map against a sorted array of independent slots under inserts and removes, in both orders; every insert
/// takes `plant` ([`NoPlant`] for the clean run).
fn map_agrees(tape: &Tape, plant: impl Planted<DataPlant>) -> Result<(), Broken<MapBroken>> {
    let keys = ["a", "b", "c", "d", "aa", ""];
    let mut map = Map::new_in(heap());
    let mut model = keys.map(|key| (key, None::<u64>));
    model.sort_unstable();
    let mut first_seen = Vec::<&str, Heap>::new_in(heap());
    let ops = tape.vec(0..=24, "ops", |t| (t.coin("remove"), *t.one_of(&keys, "key"), t.range(0..100, "n")));
    for (remove, key, n) in ops {
        let (_, slot) = model.iter_mut().find(|(k, _)| *k == key).unwrap();
        if remove {
            let got = map.remove(key).and_then(|v| v.as_u64());
            let want = slot.take();
            if got != want {
                return Err(Broken::Oracle(MapBroken::RemoveDiffers { key, got, want }));
            }
            first_seen.retain(|k| *k != key);
        } else {
            map.insert_planted(text(key), Value::Int(Int::from_u64(n)), plant);
            if slot.replace(n).is_none() {
                first_seen.push(key);
            }
        }
    }
    let sorted = Vec::from_iter_in(map.sorted().map(|(k, v)| (text(k), v.as_u64().unwrap_or(u64::MAX))), heap());
    let want = Vec::from_iter_in(model.iter().filter_map(|(k, v)| v.map(|n| (text(k), n))), heap());
    if sorted != want {
        return Err(Broken::Oracle(MapBroken::SortedDiffers { sorted, want }));
    }
    let order = Vec::from_iter_in(map.iter().map(|(k, _)| text(k)), heap());
    let want = Vec::from_iter_in(first_seen.iter().map(|k| text(k)), heap());
    if order != want {
        return Err(Broken::Oracle(MapBroken::OrderDiffers { order, want }));
    }
    for (key, want) in model {
        if map.get(key).and_then(Value::as_u64) != want {
            return Err(Broken::Oracle(MapBroken::GetDiffers { key }));
        }
    }
    Ok(())
}

impl Plant<MapBroken> for DataPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::DuplicateOnHit];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::DuplicateOnHit => "DuplicateOnHit",
        }
    }

    fn breaks(self) -> Expect<MapBroken> {
        match self {
            Self::None => Expect::new("no invariant", |_| false),
            Self::DuplicateOnHit => Expect::new("duplicate key or stale removal", |error| {
                matches!(error, MapBroken::SortedDiffers { .. } | MapBroken::RemoveDiffers { .. })
            }),
        }
    }
}

#[test]
fn the_map_agrees_with_a_model() {
    blaze_sim::check(Config::cases(500), |tape| map_agrees(tape, NoPlant));
}

#[test]
fn every_map_plant_is_caught_by_its_invariant() {
    controls(Config::cases(500), |tape, plant: DataPlant| map_agrees(tape, plant));
}
