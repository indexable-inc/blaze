//! Builders for the shapes today's JSON call sites use, typed reading's paths, and the map
//! against a model with its planted-bug control.

use core::{alloc::Allocator, fmt};

use blaze_own::{Alloc, DropWith, LinearGuard, String, Vec, cap, planted::Planted, replace_linear, text::format};
use blaze_sim::{Broken, Config, Expect, NoPlant, Plant, Tape, controls};

use crate::test_support::{err, ok, some};
use crate::{
    ArrayBuilder, Cursor, DataPlant, Field, FromValue, Int, Kind, Map, RecordBuilder, Shape, ShapeError,
    ToValue, Value,
};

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
    let mut children = some(Value::List(list).into_list());
    assert_eq!(children.as_ptr(), items);
    let bytes = some(some(children.pop()).into_bytes());
    assert_eq!(bytes.as_ptr(), data);
    assert_eq!(bytes.as_slice(), b"hi");
    assert!(some(children.pop()).into_bytes().is_none());
    assert!(Value::<Heap>::Null.into_list().is_none());
}

#[test]
fn invalid_names_the_type_and_the_reason() {
    let value = Value::record(heap()).field("v", "x").build();
    let root = Cursor::root(&value, heap());
    let error = ok(root.field("v")).invalid("version", &"no digits at byte 0");
    assert_eq!(error.shape, Shape::Invalid { ty: "version" });
    assert_eq!(shown(error), "v: not a version: no digits at byte 0");
}

pub(crate) fn text(s: &str) -> String<Heap> {
    String::from_str_in(s, heap())
}

#[test]
fn builders_cover_the_shapes_the_tree_uses() {
    let pid = 7u32;
    let name = text("link");
    let none: Option<u64> = None;
    let key = "dynamic";
    let on = true;
    let args = Value::array(heap())
        .item(&1)
        .item(&2.5)
        .value(Value::Null)
        .item(&true)
        .item("x")
        .item(&-3)
        .value(Value::empty_array(heap()))
        .value(Value::empty_object(heap()))
        .build();
    let nested = at_a_b_value(Value::array_from(
        [Value::Bool(false), Value::object_from([("c", Value::Null)], heap())],
        heap(),
    ));
    let v = Value::record(heap())
        .field("ph", "X")
        .field("pid", &pid)
        .field("name", &name)
        .entry("args", args)
        .field("none", &none)
        .field(key, if on { "yes" } else { "no" })
        .entry("nested", nested)
        .entry("op", if pid == 0 { Value::Null } else { Value::text("text", heap()) })
        .build();
    assert_eq!(some(v.get("ph")), &"X");
    assert_eq!(*some(v.get("pid")), 7u64);
    assert_eq!(some(v.get("name")), "link", "a String is read by reference, not moved");
    assert_eq!(name.as_str(), "link");
    let args = some(some(v.get("args")).as_list());
    assert_eq!(args.len(), 8);
    assert_eq!(some(args.get(1)).as_f64(), Some(2.5));
    assert!(some(args.get(2)).is_null());
    assert_eq!(some(args.get(5)).as_i64(), Some(-3));
    assert_eq!(some(args.get(6)).as_list().map(<[_]>::len), Some(0));
    assert_eq!(some(args.get(7)).as_map().map(Map::len), Some(0));
    assert!(some(v.get("none")).is_null());
    assert_eq!(some(v.get("dynamic")), &"yes");
    assert_eq!(some(v.get("op")), &"text");
    let map = some(v.as_map());
    let keys = ["ph", "pid", "name", "args", "none", "dynamic", "nested", "op"];
    assert!(map.iter().map(|(k, _)| k).eq(keys), "insertion order");
    assert!(map.sorted().map(|(k, _)| k).eq(["args", "dynamic", "name", "nested", "none", "op", "ph", "pid"]));
    assert!(Value::<Heap>::Null.is_null());
    let pair = Value::array_from([1, 2,].map(|n| Value::from_in(&n, heap())), heap());
    assert_eq!(pair.as_list().map(<[_]>::len), Some(2), "a trailing comma");
    let duplicate = Value::object_from(
        [("a", Value::from_in(&1i64, heap())), ("b", Value::Null), ("a", Value::from_in(&2i64, heap()))],
        heap(),
    );
    assert_eq!(some(duplicate.get("a")), &2u64, "the later key wins");
    assert!(some(duplicate.as_map()).iter().map(|(k, _)| k).eq(["a", "b"]));
    let inner = Value::record(heap()).field("k", &[1]).build();
    let outer = Value::object_from_fields(
        [Field::new("inner", inner.clone()), Field::of("again", &inner, heap())],
        heap(),
    );
    assert_eq!(some(outer.get("again")), &inner);
}

#[test]
fn mutable_builders_return_containers_and_skip_absent_updates() {
    let mut array = ArrayBuilder::with_capacity(2, heap());
    array.push_item("a").push_value(Value::Bool(true));
    let items = array.build_vec();
    assert_eq!(items.as_slice(), &[Value::text("a", heap()), Value::Bool(true)]);

    let mut record = RecordBuilder::with_capacity(2, heap());
    record.push_entry("items", Value::List(items)).push_field("size", &2);
    record.push_opt_field("size", &None::<u32>);
    let map = record.build_map();
    assert_eq!(map.len(), 2);
    assert_eq!(some(map.get("size")).as_u64(), Some(2));
    assert_eq!(some(map.get("items")).as_list().map(<[_]>::len), Some(2));
}

#[test]
fn debug_is_cbor_diagnostic_notation() {
    let bytes = Vec::from_slice_in(&[0, 255], heap());
    let list = Value::array(heap()).item(&1).item(&2.5).value(Value::Null).item("q\"").build();
    let mut v = Value::object_from([("a", list), ("z", Value::empty_object(heap()))], heap());
    some(v.as_map_mut()).insert(text("b"), Value::Bytes(bytes));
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
    assert_ne!(Value::<Heap>::Float(1.0), Value::from_in(&1, heap()), "a float is not an integer");
}

/// A test type read and written by hand, as reflection will.
#[derive(Debug, PartialEq)]
struct Run {
    suite: String<Heap>,
    timeout_minutes: u32,
    ids: cap::Vec<String<Heap>>,
}

impl Drop for Run {
    #[blaze::consumes]
    fn drop(&mut self) {
        with alloc = heap() {
            replace_linear(&mut self.ids, cap::Vec::new()).free();
        }
    }
}

impl FromValue<Heap> for Run {
    fn from_value(c: &Cursor<'_, '_, Heap>) -> Result<Run, ShapeError<Heap>> {
        c.fields(|f| {
            let suite = f.take("suite")?;
            let timeout_minutes = f.take_opt("timeout_minutes")?.unwrap_or(300);
            let mut ids = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(heap()));
            if let Some(field) = f.cursor_opt("ids")? {
                if !field.is_null() {
                    field.each(|item| {
                        let id = item.get::<String<Heap>>()?;
                        with alloc = heap() { ids.push(id); }
                        Ok::<(), ShapeError<Heap>>(())
                    })?;
                }
            }
            Ok(Run { suite, timeout_minutes, ids: LinearGuard::dismiss(ids) })
        })
    }
}

fn read(v: &Value<Heap>) -> Result<Run, String<Heap>> {
    Cursor::root(v, heap()).get::<Run>().map_err(shown)
}

#[test]
fn typed_reading_names_the_path() {
    let suite = || Value::record(heap()).field("suite", "uv");
    let run = ok(read(&suite().field("ids", &["a"]).build()));
    assert_eq!(run.suite, "uv");
    assert_eq!(run.timeout_minutes, 300);
    assert_eq!(run.ids.as_slice(), &[text("a")]);
    assert_eq!(err(read(&Value::from_in(&[1], heap()))), "the value: expected map, found list");
    assert_eq!(err(read(&Value::empty_object(heap()))), "suite: missing");
    assert_eq!(
        err(read(&suite().field("zeta", &1).build())),
        r#"the value: unknown field "zeta"; known: "suite", "timeout_minutes", "ids""#
    );
    assert_eq!(
        err(read(&suite().entry("ids", Value::array(heap()).item("a").item(&2).build()).build())),
        "ids[1]: expected text, found integer"
    );
    assert_eq!(
        err(read(&suite().field("timeout_minutes", &5_000_000_000u64).build())),
        "timeout_minutes: out of range for u32"
    );
    let mut list = Value::array(heap());
    list.push_item(&0).push_item(&1).push_item(&2);
    list.push_value(Value::record(heap()).field("x.y", &true).build());
    let deep = at_a_b_value(list.build());
    let root = Cursor::root(&deep, heap());
    let a = ok(root.field("a"));
    let b = ok(a.field("b"));
    let three = ok(b.index(3));
    let error = err(ok(three.field("x.y")).text());
    assert_eq!(shown(error), r#"a.b[3]."x.y": expected text, found bool"#);
    assert_eq!(err(b.index(9)).shape, Shape::NoIndex { len: 4 });
    assert_eq!(a.expected(Kind::Text).shape, Shape::Expected { expected: Kind::Text, found: Kind::Map });
}

/// Both fields are optional, so only the unknown-field check speaks.
struct Paint<A: Allocator> {
    color: Option<String<A>>,
    size: Option<u32>,
}

impl<A: Allocator + Clone> FromValue<A> for Paint<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| Ok(Self { color: f.take_opt("color")?, size: f.take_opt("size")? }))
    }
}

impl<A: Allocator + Clone> ToValue<A> for Paint<A> {
    fn to_value(&self, alloc: A) -> Value<A> {
        Value::record(alloc).opt_field("color", &self.color).opt_field("size", &self.size).build()
    }
}

/// One required field, for the missing-but-near case.
struct Pen<A: Allocator> {
    color: String<A>,
}

impl<A: Allocator + Clone> FromValue<A> for Pen<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| Ok(Self { color: f.take("color")? }))
    }
}

impl<A: Allocator + Clone> ToValue<A> for Pen<A> {
    fn to_value(&self, alloc: A) -> Value<A> {
        Value::record(alloc).field("color", &self.color).build()
    }
}

fn at_a_b_value(value: Value<Heap>) -> Value<Heap> {
    Value::object_from([("a", Value::object_from([("b", value)], heap()))], heap())
}

fn at_a_b<T: FromValue<Heap>>(v: &Value<Heap>) -> Result<T, String<Heap>> {
    let root = Cursor::root(v, heap());
    let a = root.field("a").map_err(shown)?;
    let b = a.field("b").map_err(shown)?;
    b.get::<T>().map_err(shown)
}

#[test]
fn reading_is_strict_by_default() {
    let paint_value = |name| at_a_b_value(Value::record(heap()).field(name, "red").field("size", &3).build());
    let paint = ok(at_a_b::<Paint<Heap>>(&paint_value("color")));
    assert_eq!((paint.color.as_deref(), paint.size), (Some("red"), Some(3)));
    assert_eq!(
        err(at_a_b::<Paint<Heap>>(&paint_value("colour"))),
        r#"a.b: unknown field "colour" (did you mean "color"?); known: "color", "size""#,
        "the exact text: every extra key, the nearest known name, the known names"
    );
    let unknown = at_a_b_value(Value::record(heap()).field("colour", &1).field("zzz", &2).build());
    assert_eq!(
        err(at_a_b::<Paint<Heap>>(&unknown)),
        r#"a.b: unknown fields "colour" (did you mean "color"?), "zzz"; known: "color", "size""#
    );
    let typo = at_a_b_value(Value::record(heap()).field("colour", "red").build());
    assert_eq!(
        err(at_a_b::<Pen<Heap>>(&typo)),
        r#"a.b.color: missing (found unknown field "colour")"#
    );
    let written = Paint::<Heap> { color: None, size: Some(2) }.to_value(heap());
    assert_eq!(written, Value::record(heap()).field("size", &2).build(), "`None` is left out");

    // The opt-out is named at the call and hands the extra keys back.
    let v = Value::record(heap()).field("color", "red").field("extra", &1).build();
    let (color, extra) = ok(Cursor::root(&v, heap()).fields_allowing_extra(|f| f.take::<String<Heap>>("color")));
    assert_eq!((color.as_str(), extra.keys.as_slice()), ("red", ["extra"].as_slice()));

    // No coercion between kinds; an integer outside its type is refused.
    let one = Value::from_in(&1, heap());
    let get = |v: &Value<Heap>| Cursor::root(v, heap()).get::<bool>().map_err(shown);
    assert_eq!(err(get(&one)), "the value: expected bool, found integer", "`1` is no `true`");
    let text_one = Value::text("1", heap());
    assert_eq!(
        shown(err(Cursor::root(&text_one, heap()).get::<u32>())),
        "the value: expected integer, found text",
        "a number in a string is text"
    );
    let float_one = Value::from_in(&1.0, heap());
    assert_eq!(
        shown(err(Cursor::root(&float_one, heap()).get::<i64>())),
        "the value: expected integer, found float"
    );
    assert_eq!(
        shown(err(Cursor::root(&one, heap()).get::<f64>())),
        "the value: expected float, found integer"
    );
    assert_eq!(ok(Cursor::root(&one, heap()).f64_or_int()), 1.0, "only when asked by name");
    let big = Value::from_in(&300, heap());
    assert_eq!(shown(err(Cursor::root(&big, heap()).get::<u8>())), "the value: out of range for u8");

    // An enum's unknown name lists the known ones.
    let blue = Value::text("Blue", heap());
    assert_eq!(
        shown(err(Cursor::root(&blue, heap()).one_of(&["red", "blue"]))),
        r#"the value: unknown variant "Blue" (did you mean "blue"?); known: "red", "blue""#
    );
    let red = Value::text("red", heap());
    assert_eq!(ok(Cursor::root(&red, heap()).one_of(&["red", "blue"])), 0);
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
        v = if i % 2 == 0 {
            Value::array_from([v], heap())
        } else {
            let mut map = Map::new_in(heap());
            map.insert(text("k"), v);
            Value::Map(map)
        };
    }
    v
}

#[test]
fn strict_cursor_keeps_the_depth_limit() {
    fn descend(cursor: Cursor<'_, '_, Heap>, remaining: usize) -> Result<(), ShapeError<Heap>> {
        if remaining == 0 {
            return Ok(());
        }
        let strict = cursor.strict();
        let child = if remaining % 2 == 0 { strict.field("k")? } else { strict.index(0)? };
        descend(child, remaining - 1)
    }

    ok(descend(Cursor::root(&deep(64), heap()), 64));
    let failure = err(descend(Cursor::root(&deep(65), heap()), 65));
    assert_eq!(failure.shape, Shape::Invalid { ty: "value" });
    assert!(failure.path.as_str().ends_with(".k[0]"));
}

#[test]
fn length_first_paths_follow_the_open_maps() {
    let child = Value::record(heap()).field("long", &1).field("b", &2).build();
    let doc = Value::record(heap())
        .field("last", &3)
        .entry("a", Value::array_from([child], heap()))
        .build();
    let mut walk = crate::Walk::new_in(&doc, crate::Order::LengthFirst, heap());
    with alloc = heap() {
        let mut paths = cap::Vec::new();
        while let Some(visit) = walk.next() {
            if let crate::Visit::Leaf(_) = visit {
                let mut path = String::new_in(heap());
                ok(walk.path_into(&mut path));
                paths.push(path);
            }
        }
        assert_eq!(paths.as_slice(), &[text("a[0].b"), text("a[0].long"), text("last")]);
        paths.free();
    }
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
        assert!(ok(map.try_insert(String::from_str_in("key", &alloc), Value::Null)).is_none());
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
    let original = Value::array_from([Value::Map(map)], heap());
    let copy = original.clone();
    let source = some(some(original.at(0)).as_map());
    let cloned = some(some(copy.at(0)).as_map());
    assert!(cloned.iter().eq(source.iter()));
    assert!(cloned.sorted().eq(source.sorted()));
    assert_eq!(some(cloned.get("m")).as_bool(), Some(true));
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
        let doc = some(build.finish());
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
    assert_eq!(list.to_value(heap()), Value::array_from([1, 2, 3].map(|n| Value::from_in(&n, heap())), heap()));
    assert_eq!('é'.to_value(heap()), Value::text("é", heap()));
    assert_eq!(Some(1i64).to_value(heap()), Value::from_in(&1, heap()));
    assert_eq!(None::<i64>.to_value(heap()), Value::<Heap>::Null);
    assert_eq!(i64::MIN.to_value(heap()).as_i64(), Some(i64::MIN));
}

/// How the map parted from its model.
#[derive(Clone, PartialEq, Eq, Debug)]
enum MapBroken {
    /// A remove handed back another value than the model's.
    RemoveDiffers { key: &'static str, got: Option<u64>, want: Option<u64> },
    /// The sorted view is not the model's entries.
    SortedDiffers { sorted: String<Heap>, want: String<Heap> },
    /// Insertion order is not the order the model first saw the keys in.
    OrderDiffers { order: String<Heap>, want: String<Heap> },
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
                write!(f, "the sorted view {sorted} differs from the model {want}")
            }
            MapBroken::OrderDiffers { order, want } => {
                write!(f, "insertion order {order} differs from the model {want}")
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
    with alloc = heap() {
        let mut first_seen = LinearGuard::new(cap::Vec::<&str>::new(), |v| v.drop_with(heap()));
        let ops = tape.vec(0..=24, "ops", |t| (t.coin("remove"), *t.one_of(&keys, "key"), t.range(0..100, "n")));
        for (remove, key, n) in ops {
            let (_, slot) = some(model.iter_mut().find(|(k, _)| *k == key));
            if remove {
                let got = map.remove(key).and_then(|v| v.as_u64());
                let want = slot.take();
                if got != want {
                    return Err(Broken::Oracle(MapBroken::RemoveDiffers { key, got, want }));
                }
                first_seen.retain_mut(|k| *k != key);
            } else {
                map.insert_planted(text(key), Value::Int(Int::from_u64(n)), plant);
                if slot.replace(n).is_none() {
                    first_seen.push(key);
                }
            }
        }
        let mut sorted = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(heap()));
        sorted.extend_from_iter(map.sorted().map(|(k, v)| (k, v.as_u64().unwrap_or(u64::MAX))));
        let mut want = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(heap()));
        want.extend_from_iter(model.iter().filter_map(|(k, v)| v.map(|n| (*k, n))));
        if sorted.as_slice() != want.as_slice() {
            return Err(Broken::Oracle(MapBroken::SortedDiffers {
                sorted: format(heap(), format_args!("{:?}", sorted.as_slice())),
                want: format(heap(), format_args!("{:?}", want.as_slice())),
            }));
        }
        let mut order = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(heap()));
        order.extend_from_iter(map.iter().map(|(k, _)| k));
        if order.as_slice() != first_seen.as_slice() {
            return Err(Broken::Oracle(MapBroken::OrderDiffers {
                order: format(heap(), format_args!("{:?}", order.as_slice())),
                want: format(heap(), format_args!("{:?}", first_seen.as_slice())),
            }));
        }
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
