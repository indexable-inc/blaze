// Wave O-1: local types, associated projections, and variant value/pattern paths.
use core::f64::consts::{TAU, LOG2_E, SQRT_2};

trait Assoc {
    fn assoc_fn(value: u32) -> u32;
}

struct AddSeven;
struct TimesThree;

impl Assoc for AddSeven {
    fn assoc_fn(value: u32) -> u32 {
        value + 7u32
    }
}

impl Assoc for TimesThree {
    fn assoc_fn(value: u32) -> u32 {
        value * 3u32
    }
}

fn call_assoc<F: Assoc>(value: u32) -> u32 {
    F::assoc_fn(value)
}

struct Sentinel {
    value: u32,
}

impl Default for Sentinel {
    fn default() -> Self {
        Sentinel { value: 73u32 }
    }
}

enum Payload {
    First(u32),
    Second(u16),
    Unit,
}

fn projected_into_iter<I: IntoIterator>(values: I) -> I::IntoIter {
    values.into_iter()
}

fn projected_next<I: Iterator>(iter: &mut I) -> Option<I::Item> {
    iter.next()
}

trait Produce {
    type Output;
    fn produce(self) -> Self::Output;
}

struct Seed(u32);

impl Produce for Seed {
    type Output = u32;

    fn produce(self) -> Self::Output {
        self.0 + 5u32
    }
}

fn empty<T>() -> Option<T> {
    None::<T>
}

mod module {
    pub struct Unit;
}

fn accept_unit(_value: module::Unit) -> u32 {
    89u32
}

#[derive(Copy, Clone, PartialEq, Eq)]
enum E {
    Var,
    Other,
}

impl E {
    const CONST: E = E::Var;
}

fn match_const(value: E) -> u32 {
    match value {
        E::CONST => 11u32,
        E::Other => 22u32,
    }
}

fn match_alias(value: E) -> u32 {
    use E::{Var as Alias};
    match value {
        Alias => 33u32,
        E::Other => 44u32,
    }
}

fn match_other_alias(value: E) -> bool {
    use E::Other as Alias;
    let is_other = |value: E| -> bool {
        match value {
            Alias => true,
            E::Var => false,
        }
    };
    is_other(value)
}

struct Container<T> {
    value: Option<T>,
}

impl<T> Container<T> {
    fn new() -> Self {
        Container { value: None }
    }

    fn put(&mut self, value: T) {
        self.value = Some(value);
    }

    fn replace<U>(source: &Container<T>, value: U) -> Container<U> {
        Container { value: if source.value.is_some() { Some(value) } else { None } }
    }
}

fn check_local_enum() {
    let mut inferred = Container::new();
    {
        #[derive(Clone, Copy)]
        enum LocalEnum {
            Payload(u32),
            Unit,
        }

        let mut values: Vec<LocalEnum> = Vec::new();
        values.push(LocalEnum::Payload(41u32));
        values.push(LocalEnum::Unit);
        assert!(values.len() == 2usize);
        match values.pop() {
            Some(LocalEnum::Unit) => assert!(values.len() == 1usize),
            _ => assert!(false),
        }
        match values.pop() {
            Some(LocalEnum::Payload(value)) => assert!(value == 41u32),
            _ => assert!(false),
        }
        assert!(values.len() == 0usize);
        assert!(values.pop().is_none());
    }
    inferred.put(42u32);
    assert!(inferred.value.unwrap() == 42u32);
    // The result's argument belongs to the method, not its enclosing impl.
    let changed: Container<u8> = Container::<u32>::replace::<u8>(&inferred, 7u8);
    assert_eq!(changed.value.unwrap(), 7u8);
}

#[repr(u8)]
enum PathCode {
    IntoIter = 1,
    Next,
    Other = 1 << 4,
    Last,
}

impl PathCode {
    fn discriminant(self) -> u16 {
        self as u16
    }
}

const LAST_CODE: u16 = PathCode::Last as u16;

#[repr(i16)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum SignedCode {
    High = 100,
    Low = -12,
    Following,
}

fn check_discriminants() {
    assert_eq!(PathCode::IntoIter as u16, 1u16);
    assert_eq!(PathCode::Next as u16, 2u16);
    assert_eq!(PathCode::Next.discriminant(), 2u16);
    assert_eq!(PathCode::Other as u16, 16u16);
    assert_eq!(LAST_CODE, 17u16);
    assert_eq!(PathCode::Last as u16, LAST_CODE);
    assert_eq!(SignedCode::Following as i64, -11i64);
    assert!(SignedCode::Low < SignedCode::High);
    // Compare variant identities without assuming their numeric representation.
    let first = core::mem::discriminant(&Payload::First(3u32));
    let first_other = core::mem::discriminant(&Payload::First(97u32));
    let second = core::mem::discriminant(&Payload::Second(5u16));
    let second_other = core::mem::discriminant(&Payload::Second(61u16));
    let unit = core::mem::discriminant(&Payload::Unit);
    assert!(first == first_other);
    assert!(second == second_other);
    assert!(first != second);
    assert!(first != unit);
    assert!(second != unit);
}

fn check_projected_iterators() {
    // The same signatures yield owned u32 values and borrowed u16 values.
    let mut range = projected_into_iter(4u32..7u32);
    assert!(projected_next(&mut range).unwrap() == 4u32);
    assert!(projected_next(&mut range).unwrap() == 5u32);
    assert!(projected_next(&mut range).unwrap() == 6u32);
    assert!(projected_next(&mut range).is_none());

    let values = [13u16, 17u16, 19u16];
    let slice: &[u16] = &values;
    let mut borrowed = projected_into_iter(slice);
    assert!(*projected_next(&mut borrowed).unwrap() == 13u16);
    assert!(*projected_next(&mut borrowed).unwrap() == 17u16);
    assert!(*projected_next(&mut borrowed).unwrap() == 19u16);
    assert!(projected_next(&mut borrowed).is_none());
}

fn main() {
    check_local_enum();

    // Resolve a static trait method separately for each concrete implementor.
    assert!(call_assoc::<AddSeven>(8u32) == 15u32);
    assert!(call_assoc::<TimesThree>(8u32) == 24u32);

    // Infer Default's receiver from the annotated destination type.
    let number: u32 = Default::default();
    let flag: bool = Default::default();
    let sentinel: Sentinel = Default::default();
    assert!(number == 0u32);
    assert!(!flag);
    assert!(sentinel.value == 73u32);

    check_discriminants();
    check_projected_iterators();
    assert!(Seed(37u32).produce() == 42u32);

    // Preserve explicit type arguments on payload-free generic variants.
    assert!(empty::<u8>().is_none());
    assert!(empty::<u64>().is_none());
    assert!(None::<u32>.is_none());

    assert!(TAU > 6.28318 && TAU < 6.28319);
    assert!(LOG2_E > 1.44269 && LOG2_E < 1.44270);
    assert!(SQRT_2 > 1.41421 && SQRT_2 < 1.41422);
    assert!(accept_unit(module::Unit) == 89u32);

    // Both arms must work: an alias misread as a binding catches Other too.
    assert!(match_const(E::Var) == 11u32);
    assert!(match_const(E::Other) == 22u32);
    assert!(match_alias(E::Var) == 33u32);
    assert!(match_alias(E::Other) == 44u32);
    assert!(!match_other_alias(E::Var));
    assert!(match_other_alias(E::Other));
}
