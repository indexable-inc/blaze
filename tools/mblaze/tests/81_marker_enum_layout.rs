use core::any::TypeId;
use core::marker::PhantomData;
use core::mem::size_of;

#[repr(C)]
enum TagOnly {
    Empty,
    Marker(PhantomData<u8>),
}

#[repr(C)]
enum Mixed {
    Empty,
    Only(PhantomData<u8>),
    Data(u64, PhantomData<u8>),
    Named { marker: PhantomData<u8>, value: u64 },
}

const MARKER: TagOnly = TagOnly::Marker(PhantomData);
const DATA: Mixed = Mixed::Data(12, PhantomData);

fn marker(effects: &mut u32) -> PhantomData<u8> {
    *effects += 1;
    PhantomData
}

fn main() {
    assert_eq!(size_of::<TagOnly>(), 4);
    assert_eq!(size_of::<Mixed>(), 16);
    let tag = TypeId::of::<TagOnly>();
    assert_eq!(tag.field(1, 0).offset(), 4);
    let shape = TypeId::of::<Mixed>();
    assert_eq!(shape.field(1, 0).offset(), 8);
    assert_eq!(shape.field(2, 0).offset(), 8);
    assert_eq!(shape.field(2, 1).offset(), 16);
    assert_eq!(shape.field(3, 0).offset(), 8);
    assert_eq!(shape.field(3, 1).offset(), 8);
    assert!(matches!(MARKER, TagOnly::Marker(_)));
    assert!(matches!(DATA, Mixed::Data(12, _)));
    let mut effects = 0u32;
    let v = Mixed::Named { marker: marker(&mut effects), value: 15 };
    assert_eq!(effects, 1);
    let value = match v {
        Mixed::Named { marker: token, value } => {
            let _marker = token;
            value
        }
        _ => 0,
    };
    assert_eq!(value, 15);
    let w = TagOnly::Marker(marker(&mut effects));
    assert_eq!(effects, 2);
    match w {
        TagOnly::Marker(token) => { let _marker = token; }
        _ => panic!("missing marker tag"),
    }
}