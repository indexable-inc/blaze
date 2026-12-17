type Coord = (i64, i64);
type Maybe<T> = Option<T>;

static SCALE: i64 = 10;
static mut HITS: i64 = 0;

fn make_coord(x: i64, y: i64) -> Coord {
    (x * SCALE, y * SCALE)
}

fn non_zero(x: i64) -> Maybe<i64> {
    if x == 0 {
        None
    } else {
        Some(x)
    }
}

fn opt_chain(a: i64, b: i64) -> Maybe<i64> {
    let x: i64 = non_zero(a)?;
    let y: i64 = non_zero(b)?;
    Some(x + y)
}

fn checked_sub(a: i64, b: i64) -> Result<i64, i64> {
    if b > a {
        Err(-99)
    } else {
        Ok(a - b)
    }
}

fn res_chain(a: i64, b: i64, c: i64) -> Result<i64, i64> {
    let ab: i64 = checked_sub(a, b)?;
    let abc: i64 = checked_sub(ab, c)?;
    Ok(abc)
}

struct NarrowError;

impl From<core::num::TryFromIntError> for NarrowError {
    fn from(_: core::num::TryFromIntError) -> Self { NarrowError }
}

fn convert_error<E: From<NarrowError>>(err: NarrowError) -> E {
    E::from(err)
}

fn narrow_result(value: usize) -> Result<u8, NarrowError> {
    Ok(u8::try_from(value)?)
}

fn narrow<T>(value: impl TryInto<T>) -> Option<T> {
    let Ok(byte) = value.try_into() else { return None };
    Some(byte)
}

fn indexed(bytes: &[u8], key: i32) -> Option<u8> {
    if let Ok(i) = key.try_into() {
        if let Some(byte) = bytes.get(i) {
            return Some(*byte);
        }
    }
    None
}

fn decode(bytes: &[u8]) -> Option<u16> {
    let field = bytes.try_into().ok()?;
    Some(u16::from_le_bytes(field))
}

const PREFIX_LEN: usize = 2;

fn prefix(bytes: &[u8]) -> Option<&[u8; 2]> {
    match bytes.try_into() {
        Ok(array) => Some(array),
        Err(_) => None,
    }
}

struct ItemId(u32);

trait Construct {
    const NEW: fn(u32) -> Self;
}

impl Construct for ItemId {
    const NEW: fn(u32) -> Self = ItemId;
}

fn construct<T: Construct>(index: u32) -> Option<T> {
    Some((T::NEW)(index))
}

struct Entry { value: u32 }

fn destructure<T: Into<Entry>>(input: T) -> u32 {
    let Entry { value } = input.into();
    value
}

fn check_index(index: u32) -> Result<u8, NarrowError> {
    u8::try_from(index).map_err(|err: core::num::TryFromIntError| err.into())
}

fn main() {
    let item = construct::<ItemId>(13);
    assert_eq!(item.map(|id| id.0), Some(13u32));
    assert_eq!(destructure(Entry { value: 42u32 }), 42u32);
    assert_eq!(check_index(300).is_err(), true);
    assert_eq!(narrow::<u8>(255usize), Some(255u8));
    assert_eq!(narrow::<u8>(256usize), None);
    assert_eq!(narrow::<i8>(-128i16), Some(-128i8));
    assert_eq!(narrow::<i8>(-129i16), None);
    assert_eq!(narrow::<i16>(32768u32), None);
    assert_eq!(narrow::<i16>(-1i128), Some(-1i16));
    let _identity = convert_error::<NarrowError>(NarrowError);
    assert_eq!(narrow_result(256usize).is_err(), true);
    let data = [1u8, 2u8];
    assert_eq!(indexed(&data, 1), Some(2u8));
    assert_eq!(indexed(&data, -1), None);
    assert_eq!(decode(&data), Some(513u16));
    assert_eq!(decode(&data[..1]), None);
    assert_eq!(prefix(&data).is_some(), true);
    assert_eq!(prefix(&data[..1]).is_none(), true);
    assert_eq!(<&[u8; PREFIX_LEN]>::try_from(&data[..]).is_ok(), true);
    assert_eq!(<&[u8; PREFIX_LEN]>::try_from(&data[..0]).is_err(), true);
    let widened = data.map(u32::from);
    assert_eq!(widened[1], 2u32);
    let c: Coord = make_coord(3, 4);
    let (cx, cy) = c;
    let t_sum: i64 = c.0 + c.1 + cx + cy;

    let mut alloc: MbBumpAlloc = MbBumpAlloc::new();
    let buf: &mut [u64] = alloc.alloc_u64(3);
    let p: *mut u64 = buf.as_mut_ptr();
    let null_p: *const u64 = 0 as *const u64;
    let ptr_val: u64 = unsafe {
        HITS += 1;
        p.write(11u64);
        p.add(1).write(22u64);
        p.add(2).write(33u64);
        let q: *const u64 = p as *const u64;
        let addr: usize = q as usize;
        let roundtrip: *const u64 = addr as *const u64;
        *roundtrip + roundtrip.add(1).read() + roundtrip.add(2).read()
    };
    let is_n: bool = null_p.is_null();
    alloc.free();

    let o_ok: i64 = match opt_chain(5, 7) { Some(v) => v, None => -1 };
    let o_no: i64 = match opt_chain(5, 0) { Some(v) => v, None => -1 };
    let r_ok: i64 = match res_chain(20, 5, 3) { Ok(v) => v, Err(e) => e };
    let r_er: i64 = match res_chain(20, 25, 3) { Ok(v) => v, Err(e) => e };

    println!("tup = {}, ptr = ({}, {}, {}), q = ({}, {}, {}, {})",
             t_sum, ptr_val, is_n, HITS, o_ok, o_no, r_ok, r_er);
}
