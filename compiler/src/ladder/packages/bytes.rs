//! bytes = "=1.12.2"
use bytes::{Buf, BufMut, Bytes, BytesMut};
static FIXED: Bytes = Bytes::from_static(b"static text");
fn main() {
    let mut b = BytesMut::with_capacity(4);
    b.put_u8(1); b.put_u16(0x0203); b.put_u32_le(0x07060504); b.put_f64(1.5); b.put_slice(b"tail\n\"\xff"); b.put_bytes(b'z', 3);
    println!("{} {b:?}", b.len());
    let head = b.split_to(7);
    let mut rest = b.freeze();
    let copy = rest.clone();
    println!("{:?} {} {:?}", head, rest.get_f64(), rest);
    println!("{:?} {:?} {}", copy.slice(8..12), copy.slice_ref(&copy[2..5]), copy.is_unique());
    drop((rest, head));
    println!("{} {}", copy.is_unique(), copy.slice(..8) == 1.5f64.to_be_bytes()[..]);
    let mut again = copy.try_into_mut().unwrap();
    again.extend_from_slice(&[b'!'; 100]);
    again.truncate(20);
    println!("{again:?} {}", again.len());
    let mut two = (&b"hello "[..]).chain(FIXED.clone());
    println!("{} {:?}", two.remaining(), two.copy_to_bytes(9));
    println!("{:?} {:x} {:X}", two.chunk(), FIXED.slice(..4), Bytes::from(vec![171u8, 205]));
    println!("{:?} {:?}", (&[1u8, 2][..]).try_get_u32(), Bytes::from(String::from("né")));
    let mut parts = BytesMut::from(&b"one two three"[..]);
    let tail = parts.split_off(8);
    parts.unsplit(tail);
    println!("{parts:?} {}", parts.iter().map(|b| *b as u32).sum::<u32>());
    let lost = std::panic::catch_unwind(|| FIXED.slice(5..40)).unwrap_err();
    println!("{:?}", lost.downcast_ref::<String>());
}
