//! const-oid = "=0.10.3"
use const_oid::ObjectIdentifier as Oid;
const RSA: Oid = Oid::new_unwrap("1.2.840.113549.1.1.1");
fn main() {
    println!("{RSA} {RSA:?} {:?} {:?} {:?}", RSA.as_bytes(), RSA.parent(), RSA.push_arc(4294967295).map(|o| o.to_string()));
    for s in ["2.999.3", "0.39", "3.1", "1.40.2", "1", "", "1.2.x", "2.16.840.1.101.3.4.2.42", "1..2", "1.2.4294967296", "1.2."] { println!("{s} {:?}", Oid::new(s).map(|o| (o.to_string(), o.as_bytes().to_vec()))); }
    println!("{:?} {:?} {}", Oid::from_bytes(&[42, 134, 72]), Oid::from_bytes(&[0x86]), RSA > Oid::from_arcs([1, 2, 3]).unwrap()); println!("{:?}", RSA.arcs().collect::<Vec<_>>());
}
