//! uuid = "=1.29.3"
use uuid::*;
fn main() {
    let u = uuid!("67e55044-10b1-426f-9247-bb680e5fe0c8"); println!("{u} {u:?} {:X} {} {} {}", u.simple(), u.urn(), u.braced(), u.as_u128()); println!("{:?} {:?} {:?} {:?}", u.get_version(), u.get_variant(), u.as_fields(), u.as_u64_pair()); println!("{}", Uuid::from_bytes_le(*u.as_bytes()));
    for s in ["", "{67e55044-10b1-426f-9247-bb680e5fe0c8}", "67e5504410b1426f9247bb680e5fe0c8", "67e5504410b1426f9247bb680e5fe0cg", "67e55044-10b1-426f-9247-bb680e5fe0", "urn:uuid:67e55044-10b1-426f-9247-bb680e5fe0c8", "67e55044-10b1-426f9-247-bb680e5fe0c8", "é"] { println!("{:?}", Uuid::parse_str(s).map_err(|e| e.to_string())); } println!("{} {} {}", Uuid::nil(), Uuid::max(), Uuid::nil() < u);
    println!("{:?}", Builder::from_random_bytes([255; 16]).into_uuid());
}
