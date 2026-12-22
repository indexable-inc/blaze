//! base16ct = { version = "=1.0.0", features = ["alloc"] }
fn main() { let d = [0u8, 1, 0x7f, 0x80, 0xab, 0xff]; let s = base16ct::lower::encode_string(&d); println!("{s} {}", base16ct::upper::encode_string(&d)); println!("{:?} {:?} {:?}", base16ct::mixed::decode_vec("aBcD"), base16ct::lower::decode_vec("AB"), base16ct::mixed::decode_vec("abc")); println!("{:x}", base16ct::HexDisplay(&d)); }
