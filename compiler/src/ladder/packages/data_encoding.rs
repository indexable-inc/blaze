//! data-encoding = "=2.11.1"
use data_encoding::*;
fn main() {
    let d: Vec<u8> = (0..40).map(|i: u32| (i * 37 + 11) as u8).collect();
    for e in [&BASE64, &BASE64URL_NOPAD, &BASE32, &BASE32HEX_NOPAD, &BASE32_DNSCURVE, &HEXLOWER, &HEXUPPER_PERMISSIVE, &BASE64_MIME, &BASE32_DNSSEC] {
        for n in [0, 1, 2, 3, 4, 5, 39, 40] { let s = e.encode(&d[..n]); print!("{s} {} ", e.decode(s.as_bytes()).unwrap() == d[..n]); }
        println!("{:?}", ["AAA", "A===", "zz==", "@@@@", "AB==", "0g"].map(|s| e.decode(s.as_bytes()).map_err(|x| (x.position, x.kind))));
    }
    let mut s = Specification::new(); s.symbols.push_str("01"); s.bit_order = BitOrder::LeastSignificantFirst; let b = s.encoding().unwrap(); println!("{} {:?}", b.encode(&[1, 0x90]), b.decode(b"10000000"));
    s.symbols.push('1'); println!("{}", s.encoding().unwrap_err());
    println!("{}", HEXLOWER.encode_display(&d[..5]));
}
