//! base64 = "=0.22.1"
use base64::prelude::*;
fn main() {
    for text in ["", "f", "fo", "foo", "foob", "fooba", "foobar"] {
        let code = BASE64_STANDARD.encode(text);
        println!("{code} {} {:?}", BASE64_STANDARD_NO_PAD.encode(text), BASE64_STANDARD.decode(&code).map(String::from_utf8));
    }
    let bytes: Vec<u8> = (0..=255).collect();
    let code = BASE64_URL_SAFE.encode(&bytes);
    println!("{code}");
    assert_eq!(BASE64_URL_SAFE.decode(&code).unwrap(), bytes);
    for bad in ["Zg=", "Zh==", "Z*==", "Zg==="] { let e = BASE64_STANDARD.decode(bad).unwrap_err(); println!("{e} / {e:?}"); }
    let mut out = [0u8; 8];
    println!("{:?} {:?} {out:?}", BASE64_STANDARD.encode_slice(b"abc", &mut out), BASE64_STANDARD.encode_slice(b"abcdefghi", &mut [0u8; 8]));
}
