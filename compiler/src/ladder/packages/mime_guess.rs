//! mime_guess = "=2.0.5"
fn main() { for p in ["a.txt", "b.JSON", "c.tar.gz", "d", "e.wasm", "f.unknownx", ".html"] { let g = mime_guess::from_path(p); println!("{p} {:?} {} {}", g.first(), g.first_or_octet_stream(), g.count()); } println!("{:?} {:?}", mime_guess::get_mime_extensions_str("image/jpeg"), mime_guess::from_ext("js").first_raw()); }
