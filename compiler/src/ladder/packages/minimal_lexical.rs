//! minimal-lexical = "=0.2.1"
fn split(s: &str) -> (&[u8], &[u8], i32) { let (m, e) = s.split_once('e').unwrap_or((s, "0")); let (i, f) = m.split_once('.').unwrap_or((m, "")); (i.trim_start_matches('0').as_bytes(), f.trim_end_matches('0').as_bytes(), e.parse().unwrap()) }
fn main() {
    for s in ["0", "1", "0.1", "1.7976931348623157e308", "1.7976931348623159e308", "4.9406564584124654e-324", "2.4703282292062327e-324", "2.2250738585072011e-308", "9007199254740993", "123456789012345678901234567890", "3.4028235677973366e38", "1.1754943157898259e-38", "8.41e21", "9.5367431640625e-7", "6929495644600919.5", "0.000000000000000000000000000000000000011754943508222875079687365372222456778186655567720875215087517062784172594547271728515625"] {
        let (i, f, e) = split(s); let d: f64 = minimal_lexical::parse_float(i.iter(), f.iter(), e); let x: f32 = minimal_lexical::parse_float(i.iter(), f.iter(), e);
        println!("{s} {d:?} {:x} {} {x:?} {}", d.to_bits(), d == s.parse::<f64>().unwrap(), x == s.parse::<f32>().unwrap());
    }
}
