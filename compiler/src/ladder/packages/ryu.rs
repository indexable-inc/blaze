//! ryu = "=1.0.20"
fn main() {
    let mut buffer = ryu::Buffer::new();
    for x in [0.0f64, -0.0, 1.0, 0.1, 0.3, 1.0 / 3.0, 1e21, 1e-7, 123456789.125, f64::MAX, f64::MIN_POSITIVE, 5e-324, f64::NAN, f64::NEG_INFINITY] {
        println!("{}", buffer.format(x));
    }
    for x in [0.1f32, 16777216.0, 3.4028235e38, 1.0e-45, 2.5] {
        println!("{}", buffer.format(x));
    }
    let mut x = 1.5f64;
    for i in 0..300 {
        x = x * 1.7 + i as f64 / 7.0;
        let text = buffer.format_finite(x);
        assert_eq!(text.parse::<f64>().unwrap().to_bits(), x.to_bits());
        if i % 50 == 0 { println!("{text}"); }
    }
}
