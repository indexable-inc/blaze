//! libm = "=0.2.16"
fn main() {
    for x in [0.0f64, -0.0, 0.1, 0.5, 1.0, 1.5, -2.75, 3.7, 10.25, 100.3, 1e-9, 1e6, 1e22, f64::NAN, f64::INFINITY] {
        println!("{x:?}: {:x} {:x} {:x} {:x} {:x}", libm::sin(x).to_bits(), libm::cos(x).to_bits(), libm::atan(x).to_bits(), libm::cbrt(x).to_bits(), libm::tanh(x).to_bits());
        println!("  {:?} {:?} {:?} {:?} {:?}", libm::floor(x), libm::rint(x), libm::trunc(x), libm::frexp(x), libm::modf(x));
        println!("  {:?} {:?} {:?}", libm::fmod(x, 0.3), libm::remainder(x, 0.7), libm::nextafter(x, 2.0));
    }
    for (x, y) in [(2.0f64, 0.5), (1.1, 200.0), (-3.0, 3.0), (-3.0, 0.5), (0.0, -1.0), (1e10, 1e-3)] { println!("{:x} {:x} {:x}", libm::pow(x, y).to_bits(), libm::atan2(x, y).to_bits(), libm::hypot(x, y).to_bits()); }
    for x in [0.3f32, 1.7, -4.2, 77.7, 1e20] { println!("{:x} {:x} {:x} {:x} {:x}", libm::sinf(x).to_bits(), libm::expf(x).to_bits(), libm::log2f(x.abs()).to_bits(), libm::erff(x).to_bits(), libm::tgammaf(x).to_bits()); }
    println!("{:x} {:x} {:?} {:x}", libm::exp(1.0).to_bits(), libm::log(10.0).to_bits(), libm::lgamma_r(-2.5), libm::j0(2.5).to_bits());
    println!("{:x} {:x} {:x}", libm::fma(1e16, 1.0000000001, -1e16).to_bits(), libm::scalbn(1.5, -1074).to_bits(), libm::ldexp(0.75, 1024).to_bits());
}
