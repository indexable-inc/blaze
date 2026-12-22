//! colorchoice = "=1.0.6"
use colorchoice::ColorChoice;
fn main() { println!("{:?}", ColorChoice::global()); for c in [ColorChoice::Never, ColorChoice::AlwaysAnsi, ColorChoice::Always, ColorChoice::Auto] { c.write_global(); println!("{:?}", ColorChoice::global()) } }
