//! yansi = "=1.0.1"
use yansi::{Color, Paint, Style, Condition};
fn main() { println!("{} {} {:?}", "x".red().bold(), "y".rgb(1, 2, 3).on_blue().underline(), "z".green()); static S: Style = Color::Yellow.bold().italic().on_fixed(77); println!("{} {}", 1.5.paint(S), format!("{} b", "a".red()).blue().wrap()); println!("{}", "off".red().whenever(Condition::NEVER)); println!("{:>5}|{:<6}|{}", "a".cyan(), "b".magenta().invert(), S.prefix()); yansi::disable(); println!("{}", "x".red()); }
