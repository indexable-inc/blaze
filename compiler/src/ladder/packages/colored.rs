//! colored = "=3.1.1"
use colored::*;
fn main() { colored::control::set_override(true); println!("{} {} {}", "a".red().bold(), "b".on_blue().truecolor(1, 2, 3), "c".bright_green().underline().dimmed()); println!("{:>6}|{}|{:?}", "d".yellow(), format!("x {} y", "in".blue()).red(), "e".color("purple").fgcolor()); println!("{:?} {:?}", "blue".parse::<Color>(), "nope".parse::<Color>()); colored::control::set_override(false); println!("{} {}", "f".red(), "g".custom_color((1, 2, 3)).clear()); }
