//! nu-ansi-term = "=0.50.3"
use nu_ansi_term::{AnsiStrings, Color::*, Style, Gradient, Rgb};
fn main() { println!("{} {}", Red.paint("a"), Blue.bold().on(Yellow).paint("b")); println!("{}", AnsiStrings(&[Green.paint("x"), Green.bold().paint("y"), Style::new().paint("z"), Fixed(9).underline().paint("w")])); println!("{:?} {}", Red.bold().infix(Red.normal()).to_string(), Gradient::new(Rgb::new(0, 0, 0), Rgb::new(255, 128, 0)).build("ramp", nu_ansi_term::TargetGround::Foreground)); println!("{:?}", Style::new().italic().fg(Cyan)); }
