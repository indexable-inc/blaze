//! termcolor = "=1.4.1"
use std::io::Write;
use termcolor::{Ansi, Buffer, Color, ColorSpec, HyperlinkSpec, WriteColor};
fn main() { let mut b = Buffer::ansi(); b.set_color(ColorSpec::new().set_fg(Some(Color::Red)).set_bold(true).set_bg(Some(Color::Ansi256(9)))).unwrap(); write!(b, "x").unwrap(); b.reset().unwrap(); println!("{:?}", String::from_utf8_lossy(b.as_slice())); let mut a = Ansi::new(vec![]); a.set_color(ColorSpec::new().set_fg(Some(Color::Rgb(1, 2, 255))).set_intense(true).set_underline(true)).unwrap(); a.set_hyperlink(&HyperlinkSpec::open(b"http://x")).unwrap(); println!("{:?} {:?} {:?}", String::from_utf8_lossy(a.get_ref()), "0x7f,3,4".parse::<Color>(), "blurple".parse::<Color>().map_err(|e| e.to_string())); }
