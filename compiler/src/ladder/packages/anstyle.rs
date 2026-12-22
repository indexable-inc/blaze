//! anstyle = "=1.0.15"
//! anstyle-parse = "=1.0.1"
use anstyle::*;
#[derive(Default)]
struct Log(String);
impl anstyle_parse::Perform for Log {
    fn print(&mut self, c: char) { self.0.push(c); }
    fn execute(&mut self, b: u8) { self.0 += &format!("<{b}>"); }
    fn csi_dispatch(&mut self, p: &anstyle_parse::Params, i: &[u8], x: bool, a: u8) { self.0 += &format!("[{:?} {i:?} {x} {}]", p.iter().map(<[u16]>::to_vec).collect::<Vec<_>>(), a as char); }
    fn osc_dispatch(&mut self, p: &[&[u8]], b: bool) { self.0 += &format!("(osc {} {b})", p.iter().map(|x| String::from_utf8_lossy(x).into_owned()).collect::<Vec<_>>().join("|")); }
    fn esc_dispatch(&mut self, i: &[u8], x: bool, b: u8) { self.0 += &format!("(esc {i:?} {x} {})", b as char); }
}
fn main() {
    let s = Style::new().bold().underline().fg_color(Some(AnsiColor::Red.into())).bg_color(Some(Ansi256Color(200).into()));
    println!("{:?} {:?}", format!("{s}x{s:#}"), format!("{}", s.render_reset())); println!("{:?} {:?}", format!("{}", RgbColor(1, 20, 255).on(AnsiColor::BrightBlue)), format!("{:#}", Style::new()));
    println!("{s:?} {:?} {}", s.get_effects() | Effects::ITALIC, s.effects(Effects::DIMMED).is_plain()); println!("{:?} {:?}", Effects::BOLD.insert(Effects::BLINK).iter().collect::<Vec<_>>(), Ansi256Color(9).into_ansi()); println!("{:?}", AnsiColor::BrightCyan.bright(false));
    let mut l = Log::default(); let mut p = anstyle_parse::Parser::<anstyle_parse::Utf8Parser>::new();
    for b in "a\x1b[1;31mé日\x1b[0m\r\n\x1b[?25l\x1b[38:2:1:2:3m\x1b]0;title;x\x07\x1b(B\x1b[;5H\x1b[99999999m☃".bytes().chain([0xff, b'z']) { p.advance(&mut l, b); } println!("{}", l.0);
}
