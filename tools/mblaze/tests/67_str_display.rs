struct Message { text: &'static str }
impl core::fmt::Display for Message {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(self.text, f)
    }
}
fn main() {
    check_fmt();
    let msg = Message { text: "bad command" };
    let output = format!("cli error: {msg}");
    assert_eq!(output.as_str(), "cli error: bad command");
}

fn check_fmt() {
    use core::fmt;
    let n = 42u32;
    let value = fmt::from_fn(|f| {
        f.write_str("n=")?;
        write!(f, "{}", n)?;
        Ok(())
    });
    assert_eq!(format!("{} {:?}", value, value).as_str(), "n=42 n=42");
}
