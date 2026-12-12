struct Message { text: &'static str }
impl core::fmt::Display for Message {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(self.text, f)
    }
}
fn main() {
    let msg = Message { text: "bad command" };
    let output = format!("cli error: {msg}");
    assert_eq!(output.as_str(), "cli error: bad command");
}
