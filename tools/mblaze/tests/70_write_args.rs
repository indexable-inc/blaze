use core::cell::RefCell;
use core::fmt::Write;

#[derive(Debug)]
enum Edition { E2024 }

struct Writer { text: String }

impl Write for Writer {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        self.text.push_str(text);
        Ok(())
    }
}

struct Message;
impl core::fmt::Display for Message {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "ok")
    }
}

impl Writer {
    fn show(&mut self, message: &dyn core::fmt::Display) {
        write!(self, " {message}").unwrap();
    }
}

fn extra(out: &mut dyn Write) {
    let bytes = [1u8, 255u8];
    write!(out, "{:#04x} {:02x?} {:.1}", 10u32, bytes, 1.25f64).unwrap();
    write!(out, concat!(" ", "{:02x?}"), Some(5u8)).unwrap();
    write!(out, " {:02x?} {:02x?}", &bytes[..1], bytes[1]).unwrap();
}

fn guarded_extra(out: &mut dyn Write) {
    let cell = RefCell::new(out);
    // Reborrowing a trait object must evaluate the guard factory exactly once.
    extra(&mut **cell.borrow_mut());
}

fn debug_pointer(value: &dyn core::fmt::Debug) {
    assert_eq!(format!("{value:?}").as_str(), "0x2a");
    let padded = format!("{value:#?}");
    assert_eq!(padded.len(), 2 + 2 * core::mem::size_of::<usize>());
    assert!(padded.as_str().starts_with("0x00"));
    assert!(padded.as_str().ends_with("2a"));
}

fn main() {
    let pointer = 42usize as *const ();
    debug_pointer(&pointer);
    assert_eq!(format!("{pointer:?}").as_str(), "0x2a");
    let mut out = Writer { text: String::new() };
    let pos = 1usize;
    let kind = "bin";
    writeln!(out, "closure {} {:?}", 1usize, Edition::E2024).unwrap();
    write!(out, "[{pos:>3}] u{:03} {kind:<6} {:<2} {:04}", 7u32, "é", -2i32).unwrap();
    writeln!(out).unwrap();
    guarded_extra(&mut out);
    let bad = [0xffu8];
    let err = core::str::from_utf8(&bad).err().unwrap();
    let mut text = String::new();
    write!(text, "{err:?} {}", '\n'.escape_debug()).unwrap();
    assert_eq!(text.as_str(), "Utf8Error { valid_up_to: 0, error_len: Some(1) } \\n");
    let invalid = [b'a', 0xe2, 0x82, b'b'];
    let invalid = core::str::from_utf8(&invalid).err().unwrap();
    let truncated = [b'a', 0xe2, 0x82];
    let truncated = core::str::from_utf8(&truncated).err().unwrap();
    assert_eq!(format!("{invalid}").as_str(), "invalid utf-8 sequence of 2 bytes from index 1");
    let mut errors = Writer { text: String::new() };
    errors.show(&truncated);
    assert_eq!(errors.text.as_str(), " incomplete utf-8 byte sequence from index 1");
    let message = &Message;
    out.show(message);
    assert_eq!(out.text.as_str(), "closure 1 E2024\n[  1] u007 bin    é  -002\n0x0a [01, ff] 1.2 Some(05) [01] ff ok");
}
