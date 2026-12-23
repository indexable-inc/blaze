//! AppKit `NSEvent` mapping to `blaze-vt`'s [`KeyEvent`]: physical macOS virtual key code,
//! modifiers, and composed UTF-8 text.

use blaze_vt::input::key::{Action, Key, KeyEvent, Mods};
use blaze_objc::{Id, Owned, Bool, NO, msg0, sel};

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Point {
    pub x: f64,
    pub y: f64,
}

#[derive(Clone, Copy)]
pub struct Modifiers(usize);

impl Modifiers {
    pub const CAPS_LOCK: usize = 1 << 16;
    pub const SHIFT: usize = 1 << 17;
    pub const CONTROL: usize = 1 << 18;
    pub const OPTION: usize = 1 << 19;
    pub const COMMAND: usize = 1 << 20;

    pub fn contains(self, mask: usize) -> bool {
        self.0 & mask == mask
    }
}

pub struct Event(Owned);

impl Event {
    pub const LEFT_MOUSE_DOWN: usize = 1;
    pub const LEFT_MOUSE_UP: usize = 2;
    pub const MOUSE_MOVED: usize = 5;
    pub const LEFT_MOUSE_DRAGGED: usize = 6;
    pub const MOUSE_EXITED: usize = 9;
    pub const KEY_DOWN: usize = 10;
    pub const SCROLL_WHEEL: usize = 22;

    /// # Safety
    /// The object must be a live NSEvent from the AppKit event queue.
    pub unsafe fn from_native(object: Owned) -> Self {
        Self(object)
    }

    pub fn as_ptr(&self) -> Id {
        self.0.as_ptr()
    }

    // AppKit getters on a retained NSEvent. Key-only messages are sent by the key branch.
    pub fn kind(&self) -> usize {
        unsafe { msg0::<usize>(self.as_ptr(), sel(c"type")) }
    }

    pub fn modifiers(&self) -> Modifiers {
        Modifiers(unsafe { msg0::<usize>(self.as_ptr(), sel(c"modifierFlags")) })
    }

    pub fn key_code(&self) -> u16 {
        unsafe { msg0::<u16>(self.as_ptr(), sel(c"keyCode")) }
    }

    pub fn is_repeat(&self) -> bool {
        (unsafe { msg0::<Bool>(self.as_ptr(), sel(c"isARepeat")) }) != NO
    }

    pub fn location(&self) -> Point {
        unsafe { msg0::<Point>(self.as_ptr(), sel(c"locationInWindow")) }
    }

    pub fn window_number(&self) -> isize {
        unsafe { msg0::<isize>(self.as_ptr(), sel(c"windowNumber")) }
    }

    pub fn click_count(&self) -> isize {
        unsafe { msg0::<isize>(self.as_ptr(), sel(c"clickCount")) }
    }

    pub fn precise_scroll(&self) -> bool {
        (unsafe { msg0::<Bool>(self.as_ptr(), sel(c"hasPreciseScrollingDeltas")) }) != NO
    }

    pub fn scroll_x(&self) -> f64 {
        unsafe { msg0::<f64>(self.as_ptr(), sel(c"scrollingDeltaX")) }
    }

    pub fn scroll_y(&self) -> f64 {
        unsafe { msg0::<f64>(self.as_ptr(), sel(c"scrollingDeltaY")) }
    }

    pub fn characters(&self) -> Option<String> {
        let text = unsafe { msg0::<Id>(self.as_ptr(), sel(c"characters")) };
        unsafe { blaze_objc::utf8(text) }.map(String::from)
    }

    pub fn unmodified(&self) -> Option<String> {
        let text = unsafe { msg0::<Id>(self.as_ptr(), sel(c"charactersIgnoringModifiers")) };
        unsafe { blaze_objc::utf8(text) }.map(String::from)
    }
}

pub fn key_of(code: u16) -> Key {
    use Key as K;
    match code {
        0x00 => K::KeyA,
        0x01 => K::KeyS,
        0x02 => K::KeyD,
        0x03 => K::KeyF,
        0x04 => K::KeyH,
        0x05 => K::KeyG,
        0x06 => K::KeyZ,
        0x07 => K::KeyX,
        0x08 => K::KeyC,
        0x09 => K::KeyV,
        0x0B => K::KeyB,
        0x0C => K::KeyQ,
        0x0D => K::KeyW,
        0x0E => K::KeyE,
        0x0F => K::KeyR,
        0x10 => K::KeyY,
        0x11 => K::KeyT,
        0x12 => K::Digit1,
        0x13 => K::Digit2,
        0x14 => K::Digit3,
        0x15 => K::Digit4,
        0x16 => K::Digit6,
        0x17 => K::Digit5,
        0x18 => K::Equal,
        0x19 => K::Digit9,
        0x1A => K::Digit7,
        0x1B => K::Minus,
        0x1C => K::Digit8,
        0x1D => K::Digit0,
        0x1E => K::BracketRight,
        0x1F => K::KeyO,
        0x20 => K::KeyU,
        0x21 => K::BracketLeft,
        0x22 => K::KeyI,
        0x23 => K::KeyP,
        0x24 => K::Enter,
        0x25 => K::KeyL,
        0x26 => K::KeyJ,
        0x27 => K::Quote,
        0x28 => K::KeyK,
        0x29 => K::Semicolon,
        0x2A => K::Backslash,
        0x2B => K::Comma,
        0x2C => K::Slash,
        0x2D => K::KeyN,
        0x2E => K::KeyM,
        0x2F => K::Period,
        0x30 => K::Tab,
        0x31 => K::Space,
        0x32 => K::Backquote,
        0x33 => K::Backspace,
        0x35 => K::Escape,
        0x4C => K::NumpadEnter,
        0x60 => K::F5,
        0x61 => K::F6,
        0x62 => K::F7,
        0x63 => K::F3,
        0x64 => K::F8,
        0x65 => K::F9,
        0x67 => K::F11,
        0x6D => K::F10,
        0x6F => K::F12,
        0x73 => K::Home,
        0x74 => K::PageUp,
        0x75 => K::Delete,
        0x76 => K::F4,
        0x77 => K::End,
        0x78 => K::F2,
        0x79 => K::PageDown,
        0x7A => K::F1,
        0x7B => K::ArrowLeft,
        0x7C => K::ArrowRight,
        0x7D => K::ArrowDown,
        0x7E => K::ArrowUp,
        _ => K::Unidentified,
    }
}

pub fn mods_of(flags: Modifiers) -> Mods {
    let mut m = Mods::NONE;
    if flags.contains(Modifiers::SHIFT) {
        m = m | Mods::SHIFT;
    }
    if flags.contains(Modifiers::CONTROL) {
        m = m | Mods::CTRL;
    }
    if flags.contains(Modifiers::OPTION) {
        m = m | Mods::ALT;
    }
    if flags.contains(Modifiers::COMMAND) {
        m = m | Mods::SUPER;
    }
    if flags.contains(Modifiers::CAPS_LOCK) {
        m = m | Mods::CAPS_LOCK;
    }
    m
}

#[test]
fn appkit_flags_keep_chords_and_ignore_device_bits() {
    let flags = Modifiers((1 << 17) | (1 << 20) | 1);
    assert!(flags.contains(Modifiers::SHIFT | Modifiers::COMMAND));
    assert!(!flags.contains(Modifiers::SHIFT | Modifiers::OPTION));
    assert!(mods_of(flags) == Mods::SHIFT | Mods::SUPER);
}

/// Composed printable text carried by `ev` (empty for control characters and AppKit private-use
/// function keys).
pub fn text_of(ev: &Event) -> String {
    let s = ev.characters().unwrap_or_default();
    if s.chars()
        .any(|c| c < ' ' || c == '\u{7f}' || ('\u{F700}'..='\u{F8FF}').contains(&c))
    {
        return String::new();
    }
    s
}

pub fn unshifted_of(ev: &Event) -> Option<char> {
    let s = ev.unmodified()?;
    let c = s.chars().next()?;
    if c < ' ' || ('\u{F700}'..='\u{F8FF}').contains(&c) {
        None
    } else {
        Some(c.to_ascii_lowercase())
    }
}

pub fn event<'a>(ev: &Event, text: &'a str) -> KeyEvent<'a> {
    let mods = mods_of(ev.modifiers());
    let mut consumed = Mods::NONE;
    if !text.is_empty() {
        for m in [Mods::SHIFT, Mods::ALT] {
            if mods.contains(m) {
                consumed = consumed | m;
            }
        }
    }
    KeyEvent {
        action: if ev.is_repeat() { Action::Repeat } else { Action::Press },
        key: key_of(ev.key_code()),
        mods,
        consumed_mods: consumed,
        composing: false,
        utf8: text.as_bytes(),
        unshifted_codepoint: unshifted_of(ev),
    }
}
