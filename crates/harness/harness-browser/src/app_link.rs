//! The app's link: every [`AppUp`] from the Mach service, on the main queue (CEF's UI thread). State changes go through
//! host.rs; CEF calls are made here, after the host has let go.
//!
//! Errors are typed ([`LinkError`]); their text is made once, for the app's `Error` message.
use blaze_text::{Put, Show, Writes};
use cef::*;
use harness_mach::{Error, Msg};
use harness_proto::browser::{AppDown, AppUp, Ime, Nav, Pointer, PointerKind};
use harness_proto::{SCHEMA, cbor};

use crate::disk::DiskError;
use crate::extensions::ListError;
use crate::host::{self, Al, HostError, OpenSpec, Text, WaiterSpec};
use crate::keys::{self, UnknownKey};

/// The size of an extension's action popup view, in points (Chrome's popups are at most 800 by 600 and size to their
/// content; an off-screen view has one size, so it opens at this and the app floats it).
pub const ACTION_POPUP_SIZE: [u32; 2] = [400, 600];
/// Maximum combined UTF-8 bytes in a single key event's `chars` and `unmod` fields.
const MAX_KEY_BYTES: usize = 4096;
/// Maximum UTF-8 bytes in a single IME composition or commit text.
const MAX_IME_BYTES: usize = 64 * 1024;

/// What an app request was refused for, naming the view, the url or the extension.
pub enum LinkError {
    Host(HostError),
    NotRunning,
    Key { view: u64, error: UnknownKey },
    KeyTooLong { view: u64, bytes: usize },
    InvalidUrl { view: u64 },
    InvalidIme { view: u64 },
    NoFrame { view: u64, url: Text },
    CloseNone { view: u64 },
    /// manage.rs's words (its error borrows the request's url).
    Manage { shown: Text },
    Extensions(ListError<Al, DiskError>),
    ActionNoView { extension: Text, view: u64 },
    NoExtension { extension: Text, view: u64 },
    Disabled { name: Text, extension: Text },
    NoPopup { name: Text, extension: Text },
    Button { view: u64, button: u8 },
}

impl From<HostError> for LinkError {
    fn from(e: HostError) -> Self {
        Self::Host(e)
    }
}

impl Show for LinkError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Host(e) => out.show(e),
            Self::NotRunning => out.str("the host is not running"),
            Self::Key { view, error } => out.str("view ").int(*view).str(": ").show(error),
            Self::KeyTooLong { view, bytes } => out
                .str("view ")
                .int(*view)
                .str(": key event text of ")
                .int(*bytes)
                .str(" bytes exceeds the ")
                .int(MAX_KEY_BYTES)
                .str("-byte limit"),
            Self::InvalidUrl { view } => out.str("view ").int(*view).str(": navigation URL is oversized or contains a NUL byte"),
            Self::InvalidIme { view } => out.str("view ").int(*view).str(": IME text or UTF-16 selection/replacement range is invalid"),
            Self::NoFrame { view, url } => out.str("view ").int(*view).str(" has no main frame to load ").str(url).str(" in"),
            Self::CloseNone { view } => out.str("the app closed view ").int(*view).str(", which does not exist"),
            Self::Manage { shown } => out.str(shown),
            Self::Extensions(e) => out.show(e),
            Self::ActionNoView { extension, view } => {
                out.str("extension ").str(extension).str("'s action popup is for view ").int(*view).str(", which does not exist")
            }
            Self::NoExtension { extension, view } => {
                out.str("there is no extension ").str(extension).str(" installed (for view ").int(*view).str("'s action popup)")
            }
            Self::Disabled { name, extension } => out.str("extension ").str(name).str(" (").str(extension).str(") is disabled: its action popup does not open"),
            Self::NoPopup { name, extension } => {
                out.str("extension ").str(name).str(" (").str(extension).str(") has no action popup (manifest action.default_popup)")
            }
            Self::Button { view, button } => out
                .str("the app pressed pointer button ")
                .int(*button)
                .str(" over view ")
                .int(*view)
                .str("; buttons are 0 (left), 1 (middle), 2 (right)"),
        };
    }
}

/// The Mach source's handler (called from libdispatch's `extern "C"` callback; contain panics here).
pub fn on_msg(m: Result<Msg<&[u8]>, Error>) {
    crate::callback((), || {
        let m = match m {
            Ok(m) => m,
            Err(e) => {
                eprintln!("harness-browser: the Mach service's receive port failed: {}", blaze_text::Shown(&e));
                return;
            }
        };
        let Some(alloc) = host::alloc() else { return };
        let up = match cbor::decode::<AppUp<Al>, Al>(m.body, alloc) {
            Ok(u) => u,
            Err(e) => {
                let error = blaze_text::text_in(alloc, |out| out.str("the app sent a Mach message that is no AppUp: ").show(&e));
                return host::tell_app(AppDown::Error { req: None, error });
            }
        };
        if !m.ports.is_empty() && !matches!(up, AppUp::Hello { .. }) {
            let error = blaze_text::text_in(alloc, |out| {
                out.str("the app sent ").int(m.ports.len()).str(" port(s) with ").str(kind(&up)).str("; only hello carries a port")
            });
            return host::tell_app(AppDown::Error { req: None, error });
        }
        let req = request_of(&up);
        if let Err(e) = handle(up, m, alloc) {
            host::tell_app(AppDown::Error { req, error: blaze_text::text_in(alloc, |out| out.show(&e)) });
        }
    });
}

fn hello(schema: u32, m: Msg<&[u8]>, alloc: Al) {
    let mut ports = m.ports.into_iter();
    let (Some(port), None) = (ports.next(), ports.next()) else {
        eprintln!("harness-browser: the app's hello must carry exactly one port (its receive port); it was dropped");
        return;
    };
    if schema != SCHEMA {
        let error = blaze_text::text_in(alloc, |out| {
            out.str("the app speaks harness schema ").int(schema).str("; this browser host speaks schema ").int(SCHEMA).str(": update the older side")
        });
        eprintln!("harness-browser: {}", error.as_str());
        if let Err(why) = port.send(cbor::encode(&AppDown::Error { req: None, error }, alloc).as_slice(), &[], alloc.local()) {
            eprintln!("harness-browser: reporting schema mismatch: {}", blaze_text::Shown(&why));
        }
        return;
    }
    for bh in host::app_hello(port).iter().flatten() {
        bh.set_windowless_frame_rate(host::FPS_IDLE);
    }
}

fn kind(up: &AppUp<Al>) -> &'static str {
    match up {
        AppUp::Hello { .. } => "hello",
        AppUp::Watch { .. } => "watch",
        AppUp::Resize { .. } => "resize",
        AppUp::Pointer { .. } => "pointer",
        AppUp::Key { .. } => "key",
        AppUp::Ime { .. } => "ime",
        AppUp::Focus { .. } => "focus",
        AppUp::Latched { .. } => "latched",
        AppUp::Nav { .. } => "nav",
        AppUp::Open { .. } => "open",
        AppUp::Post { .. } => "post",
        AppUp::Close { .. } => "close",
        AppUp::Manage { .. } => "manage",
        AppUp::Extensions { .. } => "extensions",
        AppUp::Action { .. } => "action",
    }
}

fn request_of(up: &AppUp<Al>) -> Option<u64> {
    match up {
        AppUp::Open { req, .. } | AppUp::Extensions { req } | AppUp::Action { req, .. } => Some(*req),
        AppUp::Hello { .. }
        | AppUp::Watch { .. }
        | AppUp::Resize { .. }
        | AppUp::Pointer { .. }
        | AppUp::Key { .. }
        | AppUp::Ime { .. }
        | AppUp::Focus { .. }
        | AppUp::Latched { .. }
        | AppUp::Nav { .. }
        | AppUp::Post { .. }
        | AppUp::Close { .. }
        | AppUp::Manage { .. } => None,
    }
}

fn handle(up: AppUp<Al>, m: Msg<&[u8]>, alloc: Al) -> Result<(), LinkError> {
    match up {
        AppUp::Hello { schema } => hello(schema, m, alloc),
        AppUp::Watch { view, on } => {
            let bh = host::watch(view, on)?;
            bh.set_windowless_frame_rate(if on { host::FPS_WATCHED } else { host::FPS_IDLE });
            if on {
                // A new ring goes out with the next paint; ask for one now.
                bh.invalidate(PaintElementType::VIEW);
            }
        }
        AppUp::Resize { view, w, h, scale } => {
            let (bh, scaled) = host::resize(view, w, h, scale)?;
            if scaled {
                bh.notify_screen_info_changed();
            }
            bh.was_resized();
        }
        AppUp::Pointer { view, ev } => pointer(&host::host_of(view)?, view, &ev)?,
        AppUp::Key { view, ev } => {
            validate_key_bytes(view, ev.chars.len(), ev.unmod.len())?;
            let bh = host::host_of(view)?;
            for f in keys::events(&ev).map_err(|error| LinkError::Key { view, error })? {
                let type_ = match f.kind {
                    keys::Kind::RawKeyDown => KeyEventType::RAWKEYDOWN,
                    keys::Kind::KeyUp => KeyEventType::KEYUP,
                    keys::Kind::Char => KeyEventType::CHAR,
                };
                let e = KeyEvent {
                    type_,
                    modifiers: f.modifiers,
                    windows_key_code: f.windows_key_code,
                    native_key_code: f.native_key_code,
                    is_system_key: 0,
                    character: f.character,
                    unmodified_character: f.unmodified_character,
                    focus_on_editable_field: 0,
                    ..Default::default()
                };
                bh.send_key_event(Some(&e));
            }
        }
        AppUp::Ime { view, ev } => {
            validate_ime(view, &ev)?;
            ime(&host::host_of(view)?, ev);
        }
        AppUp::Focus { view, on } => host::host_of(view)?.set_focus(i32::from(on)),
        AppUp::Latched { view, generation, slot } => host::latched(view, generation, slot)?,
        AppUp::Nav { view, go } => {
            let b = host::browser_of(view)?;
            match go {
                Nav::Back => b.go_back(),
                Nav::Forward => b.go_forward(),
                Nav::Reload => b.reload(),
                Nav::Stop => b.stop_load(),
                Nav::Go { url } => {
                    validate_nav_url(view, url.as_str())?;
                    let Some(f) = b.main_frame() else { return Err(LinkError::NoFrame { view, url }) };
                    f.load_url(Some(&CefString::from(url.as_str())));
                }
            }
        }
        AppUp::Open { req, url, ui } => {
            host::open(OpenSpec {
                url,
                owner: Some(Text::from_str_in(if ui { "ui" } else { "app" }, alloc)),
                size: host::DEFAULT_SIZE,
                opener: None,
                keep: true,
                attached: blaze_own::BTreeSet::new_in(alloc),
                waiter: Some(WaiterSpec::App { req }),
                ui,
            })?;
        }
        AppUp::Post { view, msg } => {
            let (f, script) = host::ui_post(view, msg.as_str())?;
            f.execute_java_script(Some(&CefString::from(script.as_str())), None, 0);
        }
        AppUp::Close { view } => {
            if !host::exists(view) {
                return Err(LinkError::CloseNone { view });
            }
            host::close(view, Text::from_str_in("the app closed it", alloc));
        }
        AppUp::Manage { url } => {
            crate::manage::open(url.as_ref().map(|u| u.as_str())).map_err(|e| LinkError::Manage { shown: blaze_text::text_in(alloc, |out| out.show(&e)) })?;
        }
        AppUp::Extensions { req } => {
            let extensions = host::extensions().ok_or(LinkError::NotRunning)?.map_err(LinkError::Extensions)?;
            host::tell_app(AppDown::Extensions { req, extensions });
        }
        AppUp::Action { req, view, extension } => {
            if !host::exists(view) {
                return Err(LinkError::ActionNoView { extension, view });
            }
            let all = host::extensions().ok_or(LinkError::NotRunning)?.map_err(LinkError::Extensions)?;
            let Some(ext) = all.iter().find(|e| e.id.as_str() == extension.as_str()) else {
                return Err(LinkError::NoExtension { extension, view });
            };
            if !ext.enabled {
                return Err(LinkError::Disabled { name: ext.name.clone_in(alloc), extension });
            }
            let Some(popup) = ext.popup.as_ref() else {
                return Err(LinkError::NoPopup { name: ext.name.clone_in(alloc), extension });
            };
            let url = blaze_text::text_in(alloc, |out| {
                out.str("chrome-extension://").str(extension.as_str()).str("/").str(popup.as_str().trim_start_matches('/'))
            });
            host::open(OpenSpec {
                url,
                owner: Some(blaze_text::text_in(alloc, |out| out.str("popup:").int(view))),
                size: ACTION_POPUP_SIZE,
                opener: None,
                keep: true,
                attached: blaze_own::BTreeSet::new_in(alloc),
                waiter: Some(WaiterSpec::App { req }),
                ui: false,
            })?;
        }
    }
    Ok(())
}

fn pointer(bh: &BrowserHost, view: u64, ev: &Pointer) -> Result<(), LinkError> {
    let point = |v: f32| host::cef_coordinate(f64::from(v.round()));
    let me = MouseEvent { x: point(ev.x), y: point(ev.y), modifiers: ev.mods };
    let button = || match ev.button {
        0 => Ok(MouseButtonType::LEFT),
        1 => Ok(MouseButtonType::MIDDLE),
        2 => Ok(MouseButtonType::RIGHT),
        button => Err(LinkError::Button { view, button }),
    };
    match ev.kind {
        PointerKind::Move => bh.send_mouse_move_event(Some(&me), 0),
        PointerKind::Leave => bh.send_mouse_move_event(Some(&me), 1),
        PointerKind::Down => bh.send_mouse_click_event(Some(&me), button()?, 0, i32::from(ev.clicks.max(1))),
        PointerKind::Up => bh.send_mouse_click_event(Some(&me), button()?, 1, i32::from(ev.clicks.max(1))),
        // CEF's wheel deltas are positive up and left; the app's are positive as the page scrolls (down, right).
        PointerKind::Wheel => bh.send_mouse_wheel_event(Some(&me), point(ev.dx).saturating_neg(), point(ev.dy).saturating_neg()),
    }
    Ok(())
}

/// No replacement range, as CEF spells it.
const NO_RANGE: Range = Range { from: u32::MAX, to: u32::MAX };

fn range(r: Option<[u32; 2]>) -> Range {
    r.map_or(NO_RANGE, |[from, to]| Range { from, to })
}

fn validate_key_bytes(view: u64, chars_len: usize, unmod_len: usize) -> Result<(), LinkError> {
    let bytes = chars_len.saturating_add(unmod_len);
    if bytes > MAX_KEY_BYTES {
        return Err(LinkError::KeyTooLong { view, bytes });
    }
    Ok(())
}

fn validate_nav_url(view: u64, url: &str) -> Result<(), LinkError> {
    if url.len() > host::MAX_OPEN_BYTES || url.contains('\0') {
        return Err(LinkError::InvalidUrl { view });
    }
    Ok(())
}

fn validate_ime<A: core::alloc::Allocator>(view: u64, ev: &Ime<A>) -> Result<(), LinkError> {
    match ev {
        Ime::Set { text, sel: [from, to], replace } => {
            if text.len() > MAX_IME_BYTES || text.as_str().contains('\0') {
                return Err(LinkError::InvalidIme { view });
            }
            let Ok(utf16_len) = u32::try_from(text.as_str().encode_utf16().count()) else {
                return Err(LinkError::InvalidIme { view });
            };
            if *from > *to || *to > utf16_len {
                return Err(LinkError::InvalidIme { view });
            }
            if let Some([rf, rt]) = replace {
                if *rf > *rt {
                    return Err(LinkError::InvalidIme { view });
                }
            }
            Ok(())
        }
        Ime::Commit { text, replace } => {
            if text.len() > MAX_IME_BYTES || text.as_str().contains('\0') {
                return Err(LinkError::InvalidIme { view });
            }
            if let Some([rf, rt]) = replace {
                if *rf > *rt {
                    return Err(LinkError::InvalidIme { view });
                }
            }
            Ok(())
        }
        Ime::Finish | Ime::Cancel => Ok(()),
    }
}

fn ime(bh: &BrowserHost, ev: Ime<Al>) {
    match ev {
        Ime::Set { text, sel: [from, to], replace } => {
            let len = u32::try_from(text.as_str().encode_utf16().count()).unwrap_or(u32::MAX);
            let underline = CompositionUnderline {
                range: Range { from: 0, to: len },
                color: 0xFF00_0000,
                background_color: 0,
                thick: 0,
                style: CompositionUnderlineStyle::SOLID,
                ..Default::default()
            };
            bh.ime_set_composition(Some(&CefString::from(text.as_str())), Some(&[underline]), Some(&range(replace)), Some(&Range { from, to }));
        }
        Ime::Commit { text, replace } => bh.ime_commit_text(Some(&CefString::from(text.as_str())), Some(&range(replace)), 0),
        Ime::Finish => bh.ime_finish_composing_text(0),
        Ime::Cancel => bh.ime_cancel_composition(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::testing::TestHeap;

    #[test]
    fn validates_key_length_nav_url_and_ime_ranges() {
        assert!(validate_key_bytes(1, 2048, 2048).is_ok());
        assert!(matches!(validate_key_bytes(1, 4096, 1), Err(LinkError::KeyTooLong { view: 1, bytes: 4097 })));

        assert!(validate_nav_url(2, "https://example.com").is_ok());
        assert!(matches!(validate_nav_url(2, "https://example.com/\0"), Err(LinkError::InvalidUrl { view: 2 })));

        // "😀" is 2 UTF-16 code units.
        let ok_ime = Ime::Set { text: blaze_own::String::from_str_in("😀", TestHeap), sel: [0, 2], replace: Some([1, 3]) };
        assert!(validate_ime(3, &ok_ime).is_ok());

        // Selection end beyond UTF-16 length.
        let past_end = Ime::Set { text: blaze_own::String::from_str_in("😀", TestHeap), sel: [0, 3], replace: None };
        assert!(matches!(validate_ime(3, &past_end), Err(LinkError::InvalidIme { view: 3 })));

        // Inverted selection range.
        let inverted_sel = Ime::Set { text: blaze_own::String::from_str_in("abc", TestHeap), sel: [2, 1], replace: None };
        assert!(matches!(validate_ime(3, &inverted_sel), Err(LinkError::InvalidIme { view: 3 })));

        // Inverted replacement range.
        let inverted_rep = Ime::Commit { text: blaze_own::String::from_str_in("abc", TestHeap), replace: Some([4, 2]) };
        assert!(matches!(validate_ime(3, &inverted_rep), Err(LinkError::InvalidIme { view: 3 })));

        // NUL byte in IME text.
        let nul_ime = Ime::Commit { text: blaze_own::String::from_str_in("a\0b", TestHeap), replace: None };
        assert!(matches!(validate_ime(3, &nul_ime), Err(LinkError::InvalidIme { view: 3 })));
    }
}
