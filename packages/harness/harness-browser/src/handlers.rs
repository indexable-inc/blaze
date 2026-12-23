//! CEF's interfaces, as cef-rs's `wrap_*` types. Each per-view handler carries only its view's id and hands everything
//! to host.rs, which owns the state; none of them keeps a CEF object. The browser process's handlers carry the
//! configuration (`HostApp` its profile directory, `HostProcess` the whole [`host::Config`] until it starts the host).
use core::ffi::c_int;
use std::sync::Mutex;

use blaze_text::{Put, Show, Writes};
use cef::*;

use crate::disk::StdDisk;
use crate::extensions::Lossy;
use crate::host::{self, Al, Text};

/// An unpacked extension directory `--load-extension` cannot carry.
enum ExtensionDir<'d> {
    NotUtf8(Lossy<'d>),
    Comma(&'d str),
    Control(&'d str),
}

impl Show for ExtensionDir<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::NotUtf8(d) => out.str("the unpacked extension directory ").show(d).str(" is not UTF-8"),
            Self::Comma(d) => out.str("the unpacked extension directory ").str(d).str(" has a comma, which --load-extension cannot carry"),
            Self::Control(d) => out.str("the unpacked extension directory ").escaped(d).str(" has a control byte, which --load-extension cannot carry"),
        };
    }
}

fn validate_extension_dir(d: &[u8]) -> Result<&str, ExtensionDir<'_>> {
    let Ok(s) = core::str::from_utf8(d) else { return Err(ExtensionDir::NotUtf8(Lossy(d))) };
    if s.contains(',') {
        return Err(ExtensionDir::Comma(s));
    }
    if s.bytes().any(|b| b < 0x20 || b == 0x7f) {
        return Err(ExtensionDir::Control(s));
    }
    Ok(s)
}

/// The browser process cannot go on: say why on stdout (the daemon reads it) and stderr, and exit 1.
fn failed(e: &impl Show) -> ! {
    let e = blaze_text::Shown(e);
    println!("harness-browser failed: {e}");
    eprintln!("harness-browser failed: {e}");
    std::process::exit(1);
}

#[repr(C)]
#[derive(Clone, Copy)]
struct CgRect {
    x: f64,
    y: f64,
    w: f64,
    h: f64,
}

// SAFETY: CoreGraphics uses u32 display IDs and a four-double CGRect on 64-bit macOS.
#[link(name = "CoreGraphics", kind = "framework")]
unsafe extern "C" {
    fn CGMainDisplayID() -> u32;
    fn CGDisplayBounds(display: u32) -> CgRect;
}

/// The main display's size in points, at the origin. None when Core Graphics names no display (no screen attached).
fn main_display() -> Option<Rect> {
    // SAFETY: CGMainDisplayID takes no arguments. Only query bounds for a nonzero display ID.
    let r = unsafe {
        let display = CGMainDisplayID();
        if display == 0 {
            return None;
        }
        CGDisplayBounds(display)
    };
    ((1.0..=f64::from(i32::MAX)).contains(&r.w) && (1.0..=f64::from(i32::MAX)).contains(&r.h))
        .then(|| Rect { x: 0, y: 0, width: host::cef_coordinate(r.w), height: host::cef_coordinate(r.h) })
}

// ---------------------------------------------------------------- the app and the browser process

wrap_app! {
    pub struct HostApp {
        process: BrowserProcessHandler,
        // `$HARNESS_HOME/browser` (its `extensions` directory names the unpacked extensions to load). A plain comment:
        // cef's `wrap_*!` field matcher (`$field_vis:vis $field_name:ident : $field_type:ty`) takes no attribute, and
        // a `///` is `#[doc]`.
        dir: harness_proto::frame::Bytes<Al>,
        alloc: Al,
    }

    impl App {
        fn on_before_command_line_processing(&self, process_type: Option<&CefString>, command_line: Option<&mut CommandLine>) {
            if !crate::callback(false, || {
                let is_browser = process_type.map_or(true, |t| t.to_string().is_empty());
                let Some(cl) = command_line else { return true };
                // Never the login Keychain, in any process (the network service encrypts cookies too): Chromium's cookie
                // key would be a "Harness Browser Safe Storage" item, and every rebuilt (re-signed) host makes macOS ask the
                // person for their Keychain password, while cookie access, and so every navigation, waits on the answer.
                // Chromium on macOS has no file-backed key (`--password-store` is Linux's), so the mock keychain: a fixed
                // key, the profile protected by `$HARNESS_HOME/browser/` being 0700.
                cl.append_switch(Some(&CefString::from("use-mock-keychain")));
                // The rest is the browser process's (no --type); helpers get Chromium's own switches from it.
                if !is_browser {
                    return true;
                }
                // No notifications, ever: no Web Notification API for pages, and no macOS notification bridge (the
                // SystemNotifications and NativeNotifications features route them to UNUserNotificationCenter, whose
                // first use makes macOS ask the person for permission, once for the host and once for its Alerts helper).
                cl.append_switch(Some(&CefString::from("disable-notifications")));
                // UseKeychainKeyProvider: os_crypt_async's Keychain provider, kept off with the mock keychain above. The
                // fourth is added only with unpacked extensions.
                let off = ["SystemNotifications", "NativeNotifications", "UseKeychainKeyProvider", "DisableLoadExtensionCommandLineSwitch"];
                let mut n_off = 3;
                let alloc = self.alloc;
                let dirs = match crate::extensions::unpacked_dirs(&mut StdDisk, self.dir.as_slice(), alloc) {
                    Ok(d) => d,
                    Err(e) => failed(&e),
                };
                if !dirs.is_empty() {
                    let mut list = Text::new_in(alloc);
                    for d in dirs.iter() {
                        let s = match validate_extension_dir(d.as_slice()) {
                            Ok(s) => s,
                            Err(e) => failed(&e),
                        };
                        if !list.is_empty() {
                            list.push_str(",");
                        }
                        list.push_str(s);
                    }
                    cl.append_switch_with_value(Some(&CefString::from("load-extension")), Some(&CefString::from(list.as_str())));
                    // Chromium 137+ ignores --load-extension unless this feature is off.
                    n_off = off.len();
                }
                // Chromium reads one --disable-features: keep what is there (CEF's or the caller's) and add ours to it.
                let name = CefString::from("disable-features");
                // The bindings hand CEF's string over as a std String.
                let had = CefString::from(&cl.switch_value(Some(&name))).to_string();
                let mut value = Text::from_str_in(&had, alloc);
                for f in off.iter().take(n_off).copied() {
                    if !value.as_str().split(',').any(|x| x == f) {
                        if !value.is_empty() {
                            value.push_str(",");
                        }
                        value.push_str(f);
                    }
                }
                cl.append_switch_with_value(Some(&name), Some(&CefString::from(value.as_str())));
                true
            }) {
                std::process::exit(1);
            }
        }

        fn browser_process_handler(&self) -> Option<BrowserProcessHandler> {
            crate::callback(None, || Some(self.process.clone()))
        }
    }
}

wrap_browser_process_handler! {
    pub struct HostProcess {
        // Taken once, by the one `OnContextInitialized`. A Mutex because CEF's wrappers are shared across threads;
        // only the UI thread takes it. (A plain comment: the macro's fields take no `#[doc]`.)
        config: blaze_own::Arc<Mutex<Option<host::Config>>, Al>,
    }

    impl BrowserProcessHandler {
        fn on_context_initialized(&self) {
            if !crate::callback(false, || {
                let taken = match self.config.lock() {
                    Ok(mut c) => c.take(),
                    Err(_) => failed(&StartTwice::Poisoned),
                };
                match taken {
                    Some(cfg) => host::start(cfg),
                    None => failed(&StartTwice::Again),
                }
                true
            }) {
                std::process::exit(1);
            }
        }
    }
}

/// `OnContextInitialized` found no configuration to start with.
enum StartTwice {
    Again,
    Poisoned,
}

impl Show for StartTwice {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Again => out.str("CEF initialized the browser context twice; the host starts once"),
            Self::Poisoned => out.str("the host's configuration lock was poisoned by a panic before the host started"),
        };
    }
}

/// The browser process's app, carrying `config` to the host's start.
pub fn app(config: host::Config) -> App {
    let alloc = config.alloc;
    let dir = config.dir.clone();
    HostApp::new(HostProcess::new(blaze_own::Arc::new_in(Mutex::new(Some(config)), alloc)), dir, alloc)
}

// ---------------------------------------------------------------- tasks

wrap_task! {
    pub struct Drain {
        cmd: blaze_own::Arc<Mutex<Option<host::Cmd>>, Al>,
    }

    impl Task {
        fn execute(&self) {
            crate::callback((), || {
                let cmd = match self.cmd.lock() {
                    Ok(mut pending) => pending.take(),
                    Err(error) => {
                        eprintln!("harness-browser: UI command lock poisoned: {error}");
                        return;
                    }
                };
                if let Some(cmd) = cmd {
                    host::drain(cmd);
                }
            })
        }
    }
}

wrap_task! {
    pub struct ForceQuit;

    impl Task {
        fn execute(&self) {
            host::shutdown_step(host::force_quit);
        }
    }
}

wrap_task! {
    pub struct Repaint {
        view: u64,
    }

    impl Task {
        fn execute(&self) {
            crate::callback((), || host::repaint(self.view))
        }
    }
}

pub fn repaint_task(view: u64) -> Task {
    Repaint::new(view)
}

pub fn drain_task(cmd: host::Cmd, alloc: Al) -> Task {
    Drain::new(blaze_own::Arc::new_in(Mutex::new(Some(cmd)), alloc))
}

pub fn force_quit_task() -> Task {
    ForceQuit::new()
}

// ---------------------------------------------------------------- one view's client

wrap_client! {
    pub struct ViewClient {
        render: RenderHandler,
        display: DisplayHandler,
        load: LoadHandler,
        life: LifeSpanHandler,
        request: RequestHandler,
    }

    impl Client {
        fn render_handler(&self) -> Option<RenderHandler> {
            crate::callback(None, || Some(self.render.clone()))
        }

        fn display_handler(&self) -> Option<DisplayHandler> {
            crate::callback(None, || Some(self.display.clone()))
        }

        fn load_handler(&self) -> Option<LoadHandler> {
            crate::callback(None, || Some(self.load.clone()))
        }

        fn life_span_handler(&self) -> Option<LifeSpanHandler> {
            crate::callback(None, || Some(self.life.clone()))
        }

        fn request_handler(&self) -> Option<RequestHandler> {
            crate::callback(None, || Some(self.request.clone()))
        }
    }
}

/// The client of view `view`.
pub fn view_client(view: u64) -> Client {
    ViewClient::new(ViewRender::new(view), ViewDisplay::new(view), ViewLoad::new(view), ViewLife::new(view), ViewRequest::new(view))
}

/// Only the accelerated paint callback can lend the host a live CEF surface.
pub struct Paint<'a>(&'a AcceleratedPaintInfo);

impl Paint<'_> {
    pub fn info(&self) -> &AcceleratedPaintInfo {
        self.0
    }
}

wrap_render_handler! {
    pub struct ViewRender {
        view: u64,
    }

    impl RenderHandler {
        fn view_rect(&self, _browser: Option<&mut Browser>, rect: Option<&mut Rect>) {
            crate::callback((), || {
                let Some(rect) = rect else { return };
                *rect = Rect { x: 0, y: 0, width: 1, height: 1 };
                match host::view_rect(self.view) {
                    Some(r) => *rect = r,
                    None => {
                        // Only when the page is gone (closing) or the host was borrowed (reported by `with`).
                        eprintln!("harness-browser: CEF asked for view {}'s rect, which the host does not have", self.view);
                    }
                }
            })
        }

        fn screen_point(&self, _browser: Option<&mut Browser>, view_x: c_int, view_y: c_int, screen_x: Option<&mut c_int>, screen_y: Option<&mut c_int>) -> c_int {
            crate::callback(0, || {
                // An off-screen view has no place on a screen: view points are screen points (menus and tooltips the
                // page draws itself stay in the view).
                let (Some(sx), Some(sy)) = (screen_x, screen_y) else { return 0 };
                *sx = view_x;
                *sy = view_y;
                1
            })
        }

        fn screen_info(&self, _browser: Option<&mut Browser>, screen_info: Option<&mut ScreenInfo>) -> c_int {
            crate::callback(0, || {
                let Some(si) = screen_info else { return 0 };
                let Some((scale, rect)) = host::screen(self.view) else { return 0 };
                si.device_scale_factor = scale;
                si.depth = 24;
                si.depth_per_component = 8;
                si.is_monochrome = 0;
                // The screen is the Mac's main display, not the view: a page sees a window on a screen (`screen.width`
                // larger than its `innerWidth`), as in any browser; a screen exactly the size of the viewport is what an
                // embedded or headless browser looks like. The view's own rect when the display cannot be read.
                let rect = main_display().unwrap_or(rect);
                si.rect = rect.clone();
                si.available_rect = rect;
                1
            })
        }

        fn on_popup_show(&self, _browser: Option<&mut Browser>, show: c_int) {
            crate::callback((), || host::popup_show(self.view, show != 0))
        }

        fn on_popup_size(&self, _browser: Option<&mut Browser>, rect: Option<&Rect>) {
            crate::callback((), || {
                if let Some(r) = rect {
                    host::popup_size(self.view, r);
                }
            })
        }

        fn on_accelerated_paint(&self, _browser: Option<&mut Browser>, type_: PaintElementType, _dirty_rects: Option<&[Rect]>, info: Option<&AcceleratedPaintInfo>) {
            crate::callback((), || {
                let Some(info) = info else { return };
                host::paint(self.view, type_ == PaintElementType::POPUP, Paint(info));
            })
        }

        fn on_ime_composition_range_changed(&self, _browser: Option<&mut Browser>, _selected_range: Option<&Range>, character_bounds: Option<&[Rect]>) {
            crate::callback((), || {
                if let Some(b) = character_bounds {
                    host::ime_rect(self.view, b);
                }
            })
        }
    }
}

wrap_display_handler! {
    pub struct ViewDisplay {
        view: u64,
    }

    impl DisplayHandler {
        fn on_address_change(&self, _browser: Option<&mut Browser>, frame: Option<&mut Frame>, url: Option<&CefString>) {
            crate::callback((), || {
                if frame.is_some_and(|f| f.is_main() == 0) {
                    return;
                }
                // The bindings hand CEF's string over as a std String; bound and copy into the host's allocator.
                let url = url.map(ToString::to_string).unwrap_or_default();
                let url = host::truncate_utf8(&url, host::MAX_OPEN_BYTES);
                host::info_changed(self.view, |i, alloc| i.url = Text::from_str_in(url, alloc));
            })
        }

        fn on_title_change(&self, _browser: Option<&mut Browser>, title: Option<&CefString>) {
            crate::callback((), || {
                let title = title.map(ToString::to_string).unwrap_or_default();
                let title = host::truncate_utf8(&title, host::MAX_TITLE_BYTES);
                host::info_changed(self.view, |i, alloc| i.title = Text::from_str_in(title, alloc));
            })
        }

        fn on_cursor_change(&self, _browser: Option<&mut Browser>, _cursor: *mut u8, type_: CursorType, _custom_cursor_info: Option<&CursorInfo>) -> c_int {
            crate::callback(0, || {
                host::cursor(self.view, cursor_name(type_));
                1
            })
        }
    }
}

/// CEF's cursor as a name of harness-native-ui-input-api's `Pointer`. Every CEF cursor is listed; those the app has no
/// shape for are the arrow, said so here rather than by a catch-all.
fn cursor_name(t: CursorType) -> &'static str {
    const TABLE: &[(CursorType, &str)] = &[
        (CursorType::POINTER, "Arrow"),
        (CursorType::IBEAM, "Text"),
        (CursorType::VERTICALTEXT, "VerticalText"),
        (CursorType::HAND, "Hand"),
        (CursorType::EASTWESTRESIZE, "ResizeLeftRight"),
        (CursorType::COLUMNRESIZE, "ResizeLeftRight"),
        (CursorType::EASTRESIZE, "ResizeRight"),
        (CursorType::WESTRESIZE, "ResizeLeft"),
        (CursorType::NORTHSOUTHRESIZE, "ResizeUpDown"),
        (CursorType::ROWRESIZE, "ResizeUpDown"),
        (CursorType::NORTHRESIZE, "ResizeUpDown"),
        (CursorType::SOUTHRESIZE, "ResizeUpDown"),
        (CursorType::NOTALLOWED, "NotAllowed"),
        (CursorType::NODROP, "NotAllowed"),
        (CursorType::GRAB, "OpenHand"),
        (CursorType::GRABBING, "Grabbing"),
        // No shape in the app: the arrow.
        (CursorType::CROSS, "Arrow"),
        (CursorType::WAIT, "Arrow"),
        (CursorType::PROGRESS, "Arrow"),
        (CursorType::HELP, "Arrow"),
        (CursorType::MOVE, "Arrow"),
        (CursorType::CUSTOM, "Arrow"),
        (CursorType::NONE, "Arrow"),
    ];
    match TABLE.iter().find(|(c, _)| *c == t).map(|(_, n)| *n) {
        Some(n) => n,
        None => {
            eprintln!("harness-browser: CEF cursor {t:?} has no entry in handlers::cursor_name; it shows as the arrow");
            "Arrow"
        }
    }
}

wrap_load_handler! {
    pub struct ViewLoad {
        view: u64,
    }

    impl LoadHandler {
        fn on_loading_state_change(&self, _browser: Option<&mut Browser>, is_loading: c_int, can_go_back: c_int, can_go_forward: c_int) {
            crate::callback((), || {
                host::info_changed(self.view, |i, _| {
                    i.loading = is_loading != 0;
                    i.can_back = can_go_back != 0;
                    i.can_forward = can_go_forward != 0;
                });
            })
        }
    }
}

wrap_life_span_handler! {
    pub struct ViewLife {
        view: u64,
    }

    impl LifeSpanHandler {
        fn on_before_popup(
            &self,
            _browser: Option<&mut Browser>,
            _frame: Option<&mut Frame>,
            _popup_id: c_int,
            target_url: Option<&CefString>,
            _target_frame_name: Option<&CefString>,
            _target_disposition: WindowOpenDisposition,
            _user_gesture: c_int,
            _popup_features: Option<&PopupFeatures>,
            _window_info: Option<&mut WindowInfo>,
            _client: Option<&mut Option<Client>>,
            _settings: Option<&mut BrowserSettings>,
            _extra_info: Option<&mut Option<DictionaryValue>>,
            _no_javascript_access: Option<&mut c_int>
        ) -> c_int {
            crate::callback(1, || {
                // No native window: the page's new window opens as a view of its own (owner popup:<view>); a UI view's goes
                // to the app as a link instead (host::popup_requested).
                let url = target_url.map(ToString::to_string).unwrap_or_default();
                host::popup_requested(self.view, &url);
                1
            })
        }

        fn on_before_close(&self, _browser: Option<&mut Browser>) {
            crate::callback((), || host::closed(self.view))
        }
    }
}

wrap_request_handler! {
    pub struct ViewRequest {
        view: u64,
    }

    impl RequestHandler {
        fn on_before_browse(&self, _browser: Option<&mut Browser>, frame: Option<&mut Frame>, request: Option<&mut Request>, _user_gesture: c_int, _is_redirect: c_int) -> c_int {
            crate::callback(1, || {
                // A UI view's top-level navigation outside its origin is cancelled and goes to the app as a link
                // (host::navigation_refused); its frames (iframes) and every other view navigate freely.
                if frame.map_or(true, |f| f.is_main() == 0) {
                    return 0;
                }
                let Some(r) = request else { return 0 };
                let url = CefString::from(&r.url()).to_string();
                c_int::from(host::navigation_refused(self.view, &url))
            })
        }

        fn on_open_urlfrom_tab(&self, _browser: Option<&mut Browser>, _frame: Option<&mut Frame>, target_url: Option<&CefString>, _target_disposition: WindowOpenDisposition, _user_gesture: c_int) -> c_int {
            crate::callback(1, || {
                // A UI view's own page, loaded from the blank page it is made on, comes here too (a cross-process load):
                // it goes on in the view. Any other url (a middle or cmd click, a new window) goes to the app as a link, as
                // a navigation out of the page does (host::navigation_refused). Other views keep CEF's own handling.
                if !host::is_ui(self.view) {
                    return 0;
                }
                let url = target_url.map(ToString::to_string).unwrap_or_default();
                c_int::from(host::navigation_refused(self.view, &url))
            })
        }

        fn on_render_process_terminated(&self, _browser: Option<&mut Browser>, status: TerminationStatus, error_code: c_int, error_string: Option<&CefString>) {
            crate::callback((), || {
                let words = error_string.map(ToString::to_string).unwrap_or_default();
                host::renderer_gone(self.view, status, error_code, &words);
            })
        }
    }
}

wrap_dev_tools_message_observer! {
    pub struct ViewDevTools {
        view: u64,
    }

    impl DevToolsMessageObserver {
        fn on_dev_tools_message(&self, _browser: Option<&mut Browser>, message: Option<&[u8]>) -> c_int {
            crate::callback(1, || {
                if let Some(m) = message {
                    host::devtools(self.view, m);
                }
                1
            })
        }
    }
}

pub fn devtools_observer(view: u64) -> DevToolsMessageObserver {
    ViewDevTools::new(view)
}

// ---------------------------------------------------------------- the manage window (manage.rs)

wrap_client! {
    pub struct PlainClient;

    impl Client {}
}

pub fn plain_client() -> Client {
    PlainClient::new()
}

wrap_browser_view_delegate! {
    pub struct ManageViewDelegate {}

    impl ViewDelegate {}

    impl BrowserViewDelegate {
        fn browser_runtime_style(&self) -> RuntimeStyle {
            RuntimeStyle::CHROME
        }
    }
}

pub fn manage_view_delegate() -> BrowserViewDelegate {
    ManageViewDelegate::new()
}

wrap_window_delegate! {
    pub struct ManageWindow {
        view: BrowserView,
    }

    impl ViewDelegate {}

    impl PanelDelegate {}

    impl WindowDelegate {
        fn on_window_created(&self, window: Option<&mut Window>) {
            crate::callback((), || {
                let Some(w) = window else { return };
                let mut v = View::from(&self.view);
                w.add_child_view(Some(&mut v));
                w.set_title(Some(&CefString::from("Harness Browser")));
                w.center_window(Some(&Size { width: 1200, height: 820 }));
                w.show();
            })
        }

        fn on_window_destroyed(&self, _window: Option<&mut Window>) {
            crate::callback((), || crate::manage::destroyed())
        }

        fn can_close(&self, _window: Option<&mut Window>) -> c_int {
            crate::callback(0, || {
                // Let the browser run its unload handlers first; the window closes when it is done.
                match self.view.browser().and_then(|b| b.host()) {
                    Some(h) => h.try_close_browser(),
                    None => 1,
                }
            })
        }

        fn window_runtime_style(&self) -> RuntimeStyle {
            RuntimeStyle::CHROME
        }
    }
}

pub fn manage_window(view: BrowserView) -> WindowDelegate {
    ManageWindow::new(view)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn validate_extension_dir_refuses_non_utf8_comma_and_control_bytes() {
        assert!(matches!(validate_extension_dir(b"/d/extensions/ok"), Ok("/d/extensions/ok")));
        assert!(matches!(validate_extension_dir(&[0xff, 0xfe]), Err(ExtensionDir::NotUtf8(_))));
        assert!(matches!(validate_extension_dir(b"/d/extensions/a,b"), Err(ExtensionDir::Comma(_))));
        assert!(matches!(validate_extension_dir(b"/d/extensions/a\0b"), Err(ExtensionDir::Control(_))));
        assert!(matches!(validate_extension_dir(b"/d/extensions/a\nb"), Err(ExtensionDir::Control(_))));
        assert!(matches!(validate_extension_dir(b"/d/extensions/a\rb"), Err(ExtensionDir::Control(_))));
    }
}
