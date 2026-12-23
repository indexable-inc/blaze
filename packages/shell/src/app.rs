//! AppKit objects stay on the main thread. Queue entries are retained across dispatch.
use blaze_objc::{Bool, Id, NO, Owned, Sel, YES, cls, msg0, msg1, msg2, msg3, msg4,
    ns_string_from_str as string, sel, super0, super1};
use blaze_shell::keys::{Event, Modifiers, Point};
use core::ffi::{CStr, c_char, c_void};
use core::ptr::null_mut;
use crate::macos_app::{ResizeEvent, dispatch_resize_event};

#[link(name = "AppKit", kind = "framework")]
unsafe extern "C" {
    static NSPasteboardTypeString: Id;
    static NSAppearanceNameDarkAqua: Id;
}
#[link(name = "Foundation", kind = "framework")]
unsafe extern "C" {
    static NSDefaultRunLoopMode: Id;
}
#[link(name = "QuartzCore", kind = "framework")]
unsafe extern "C" {
    static kCAGravityTopLeft: Id;
}
#[link(name = "CoreGraphics", kind = "framework")]
unsafe extern "C" {
    fn CGColorCreateSRGB(red: f64, green: f64, blue: f64, alpha: f64) -> Id;
    fn CGColorRelease(color: Id);
}
#[link(name = "Metal", kind = "framework")]
unsafe extern "C" {
    fn MTLCreateSystemDefaultDevice() -> Id;
}
unsafe extern "C" {
    fn pthread_main_np() -> i32;
    fn objc_allocateClassPair(base: Id, name: *const c_char, extra: usize) -> Id;
    fn objc_registerClassPair(class: Id);
    fn objc_disposeClassPair(class: Id);
    fn class_addMethod(class: Id, selector: Sel, imp: *const c_void, types: *const c_char) -> Bool;
}

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Size {
    pub width: f64,
    pub height: f64,
}

impl Size {
    pub fn new(width: f64, height: f64) -> Self {
        Self { width, height }
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Rect {
    origin: Point,
    size: Size,
}

fn flag(value: bool) -> Bool {
    if value { YES } else { NO }
}

pub fn metal_device() -> Option<Owned> {
    unsafe { Owned::from_raw(MTLCreateSystemDefaultDevice()) }
}

/// # Safety
/// Pass a no-argument NSCursor class selector returning an NSCursor.
pub unsafe fn cursor(name: &CStr) {
    unsafe {
        let cursor: Id = msg0(cls(c"NSCursor"), sel(name));
        msg0(cursor, sel(c"set"))
    }
}

pub fn copy(text: &str) {
    unsafe {
        let pb: Id = msg0(cls(c"NSPasteboard"), sel(c"generalPasteboard"));
        let _: isize = msg0(pb, sel(c"clearContents"));
        let _: Bool = msg2(pb, sel(c"setString:forType:"), string(text), NSPasteboardTypeString);
    }
}

pub fn paste() -> Option<String> {
    unsafe {
        let pb: Id = msg0(cls(c"NSPasteboard"), sel(c"generalPasteboard"));
        let text: Id = msg1(pb, sel(c"stringForType:"), NSPasteboardTypeString);
        blaze_objc::utf8(text).map(String::from)
    }
}

pub struct App(Id);

impl App {
    pub fn on_main_thread() -> bool {
        unsafe { pthread_main_np() != 0 }
    }

    pub fn launch(screenshot: bool) -> Option<Self> {
        if !Self::on_main_thread() {
            return None;
        }
        unsafe {
            let app: Id = msg0(cls(c"NSApplication"), sel(c"sharedApplication"));
            // Accessory for captures, Regular for an interactive shell.
            let _: Bool = msg1(app, sel(c"setActivationPolicy:"), isize::from(screenshot as i8));
            if !screenshot {
                install_menu(app)?;
            }
            msg0::<()>(app, sel(c"finishLaunching"));
            Some(Self(app))
        }
    }

    pub fn activate(&self) {
        unsafe { msg1(self.0, sel(c"activateIgnoringOtherApps:"), YES) }
    }

    pub fn hide(&self) {
        unsafe { msg1(self.0, sel(c"hide:"), null_mut::<c_void>()) }
    }

    pub fn hidden(&self) -> bool {
        unsafe { msg0::<Bool>(self.0, sel(c"isHidden")) != NO }
    }

    pub fn send(&self, event: &Event) {
        unsafe { msg1(self.0, sel(c"sendEvent:"), event.as_ptr()) }
    }

    pub fn update(&self) {
        unsafe { msg0(self.0, sel(c"updateWindows")) }
    }

    pub fn next(&self, timeout: Option<f64>) -> Option<Event> {
        unsafe {
            let until: Id = timeout.map_or(null_mut(), |secs| {
                msg1(cls(c"NSDate"), sel(c"dateWithTimeIntervalSinceNow:"), secs)
            });
            let event: Id = msg4(self.0, sel(c"nextEventMatchingMask:untilDate:inMode:dequeue:"),
                usize::MAX, until, NSDefaultRunLoopMode, YES);
            Some(Event::from_native(Owned::retain(event)?))
        }
    }
}

unsafe fn install_menu(app: Id) -> Option<()> {
    // Each menu retains its items, and the application retains the installed menus.
    unsafe {
        let bar = Owned::from_raw(msg0(cls(c"NSMenu"), sel(c"new")))?;
        for (name, items) in [
            ("blaze-shell", &[
                ("Hide blaze-shell", c"hide:", "h"),
                ("Hide Others", c"hideOtherApplications:", "h"),
                ("Show All", c"unhideAllApplications:", ""),
                ("", c"", ""),
                ("Quit blaze-shell", c"terminate:", "q"),
            ][..]),
            ("Window", &[
                ("Minimize", c"performMiniaturize:", "m"),
                ("Zoom", c"performZoom:", ""),
                ("", c"", ""),
                ("Bring All to Front", c"arrangeInFront:", ""),
            ][..]),
        ] {
            let parent = Owned::from_raw(msg0(cls(c"NSMenuItem"), sel(c"new")))?;
            let alloc: Id = msg0(cls(c"NSMenu"), sel(c"alloc"));
            let menu = Owned::from_raw(msg1(alloc, sel(c"initWithTitle:"), string(name)))?;
            for &(title, action, key) in items {
                let class = cls(c"NSMenuItem");
                let item = if title.is_empty() {
                    Owned::retain(msg0(class, sel(c"separatorItem")))?
                } else {
                    let alloc: Id = msg0(class, sel(c"alloc"));
                    Owned::from_raw(msg3(alloc, sel(c"initWithTitle:action:keyEquivalent:"),
                        string(title), sel(action), string(key)))?
                };
                if action == c"hideOtherApplications:" {
                    msg1::<_, ()>(item.as_ptr(), sel(c"setKeyEquivalentModifierMask:"),
                        Modifiers::COMMAND | Modifiers::OPTION);
                }
                msg1::<_, ()>(menu.as_ptr(), sel(c"addItem:"), item.as_ptr());
            }
            msg1::<_, ()>(parent.as_ptr(), sel(c"setSubmenu:"), menu.as_ptr());
            msg1::<_, ()>(bar.as_ptr(), sel(c"addItem:"), parent.as_ptr());
            if name == "Window" {
                msg1::<_, ()>(app, sel(c"setMainMenu:"), bar.as_ptr());
                msg1::<_, ()>(app, sel(c"setWindowsMenu:"), menu.as_ptr());
            }
        }
        Some(())
    }
}

unsafe extern "C" fn frame_size(view: Id, cmd: Sel, size: Size) {
    unsafe {
        super1::<_, ()>(cls(c"NSView"), view, cmd, size);
        let live = msg0::<Bool>(view, sel(c"inLiveResize")) != NO;
        dispatch_resize_event(ResizeEvent::FrameSize { size, live });
    }
}

unsafe extern "C" fn start(view: Id, cmd: Sel) {
    unsafe { super0::<()>(cls(c"NSView"), view, cmd) };
    dispatch_resize_event(ResizeEvent::WillStartLiveResize);
}

unsafe extern "C" fn end(view: Id, cmd: Sel) {
    unsafe { super0::<()>(cls(c"NSView"), view, cmd) };
    dispatch_resize_event(ResizeEvent::DidEndLiveResize);
}

unsafe extern "C" fn first_mouse(_: Id, _: Sel, _: Id) -> Bool {
    YES
}

// Register once at startup. The inherited NSView initializer needs no extra ivars.
unsafe fn metal_view(frame: Rect) -> Option<Owned> {
    unsafe {
        let class = objc_allocateClassPair(cls(c"NSView"), c"BlazeMetalView".as_ptr(), 0);
        if class.is_null() {
            return None;
        }
        let accepts = if cfg!(target_arch = "x86_64") { c"c@:@" } else { c"B@:@" };
        for (name, imp, abi) in [
            (c"setFrameSize:", frame_size as *const c_void, c"v@:{CGSize=dd}"),
            (c"viewWillStartLiveResize", start as *const c_void, c"v@:"),
            (c"viewDidEndLiveResize", end as *const c_void, c"v@:"),
            (c"acceptsFirstMouse:", first_mouse as *const c_void, accepts),
        ] {
            if class_addMethod(class, sel(name), imp, abi.as_ptr()) == NO {
                objc_disposeClassPair(class);
                return None;
            }
        }
        objc_registerClassPair(class);
        let alloc: Id = msg0(class, sel(c"alloc"));
        Owned::from_raw(msg1(alloc, sel(c"initWithFrame:"), frame))
    }
}

pub struct Window {
    window: Owned,
    view: Owned,
}

impl Window {
    pub fn new(_: &App, size: Size) -> Option<Self> {
        unsafe {
            let rect = Rect { origin: Point { x: 160.0, y: 120.0 }, size };
            // Titled, closable, miniaturizable, resizable, full-size content. Buffered backing.
            let style: usize = 1 | 2 | 4 | 8 | (1 << 15);
            let alloc: Id = msg0(cls(c"NSWindow"), sel(c"alloc"));
            let window = Owned::from_raw(msg4(alloc,
                sel(c"initWithContentRect:styleMask:backing:defer:"), rect, style, 2usize, NO))?;
            let w = window.as_ptr();
            msg1::<_, ()>(w, sel(c"setReleasedWhenClosed:"), NO);
            msg1::<_, ()>(w, sel(c"setTitle:"), string("blaze-shell"));
            msg1::<_, ()>(w, sel(c"setTitleVisibility:"), 1isize);
            msg1::<_, ()>(w, sel(c"setTitlebarAppearsTransparent:"), YES);
            msg1::<_, ()>(w, sel(c"setMovableByWindowBackground:"), NO);
            msg1::<_, ()>(w, sel(c"setAcceptsMouseMovedEvents:"), YES);
            msg1::<_, ()>(w, sel(c"setOpaque:"), NO);
            let clear: Id = msg0(cls(c"NSColor"), sel(c"clearColor"));
            msg1::<_, ()>(w, sel(c"setBackgroundColor:"), clear);
            let dark: Id = msg1(cls(c"NSAppearance"), sel(c"appearanceNamed:"), NSAppearanceNameDarkAqua);
            if !dark.is_null() {
                msg1::<_, ()>(w, sel(c"setAppearance:"), dark);
            }
            msg1::<_, ()>(w, sel(c"setMinSize:"), Size::new(420.0, 260.0));
            let frame = Rect { origin: Point { x: 0.0, y: 0.0 }, size };
            let view = metal_view(frame)?;
            let alloc: Id = msg0(cls(c"NSVisualEffectView"), sel(c"alloc"));
            let backdrop = Owned::from_raw(msg1(alloc, sel(c"initWithFrame:"), frame))?;
            let b = backdrop.as_ptr();
            // Sidebar material, behind-window blending, always active.
            msg1::<_, ()>(b, sel(c"setMaterial:"), 7isize);
            msg1::<_, ()>(b, sel(c"setBlendingMode:"), 0isize);
            msg1::<_, ()>(b, sel(c"setState:"), 1isize);
            for v in [b, view.as_ptr()] {
                msg1::<_, ()>(v, sel(c"setAutoresizingMask:"), 2usize | 16);
            }
            msg1::<_, ()>(w, sel(c"setContentView:"), b);
            msg1::<_, ()>(b, sel(c"addSubview:"), view.as_ptr());
            let _: Bool = msg1(w, sel(c"makeFirstResponder:"), view.as_ptr());
            Some(Self { window, view })
        }
    }

    pub fn size(&self) -> Size {
        unsafe { msg0::<Rect>(self.view.as_ptr(), sel(c"bounds")).size }
    }

    pub fn traffic_lights(&self, visible: bool) {
        // Close, minimize and zoom buttons. Messaging nil is allowed.
        for kind in 0usize..3 {
            unsafe {
                let button: Id = msg1(self.window.as_ptr(), sel(c"standardWindowButton:"), kind);
                msg1::<_, ()>(button, sel(c"setHidden:"), flag(!visible));
            }
        }
    }

    pub fn title(&self, text: &str) {
        unsafe { msg1(self.window.as_ptr(), sel(c"setTitle:"), string(text)) }
    }

    pub fn drag(&self, event: &Event) {
        unsafe { msg1(self.window.as_ptr(), sel(c"performWindowDragWithEvent:"), event.as_ptr()) }
    }

    pub fn occluded(&self) -> bool {
        unsafe { msg0::<usize>(self.window.as_ptr(), sel(c"occlusionState")) & 2 == 0 }
    }

    pub fn visible(&self) -> bool {
        unsafe { msg0::<Bool>(self.window.as_ptr(), sel(c"isVisible")) != NO }
    }

    pub fn miniaturized(&self) -> bool {
        unsafe { msg0::<Bool>(self.window.as_ptr(), sel(c"isMiniaturized")) != NO }
    }

    pub fn key(&self) -> bool {
        unsafe { msg0::<Bool>(self.window.as_ptr(), sel(c"isKeyWindow")) != NO }
    }

    pub fn scale(&self) -> f64 {
        unsafe { msg0::<f64>(self.window.as_ptr(), sel(c"backingScaleFactor")) }
    }

    pub fn window_number(&self) -> isize {
        unsafe { msg0::<isize>(self.window.as_ptr(), sel(c"windowNumber")) }
    }

    pub fn center(&self) {
        unsafe { msg0::<()>(self.window.as_ptr(), sel(c"center")) }
    }

    pub fn front(&self) {
        unsafe { msg1::<_, ()>(self.window.as_ptr(), sel(c"makeKeyAndOrderFront:"), null_mut::<c_void>()) }
    }

    pub fn minimize(&self) {
        unsafe { msg1::<_, ()>(self.window.as_ptr(), sel(c"miniaturize:"), null_mut::<c_void>()) }
    }

    pub fn fullscreen(&self) {
        unsafe { msg1::<_, ()>(self.window.as_ptr(), sel(c"toggleFullScreen:"), null_mut::<c_void>()) }
    }
}

pub struct Layer(pub Owned);

impl Layer {
    pub fn attach(window: &Window, device: &Owned, format: usize) -> Option<Self> {
        unsafe {
            let layer = Owned::from_raw(msg0(cls(c"CAMetalLayer"), sel(c"new")))?;
            let l = layer.as_ptr();
            msg1::<_, ()>(l, sel(c"setDevice:"), device.as_ptr());
            msg1::<_, ()>(l, sel(c"setPixelFormat:"), format);
            msg1::<_, ()>(l, sel(c"setFramebufferOnly:"), YES);
            let ground = CGColorCreateSRGB(0.0, 0.0, 0.0, 0.0);
            if ground.is_null() {
                return None;
            }
            // Keep the previous frame anchored during resize, with transparent margins.
            let tx = cls(c"CATransaction");
            msg0::<()>(tx, sel(c"begin"));
            msg1::<_, ()>(tx, sel(c"setDisableActions:"), YES);
            msg1::<_, ()>(l, sel(c"setContentsGravity:"), kCAGravityTopLeft);
            msg1::<_, ()>(l, sel(c"setOpaque:"), NO);
            msg1::<_, ()>(l, sel(c"setBackgroundColor:"), ground);
            msg0::<()>(tx, sel(c"commit"));
            CGColorRelease(ground);
            msg1::<_, ()>(window.view.as_ptr(), sel(c"setLayer:"), l);
            msg1::<_, ()>(window.view.as_ptr(), sel(c"setWantsLayer:"), YES);
            Some(Self(layer))
        }
    }

    pub fn resize(&self, scale: f64, size: Size) {
        unsafe {
            let tx = cls(c"CATransaction");
            msg0::<()>(tx, sel(c"begin"));
            msg1::<_, ()>(tx, sel(c"setDisableActions:"), YES);
            self.scale(scale);
            self.drawable_size(size);
            msg0::<()>(tx, sel(c"commit"));
        }
    }

    pub fn flush(&self) {
        unsafe { msg0(cls(c"CATransaction"), sel(c"flush")) }
    }

    pub fn presents_with_transaction(&self, enabled: bool) {
        unsafe { msg1(self.0.as_ptr(), sel(c"setPresentsWithTransaction:"), flag(enabled)) }
    }

    pub fn scale(&self, scale: f64) {
        unsafe { msg1(self.0.as_ptr(), sel(c"setContentsScale:"), scale) }
    }

    pub fn drawable_size(&self, size: Size) {
        unsafe { msg1(self.0.as_ptr(), sel(c"setDrawableSize:"), size) }
    }
}
