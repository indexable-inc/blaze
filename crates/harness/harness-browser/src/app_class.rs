//! The NSApplication CEF needs on macOS: `NSApp` must be an instance of a class that conforms to
//! `CrAppControlProtocol` and `CrAppProtocol` (`isHandlingSendEvent` / `setHandlingSendEvent:`, kept true while
//! `sendEvent:` runs) before `cef_initialize`, or Chromium's message pump refuses it. cefclient defines it in Objective-C;
//! here it is one class registered at run time with objc2's `ClassBuilder` (no AppKit bindings needed), made the shared
//! application before anything else touches `NSApp`.
//!
//! The protocols are the framework's (it references them, so they exist once it is loaded): install after loading it.
//! `CefAppProtocol` itself is not among them: cef_application_mac.h declares it, but only a client compiled against
//! that header registers it, and the framework never asks for it (its binary names `CrAppProtocol` and
//! `CrAppControlProtocol` only; Chromium's pump checks `CrAppProtocol`). So the class conforms to those two.
//!
//! No static: the "handling" flag is an instance variable of the one application object (`handling`), and the
//! superclass `sendEvent:` forwards to is looked up from the receiver's class each call.
use core::cell::Cell;

use blaze_text::{Put, Show, Writes};
use objc2::rc::Retained;
use objc2::runtime::{AnyClass, AnyObject, AnyProtocol, Bool, ClassBuilder, Sel};
use objc2::{msg_send, sel};

use crate::callback;

const CLASS: &core::ffi::CStr = c"HarnessBrowserApplication";
const IVAR: &core::ffi::CStr = c"handling";

/// What made the application class impossible.
pub enum InstallError {
    OffMainThread,
    NoAppKit,
    Taken,
    NoProtocol { name: &'static core::ffi::CStr },
    NilApp,
    NotOurs,
}

impl Show for InstallError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::OffMainThread => out.str("NSApplication requires the main thread"),
            Self::NoAppKit => out.str("the Objective-C class NSApplication is not loaded (AppKit is not linked)"),
            Self::Taken => out.str("the Objective-C class HarnessBrowserApplication is already registered"),
            Self::NoProtocol { name } => out
                .str("the Objective-C protocol ")
                .str(name.to_str().unwrap_or("(not UTF-8)"))
                .str(" is not registered: the Chromium Embedded Framework must be loaded before app_class::install"),
            Self::NilApp => out.str("[HarnessBrowserApplication sharedApplication] returned nil"),
            Self::NotOurs => out.str("NSApp was made before app_class::install, so it is no HarnessBrowserApplication and CEF would refuse it"),
        };
    }
}

/// Only the installed application's main-thread methods access this ivar.
fn flag(this: &AnyObject) -> Option<&Cell<Bool>> {
    let _main = objc2::MainThreadMarker::new()?;
    let ivar = AnyClass::get(CLASS)?.instance_variable(IVAR)?;
    // SAFETY: these methods receive a live instance of the registered class. Its zero-initialized
    // Bool ivar has Cell<Bool>'s layout and is accessed only through this main-thread borrow.
    Some(unsafe { &*ivar.load_ptr::<Bool>(this).cast::<Cell<Bool>>() })
}

extern "C-unwind" fn is_handling(this: &AnyObject, _cmd: Sel) -> Bool {
    callback(Bool::NO, || flag(this).map_or(Bool::NO, Cell::get))
}

extern "C-unwind" fn set_handling(this: &AnyObject, _cmd: Sel, on: Bool) {
    callback((), || {
        if let Some(handling) = flag(this) {
            handling.set(on);
        }
    });
}

struct RestoreHandling<'a>(&'a Cell<Bool>, Bool);

impl Drop for RestoreHandling<'_> {
    fn drop(&mut self) {
        self.0.set(self.1);
    }
}

extern "C-unwind" fn send_event(this: &AnyObject, _cmd: Sel, event: *mut AnyObject) {
    callback((), || {
        if event.is_null() {
            return;
        }
        let Some(sup) = AnyClass::get(CLASS).and_then(AnyClass::superclass) else { return };
        let Some(handling) = flag(this) else { return };
        let _restore = RestoreHandling(handling, handling.replace(Bool::YES));
        // SAFETY: NSApplication's -sendEvent: with the live NSEvent passed by AppKit on the main thread.
        let _: () = unsafe { msg_send![super(this, sup), sendEvent: event] };
    });
}

/// Register `HarnessBrowserApplication` and make it the shared application.
///
/// # Errors
/// Called off the main thread, NSApplication or a CEF protocol missing, the class name taken, or
/// `NSApp` already something else.
pub fn install() -> Result<(), InstallError> {
    let _main = objc2::MainThreadMarker::new().ok_or(InstallError::OffMainThread)?;
    let ns_app = AnyClass::get(c"NSApplication").ok_or(InstallError::NoAppKit)?;
    let mut b = ClassBuilder::new(CLASS, ns_app).ok_or(InstallError::Taken)?;
    b.add_ivar::<Bool>(IVAR);
    let getter: extern "C-unwind" fn(_, _) -> _ = is_handling;
    let setter: extern "C-unwind" fn(_, _, _) = set_handling;
    let send: extern "C-unwind" fn(_, _, _) = send_event;
    // SAFETY: each function's signature is the selector's (BOOL getter, BOOL setter, void with one object).
    unsafe {
        b.add_method(sel!(isHandlingSendEvent), getter);
        b.add_method(sel!(setHandlingSendEvent:), setter);
        b.add_method(sel!(sendEvent:), send);
    }
    for name in [c"CrAppProtocol", c"CrAppControlProtocol"] {
        b.add_protocol(AnyProtocol::get(name).ok_or(InstallError::NoProtocol { name })?);
    }
    let cls = b.register();
    // SAFETY: +sharedApplication on our NSApplication subclass, on the main thread, before anything made NSApp.
    let app: Option<Retained<AnyObject>> = unsafe { msg_send![cls, sharedApplication] };
    let app = app.ok_or(InstallError::NilApp)?;
    // SAFETY: the retained application implements -isKindOfClass: with a Class argument and BOOL result.
    let is_ours: bool = unsafe { msg_send![&*app, isKindOfClass: cls] };
    if !is_ours {
        return Err(InstallError::NotOurs);
    }
    Ok(())
}
