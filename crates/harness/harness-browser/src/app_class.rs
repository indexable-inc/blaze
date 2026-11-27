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
use blaze_text::{Put, Show, Writes};
use objc2::runtime::{AnyClass, AnyObject, AnyProtocol, Bool, ClassBuilder, Sel};
use objc2::{msg_send, sel};

const CLASS: &core::ffi::CStr = c"HarnessBrowserApplication";
const IVAR: &core::ffi::CStr = c"handling";

/// What made the application class impossible.
pub enum InstallError {
    NoAppKit,
    Taken,
    NoProtocol { name: &'static core::ffi::CStr },
    NilApp,
    NotOurs,
}

impl Show for InstallError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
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

/// The `handling` ivar of the application object.
fn flag(this: &AnyObject) -> *mut Bool {
    let ivar = this.class().instance_variable(IVAR).expect("install added the handling ivar to HarnessBrowserApplication");
    // SAFETY: install added the ivar as a `Bool`; `this` is the live application object it belongs to.
    unsafe { ivar.load_ptr::<Bool>(this) }
}

extern "C-unwind" fn is_handling(this: &AnyObject, _cmd: Sel) -> Bool {
    // SAFETY: AppKit calls these on the main thread only; nothing else holds the ivar across a call.
    unsafe { flag(this).read() }
}

extern "C-unwind" fn set_handling(this: &AnyObject, _cmd: Sel, on: Bool) {
    // SAFETY: as in is_handling.
    unsafe { flag(this).write(on) };
}

extern "C-unwind" fn send_event(this: &AnyObject, _cmd: Sel, event: *mut AnyObject) {
    // SAFETY: as in is_handling; the pointer is not held across the superclass call.
    let was = unsafe { flag(this).replace(Bool::YES) };
    let sup = AnyClass::get(CLASS).and_then(AnyClass::superclass).expect("install registered HarnessBrowserApplication on NSApplication");
    // SAFETY: NSApplication's own -sendEvent: with the event AppKit handed us.
    let _: () = unsafe { msg_send![super(this, sup), sendEvent: event] };
    // SAFETY: as in is_handling.
    unsafe { flag(this).write(was) };
}

/// Register `HarnessBrowserApplication` and make it the shared application.
///
/// # Errors
/// NSApplication or one of CEF's protocols not found (the framework is not loaded), the class name taken, or
/// `NSApp` already something else.
pub fn install() -> Result<(), InstallError> {
    let ns_app = AnyClass::get(c"NSApplication").ok_or(InstallError::NoAppKit)?;
    let mut b = ClassBuilder::new(CLASS, ns_app).ok_or(InstallError::Taken)?;
    b.add_ivar::<Bool>(IVAR);
    // SAFETY: each function's signature is the selector's (BOOL getter, BOOL setter, void with one object).
    unsafe {
        b.add_method(sel!(isHandlingSendEvent), is_handling as extern "C-unwind" fn(_, _) -> _);
        b.add_method(sel!(setHandlingSendEvent:), set_handling as extern "C-unwind" fn(_, _, _));
        b.add_method(sel!(sendEvent:), send_event as extern "C-unwind" fn(_, _, _));
    }
    for name in [c"CrAppProtocol", c"CrAppControlProtocol"] {
        b.add_protocol(AnyProtocol::get(name).ok_or(InstallError::NoProtocol { name })?);
    }
    let cls = b.register();
    // SAFETY: +sharedApplication on our NSApplication subclass, on the main thread, before anything made NSApp.
    let app: *mut AnyObject = unsafe { msg_send![cls, sharedApplication] };
    if app.is_null() {
        return Err(InstallError::NilApp);
    }
    // SAFETY: a live object just returned.
    let is_ours: bool = unsafe { msg_send![&*app, isKindOfClass: cls] };
    if !is_ours {
        return Err(InstallError::NotOurs);
    }
    Ok(())
}
