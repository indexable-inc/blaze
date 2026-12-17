//! Where the Mac is: macOS's Core Location, asked by the host for the kernel ([`KernelUp::Location`]).
//!
//! The host is the one to ask because it is the one signed app bundle harness has: Core Location answers only an app
//! whose Info.plist says why it wants the place (`NSLocationUsageDescription`, scripts/cef.py), and macOS asks the
//! person about that app by name, once. Chromium's own geolocation is not the way: this embedded build never asks
//! Core Location (a page's `navigator.geolocation` waits until it times out), so the host asks it directly.
//!
//! One `CLLocationManager` on the UI thread (CEF's message loop on macOS is the main run loop, which is where Core
//! Location calls its delegate). A request joins the ones waiting; the manager is asked for one fix
//! (`requestLocation`), after the person's leave when macOS has not been told yet (`requestWhenInUseAuthorization`);
//! the fix, or the refusal, answers everyone waiting. A request waits at most [`WAIT`] and is then told what it was
//! waiting on. Nothing else is tried: no IP lookup, no last known place.
//!
//! The locator is the host's `locator` field (it was a thread-local). Core Location's delegate methods carry no user
//! pointer, so they reach it through `host::with`. Nothing here calls Core Location inside that borrow: Core Location
//! may call the delegate from inside a call into it.
//!
//! [`KernelUp::Location`]: harness_proto::browser::KernelUp::Location
use core::time::Duration;

use blaze_text::{Put, PutDisplay, Show, Writes};
use harness_proto::browser::KernelDown;
use objc2::encode::{Encode, Encoding};
use objc2::rc::Retained;
use objc2::runtime::{AnyClass, AnyObject, ClassBuilder, Sel};
use objc2::{msg_send, sel};

use crate::callback;
use harness_proto::OwnedVec;
use crate::host::{self, Al, Cmd, Host};

// SAFETY: framework linkage only, no foreign functions declared here.
#[link(name = "CoreLocation", kind = "framework")]
unsafe extern "C" {}

/// How long one request waits for a fix. Long enough for the person to answer macOS's question the first time.
pub const WAIT: Duration = Duration::from_secs(60);

/// `CLAuthorizationStatus`: not asked yet; then the two refusals; anything above is leave given.
const NOT_DETERMINED: i32 = 0;
const RESTRICTED: i32 = 1;
const DENIED: i32 = 2;
/// `kCLErrorLocationUnknown` and `kCLErrorDenied` (CLError.h).
const ERR_UNKNOWN: isize = 0;
const ERR_DENIED: isize = 1;

const SETTINGS: &str = "System Settings > Privacy & Security > Location Services";

/// `CLLocationCoordinate2D`: degrees.
#[repr(C)]
#[derive(Clone, Copy)]
struct Coordinate {
    latitude: f64,
    longitude: f64,
}

// SAFETY: CLLocationCoordinate2D is two doubles, latitude then longitude (CLLocation.h).
unsafe impl Encode for Coordinate {
    const ENCODING: Encoding = Encoding::Struct("CLLocationCoordinate2D", &[f64::ENCODING, f64::ENCODING]);
}

/// The host's Core Location state.
pub struct Locator {
    manager: Retained<AnyObject>,
    /// The manager holds its delegate weakly: this keeps it.
    _delegate: Retained<AnyObject>,
    /// Who waits for the fix: (connection, request).
    waiting: OwnedVec<(u64, u64), Al>,
    /// Count sleeping threads and queued timeout tasks even after an early fix.
    timers: usize,
    /// The person has been asked (once a host: macOS asks once, then the answer is in System Settings).
    asked: bool,
}

/// Why everyone waiting is refused.
enum Refusal {
    NoClass { name: &'static str },
    DelegateTaken,
    NilObject { name: &'static str },
    NotRunning,
    AtCapacity,
    DuplicateRequest,
    Spawn(std::io::Error),
    ServicesOff,
    Restricted,
    Denied,
    NoValidFix,
    Unplaced,
    CoreLocation(isize),
    Undetermined { secs: u64 },
    NoFix { secs: u64 },
}

impl Show for Refusal {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::NoClass { name } => out.str("the Objective-C class ").str(name).str(" is not loaded (Core Location is not linked)"),
            Self::NilObject { name } => out.str("Objective-C +new returned nil for ").str(name),
            Self::DelegateTaken => out.str("the Objective-C class HarnessBrowserLocationDelegate is already registered"),
            Self::NotRunning => out.str("the host is not running"),
            Self::AtCapacity => out.str("64 location timers are already outstanding"),
            Self::DuplicateRequest => out.str("a location request with this request ID is already waiting"),
            Self::Spawn(e) => out.str("spawning the thread that bounds the wait: ").put_display(e),
            Self::ServicesOff => out.str("Location Services is off for this Mac: turn it on in ").str(SETTINGS),
            Self::Restricted => out
                .str("this Mac's Location Services is restricted (a profile or parental control): Harness Browser may not use it (")
                .str(SETTINGS)
                .str(")"),
            Self::Denied => out.str("Harness Browser is not allowed to use Location Services: allow it in ").str(SETTINGS),
            Self::NoValidFix => out.str("Core Location answered with no valid fix"),
            Self::Unplaced => out.str("Core Location could not place this Mac right now (Wi-Fi off, or no network to place it by?)"),
            Self::CoreLocation(n) => out.str("Core Location failed with CLError ").int(*n),
            // Two causes look the same from here. locationd serves one running process per app (bundle id): while
            // another Harness Browser is connected to it (another harness daemon's host), this one's registration is
            // held back and macOS never asks ("another valid client with the same bundle id is connected", in
            // locationd's log).
            Self::Undetermined { secs } => out
                .str("macOS has not said whether Harness Browser may use Location Services, ")
                .int(*secs)
                .str(" s after being asked: answer its question (or allow it in ")
                .str(SETTINGS)
                .str("); if it asked nothing, another Harness Browser is running (another harness daemon's: `pgrep -fl 'MacOS/Harness Browser$'`) and macOS serves only one, so stop the other"),
            Self::NoFix { secs } => out.str("Core Location gave no fix within ").int(*secs).str(" s (Wi-Fi off, or no network to place it by?)"),
        };
    }
}

fn refuse(h: &Host, conn: u64, req: u64, why: &Refusal) {
    let error = blaze_text::text_in(h.alloc(), |out| out.str("where this Mac is: ").show(why));
    h.to_conn(conn, &KernelDown::Error { req: Some(req), error });
}

fn existing() -> Option<Retained<AnyObject>> {
    // An Objective-C object: `clone` retains it.
    host::with("looking up the locator", |h| h.locator.as_ref().map(|l| l.manager.clone())).flatten()
}

fn delegate_class() -> Result<&'static AnyClass, Refusal> {
    // Registration lasts for the process even if either subsequent +new returns nil.
    // Only reuse our own class, never a class registered by another library.
    static CLASS: std::sync::OnceLock<&AnyClass> = std::sync::OnceLock::new();
    if let Some(cls) = CLASS.get() {
        return Ok(*cls);
    }
    let ns_object = AnyClass::get(c"NSObject").ok_or(Refusal::NoClass { name: "NSObject" })?;
    let mut b = ClassBuilder::new(c"HarnessBrowserLocationDelegate", ns_object).ok_or(Refusal::DelegateTaken)?;
    let update: extern "C-unwind" fn(_, _, _, _) = did_update;
    let fail: extern "C-unwind" fn(_, _, _, _) = did_fail;
    let change: extern "C-unwind" fn(_, _, _) = did_change;
    // SAFETY: each function's signature is its selector's in CLLocationManagerDelegate (void; the manager, then an
    // NSArray of CLLocation, an NSError, or nothing).
    unsafe {
        b.add_method(sel!(locationManager:didUpdateLocations:), update);
        b.add_method(sel!(locationManager:didFailWithError:), fail);
        b.add_method(sel!(locationManagerDidChangeAuthorization:), change);
    }
    Ok(*CLASS.get_or_init(|| b.register()))
}

fn manager() -> Result<Retained<AnyObject>, Refusal> {
    if let Some(m) = existing() {
        return Ok(m);
    }
    let cls = AnyClass::get(c"CLLocationManager").ok_or(Refusal::NoClass { name: "CLLocationManager" })?;
    let delegate_cls = delegate_class()?;
    // SAFETY: +new on NSObject's subclass and on CLLocationManager, on the main thread (where a manager must be made:
    // its delegate is called on the run loop of the thread that made it).
    let (delegate, manager): (Option<Retained<AnyObject>>, Option<Retained<AnyObject>>) =
        unsafe { (msg_send![delegate_cls, new], msg_send![cls, new]) };
    let delegate = delegate.ok_or(Refusal::NilObject { name: "HarnessBrowserLocationDelegate" })?;
    let manager = manager.ok_or(Refusal::NilObject { name: "CLLocationManager" })?;
    // SAFETY: -setDelegate: with a live object the locator keeps; -setDesiredAccuracy: takes a double
    // (kCLLocationAccuracyBest is -1).
    unsafe {
        let _: () = msg_send![&*manager, setDelegate: &*delegate];
        let _: () = msg_send![&*manager, setDesiredAccuracy: -1.0f64];
    }
    let kept = manager.clone();
    host::with("keeping the locator", move |h| {
        h.locator = Some(Locator { manager: kept, _delegate: delegate, waiting: OwnedVec::new_in(h.alloc()), timers: 0, asked: false });
    })
    .ok_or(Refusal::NotRunning)?;
    Ok(manager)
}

/// The kernel's request `req` on connection `conn`: answered with the fix or the refusal, within [`WAIT`].
pub fn request(conn: u64, req: u64) {
    let manager = match manager() {
        Ok(m) => m,
        Err(e) => {
            host::with("refusing a location request", |h| refuse(h, conn, req, &e));
            return;
        }
    };
    let Some((first, poster)) = host::with("queueing a location request", |h| {
        let Some(l) = h.locator.as_mut() else {
            refuse(h, conn, req, &Refusal::NotRunning);
            return None;
        };
        if l.waiting.iter().any(|w| *w == (conn, req)) {
            refuse(h, conn, req, &Refusal::DuplicateRequest);
            return None;
        }
        if l.timers >= 64 {
            refuse(h, conn, req, &Refusal::AtCapacity);
            return None;
        }
        l.timers = l.timers.saturating_add(1);
        l.waiting.push((conn, req));
        Some((l.waiting.len() == 1, h.poster()))
    }).flatten() else {
        return;
    };
    let spawned = std::thread::Builder::new().name("harness-browser.location-wait".into()).spawn(move || {
        // Waits for: request `req`'s bound to pass (WAIT). The UI thread then answers it if no fix has.
        std::thread::sleep(WAIT);
        poster.post(Cmd::LocationWaited { conn, req });
    });
    if let Err(e) = spawned {
        host::with("releasing a failed location timer", |h| {
            if let Some(l) = &mut h.locator {
                l.timers = l.timers.saturating_sub(1);
            }
        });
        return fail(&Refusal::Spawn(e));
    }
    // One fix answers everyone: only the first of those waiting asks for it.
    if first {
        ask(&manager);
    }
}

/// Ask for the fix, or for the person's leave first, or refuse everyone waiting: by what macOS has been told.
fn ask(manager: &AnyObject) {
    // SAFETY: +locationServicesEnabled and -authorizationStatus (an int enum) on a live manager.
    let (on, status): (bool, i32) = unsafe { (msg_send![manager.class(), locationServicesEnabled], msg_send![manager, authorizationStatus]) };
    if !on {
        return fail(&Refusal::ServicesOff);
    }
    match status {
        NOT_DETERMINED => {
            let asked = host::with("asking for leave", |h| h.locator.as_mut().is_some_and(|l| core::mem::replace(&mut l.asked, true)));
            if asked == Some(false) {
                // SAFETY: -requestWhenInUseAuthorization on a live manager. macOS shows its question; the answer comes
                // as locationManagerDidChangeAuthorization:, which asks again.
                let _: () = unsafe { msg_send![manager, requestWhenInUseAuthorization] };
            }
        }
        RESTRICTED => fail(&Refusal::Restricted),
        DENIED => fail(&Refusal::Denied),
        // SAFETY: -requestLocation on a live, authorized manager: one fix, then locationManager:didUpdateLocations: or
        // locationManager:didFailWithError:.
        _ => unsafe { msg_send![manager, requestLocation] },
    }
}

/// Everyone waiting, taken from the locator.
fn take_waiting(h: &mut Host) -> OwnedVec<(u64, u64), Al> {
    let empty = OwnedVec::new_in(h.alloc());
    match h.locator.as_mut() {
        Some(l) => core::mem::replace(&mut l.waiting, empty),
        None => empty,
    }
}

/// Refuse everyone waiting.
fn fail(why: &Refusal) {
    host::with("refusing the location requests", |h| {
        for &(conn, req) in take_waiting(h).iter() {
            refuse(h, conn, req, why);
        }
    });
}

/// Request `req`'s bound passed ([`Cmd::LocationWaited`]): if it still waits, it is told what it waited on.
pub fn waited(conn: u64, req: u64) {
    let manager = host::with("ending a location wait", |h| {
        let l = h.locator.as_mut()?;
        l.timers = l.timers.saturating_sub(1);
        let n = l.waiting.len();
        l.waiting.retain(|w| *w != (conn, req));
        (l.waiting.len() != n).then(|| l.manager.clone())
    });
    let Some(Some(manager)) = manager else { return };
    // SAFETY: -authorizationStatus on a live manager.
    let status: i32 = unsafe { msg_send![&*manager, authorizationStatus] };
    let secs = WAIT.as_secs();
    let why = if status == NOT_DETERMINED { Refusal::Undetermined { secs } } else { Refusal::NoFix { secs } };
    host::with("answering a location wait", |h| refuse(h, conn, req, &why));
}

fn valid_fix(latitude: f64, longitude: f64, accuracy: f64, secs: f64) -> bool {
    latitude.is_finite()
        && (-90.0..=90.0).contains(&latitude)
        && longitude.is_finite()
        && (-180.0..=180.0).contains(&longitude)
        && accuracy.is_finite()
        && accuracy >= 0.0
        && secs.is_finite()
}

extern "C-unwind" fn did_update(_this: &AnyObject, _cmd: Sel, _manager: *mut AnyObject, locations: *mut AnyObject) {
    callback((), || {
        if locations.is_null() {
            return fail(&Refusal::NoValidFix);
        }
        // SAFETY: an NSArray of CLLocation, newest last (the delegate's contract); its getters return a struct of two
        // doubles, doubles, and an NSDate.
        let fix = unsafe {
            let last: Option<Retained<AnyObject>> = msg_send![&*locations, lastObject];
            last.and_then(|loc| {
                let at: Coordinate = msg_send![&*loc, coordinate];
                let accuracy: f64 = msg_send![&*loc, horizontalAccuracy];
                let altitude: f64 = msg_send![&*loc, altitude];
                let vertical: f64 = msg_send![&*loc, verticalAccuracy];
                let when: Option<Retained<AnyObject>> = msg_send![&*loc, timestamp];
                let when = when?;
                let secs: f64 = msg_send![&*when, timeIntervalSince1970];
                Some((at, accuracy, altitude, vertical, secs))
            })
        };
        // A negative or non-finite accuracy or out-of-range coordinate is not a valid fix.
        let Some((at, accuracy, altitude, vertical, secs)) = fix.filter(|f| valid_fix(f.0.latitude, f.0.longitude, f.1, f.4)) else {
            return fail(&Refusal::NoValidFix);
        };
        // Truncate in milliseconds before conversion. Rounding seconds to nanoseconds first
        // can advance a fix just below a millisecond boundary. Use only the integer field.
        let millis = (secs.max(0.0) * 1000.0).trunc();
        let at_ms = Duration::try_from_secs_f64(millis).map_or(u64::MAX, |whole| whole.as_secs());
        host::with("answering the location requests", |h| {
            for &(conn, req) in take_waiting(h).iter() {
                h.to_conn(
                    conn,
                    &KernelDown::Location {
                        req,
                        latitude: at.latitude,
                        longitude: at.longitude,
                        accuracy_m: accuracy,
                        altitude_m: (vertical.is_finite() && vertical > 0.0 && altitude.is_finite()).then_some(altitude),
                        at_ms,
                    },
                );
            }
        });
    });
}

extern "C-unwind" fn did_fail(_this: &AnyObject, _cmd: Sel, _manager: *mut AnyObject, error: *mut AnyObject) {
    callback((), || {
        // SAFETY: an NSError (the delegate's contract); -code is an NSInteger.
        let code: isize = if error.is_null() { -1 } else { unsafe { msg_send![&*error, code] } };
        fail(&match code {
            ERR_UNKNOWN => Refusal::Unplaced,
            ERR_DENIED => Refusal::Denied,
            n => Refusal::CoreLocation(n),
        });
    });
}

extern "C-unwind" fn did_change(_this: &AnyObject, _cmd: Sel, manager: *mut AnyObject) {
    callback((), || {
        // Called once when the manager is made, and again when the person answers: only someone waiting makes it ask.
        let anyone = host::with("checking the location requests", |h| h.locator.as_ref().is_some_and(|l| !l.waiting.is_empty()));
        if anyone == Some(true) && !manager.is_null() {
            // SAFETY: the live manager Core Location handed its delegate.
            ask(unsafe { &*manager });
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_fix_refuses_non_finite_and_out_of_range_values() {
        assert!(valid_fix(37.7749, -122.4194, 5.0, 1_700_000_000.0));
        assert!(!valid_fix(37.7749, -122.4194, f64::INFINITY, 1_700_000_000.0));
        assert!(!valid_fix(37.7749, -122.4194, -1.0, 1_700_000_000.0));
        assert!(!valid_fix(f64::NAN, -122.4194, 5.0, 1_700_000_000.0));
        assert!(!valid_fix(91.0, -122.4194, 5.0, 1_700_000_000.0));
        assert!(!valid_fix(37.7749, 181.0, 5.0, 1_700_000_000.0));
        assert!(!valid_fix(37.7749, -122.4194, 5.0, f64::INFINITY));
    }
}
