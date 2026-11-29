//! Places near a point: Apple Maps' own search (MapKit's `MKLocalSearch`), asked by the host for the kernel
//! ([`KernelUp::Places`]).
//!
//! "Coffee near me" is one question to the map the person already uses, answered in under a second with names,
//! addresses, phones and coordinates; without it an agent scrapes search pages for the same list. MapKit needs no key
//! from a native process. The host asks because it is the native process the kernel already talks to (location.rs).
//!
//! One search a request, on the UI thread (MapKit calls its completion handler on the main queue). The search object is
//! kept in the host's `searches` field (it was a thread-local) until its handler ran; MapKit always calls it, with
//! places or an error (its own network timeout). The kernel bounds its wait (cdp.ts `HOST_MS`). MapKit is called by
//! name through the Objective-C runtime, as location.rs calls Core Location.
//!
//! [`KernelUp::Places`]: harness_proto::browser::KernelUp::Places
use blaze_own::Vec;
use blaze_text::{Put, Show, Writes};
use block2::RcBlock;
use harness_proto::browser::{KernelDown, Place};
use objc2::encode::{Encode, Encoding};
use objc2::msg_send;
use objc2::rc::Retained;
use objc2::runtime::{AnyClass, AnyObject};
use objc2_foundation::NSString;

use crate::host::{self, Al, Host, Text};

#[link(name = "MapKit", kind = "framework")]
unsafe extern "C" {}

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

/// `MKCoordinateSpan`: degrees of latitude and of longitude.
#[repr(C)]
#[derive(Clone, Copy)]
struct Span {
    latitude: f64,
    longitude: f64,
}

// SAFETY: MKCoordinateSpan is an unnamed struct of two doubles (MKGeometry.h).
unsafe impl Encode for Span {
    const ENCODING: Encoding = Encoding::Struct("?", &[f64::ENCODING, f64::ENCODING]);
}

/// `MKCoordinateRegion`: a centre and the span around it.
#[repr(C)]
#[derive(Clone, Copy)]
struct Region {
    center: Coordinate,
    span: Span,
}

// SAFETY: MKCoordinateRegion is an unnamed struct of a centre and a span (MKGeometry.h).
unsafe impl Encode for Region {
    const ENCODING: Encoding = Encoding::Struct("?", &[Coordinate::ENCODING, Span::ENCODING]);
}

/// Metres in a degree of latitude.
const DEGREE_M: f64 = 111_320.0;
/// The most places one answer carries.
pub const MAX_PLACES: usize = 50;

/// Why a search was refused or failed.
enum Refusal<'q> {
    EmptyQuery,
    NoPlace { latitude: f64, longitude: f64, radius_m: f64 },
    NoMapKit,
    NeitherNor,
    Failed { query: &'q str, why: Why<'q> },
}

enum Why<'d> {
    Network,
    Throttled,
    TimedOut,
    Offline,
    Other { domain: &'d str, code: isize },
}

impl Show for Refusal<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::EmptyQuery => out.str("the query is empty"),
            Self::NoPlace { latitude, longitude, radius_m } => {
                out.str("near ").float(*latitude).str(", ").float(*longitude).str(" within ").float(*radius_m).str(" m is no place on Earth")
            }
            Self::NoMapKit => out.str("MapKit's MKLocalSearch is not loaded"),
            Self::NeitherNor => out.str("Apple Maps' search gave neither places nor an error"),
            Self::Failed { query, why } => {
                let out = out.str("Apple Maps' search for ").json_str(query).str(" failed: ");
                match why {
                    Why::Network => out.str("a network failure"),
                    Why::Throttled => out.str("Apple's servers are throttling this Mac's searches (wait a little)"),
                    Why::TimedOut => out.str("the request to Apple's servers timed out (a slow network)"),
                    Why::Offline => out.str("this Mac is offline"),
                    Why::Other { domain, code } => out.str(domain).str(" error ").int(*code),
                }
            }
        };
    }
}

fn refuse(h: &Host, conn: u64, req: u64, why: &Refusal<'_>) {
    let error = blaze_text::text_in(h.alloc(), |out| out.str("places: ").show(why));
    h.to_conn(conn, &KernelDown::Error { req: Some(req), error });
}

fn refuse_now(conn: u64, req: u64, why: &Refusal<'_>) {
    host::with("refusing a places request", |h| refuse(h, conn, req, why));
}

/// An `NSString` property of `obj` as text; empty when it has none.
///
/// # Safety
/// `obj` is a live object whose `sel` getter returns an NSString or nil.
unsafe fn text(obj: &AnyObject, sel: objc2::runtime::Sel, alloc: Al) -> Text {
    // A getter this object does not have is no text, never an exception: an unrecognised selector would end the host.
    // SAFETY: -respondsToSelector: on a live object.
    let has: bool = unsafe { msg_send![obj, respondsToSelector: sel] };
    if !has {
        eprintln!("harness-browser: places: {:?} has no -{}", obj.class().name(), sel.name().to_string_lossy());
        return Text::new_in(alloc);
    }
    // SAFETY: the caller's contract.
    let s: Option<Retained<NSString>> = unsafe { msg_send![obj, performSelector: sel] };
    let mut out = Text::new_in(alloc);
    if let Some(s) = s {
        // Foundation's own UTF-8 view of the string (no std String in between).
        out.push_str(&s.to_string());
    }
    out
}

/// The kernel's request `req` on connection `conn`: the places Apple Maps finds for `query` within `radius_m` of the
/// point, at most `limit` (and [`MAX_PLACES`]), as Maps ranks them.
pub fn request(conn: u64, req: u64, query: &str, latitude: f64, longitude: f64, radius_m: f64, limit: u32) {
    if query.trim().is_empty() {
        return refuse_now(conn, req, &Refusal::EmptyQuery);
    }
    if !(-90.0..=90.0).contains(&latitude) || !(-180.0..=180.0).contains(&longitude) || !(radius_m > 0.0) {
        return refuse_now(conn, req, &Refusal::NoPlace { latitude, longitude, radius_m });
    }
    let (Some(request_cls), Some(search_cls)) = (AnyClass::get(c"MKLocalSearchRequest"), AnyClass::get(c"MKLocalSearch")) else {
        return refuse_now(conn, req, &Refusal::NoMapKit);
    };
    let Some(alloc) = host::with("taking the host's allocator", |h| h.alloc()) else { return };
    let span = Span { latitude: 2.0 * radius_m / DEGREE_M, longitude: 2.0 * radius_m / (DEGREE_M * latitude.to_radians().cos().max(0.01)) };
    let region = Region { center: Coordinate { latitude, longitude }, span };
    // SAFETY: +new, the request's setters (an NSString, an MKCoordinateRegion by value), and MKLocalSearch's
    // designated initialiser with that request; all on the main thread.
    let search: Retained<AnyObject> = unsafe {
        let r: Retained<AnyObject> = msg_send![request_cls, new];
        let _: () = msg_send![&*r, setNaturalLanguageQuery: &*NSString::from_str(query)];
        let _: () = msg_send![&*r, setRegion: region];
        let objc_alloc: objc2::rc::Allocated<AnyObject> = msg_send![search_cls, alloc];
        msg_send![objc_alloc, initWithRequest: &*r]
    };
    // An Objective-C object: `clone` retains it for the host's table.
    let kept = search.clone();
    host::with("keeping a places search", move |h| h.searches.insert((conn, req), kept));
    let limit = (limit as usize).clamp(1, MAX_PLACES);
    let query = Text::from_str_in(query, alloc);
    let done = RcBlock::new(move |response: *mut AnyObject, error: *mut AnyObject| {
        // The search object is released outside the host's borrow.
        let finished = host::with("ending a places search", |h| h.searches.remove(&(conn, req)));
        drop(finished);
        if response.is_null() {
            if error.is_null() {
                return refuse_now(conn, req, &Refusal::NeitherNor);
            }
            // SAFETY: an NSError when there is no response (the handler's contract): -code is an NSInteger, -domain an
            // NSString.
            let (code, domain): (isize, Text) = unsafe { (msg_send![&*error, code], text(&*error, objc2::sel!(domain), alloc)) };
            // MKErrorPlacemarkNotFound (4): nothing matched, which is an answer, not a failure.
            if domain.as_str() == "MKErrorDomain" && code == 4 {
                host::with("answering a places request", |h| h.to_conn(conn, &KernelDown::Places { req, places: Vec::new_in(alloc) }));
                return;
            }
            let why = match (domain.as_str(), code) {
                ("MKErrorDomain", 2) => Why::Network,
                ("MKErrorDomain", 3) => Why::Throttled,
                ("NSURLErrorDomain", -1001) => Why::TimedOut,
                ("NSURLErrorDomain", -1009) => Why::Offline,
                (domain, code) => Why::Other { domain, code },
            };
            return refuse_now(conn, req, &Refusal::Failed { query: query.as_str(), why });
        }
        // SAFETY: an MKLocalSearchResponse; mapItems is an NSArray of MKMapItem, whose getters return NSStrings, an
        // NSURL and an MKPlacemark (each possibly nil), and the placemark's coordinate a struct of two doubles.
        let places = unsafe {
            let items: Retained<AnyObject> = msg_send![&*response, mapItems];
            let n: usize = msg_send![&*items, count];
            let mut out = Vec::with_capacity_in(n.min(limit), alloc);
            for i in 0..n.min(limit) {
                let item: Retained<AnyObject> = msg_send![&*items, objectAtIndex: i];
                let mark: Option<Retained<AnyObject>> = msg_send![&*item, placemark];
                let Some(mark) = mark else { continue };
                let at: Coordinate = msg_send![&*mark, coordinate];
                let url: Option<Retained<AnyObject>> = msg_send![&*item, url];
                // MKMapItem.identifier (macOS 15): an MKMapItemIdentifier, or nil; its identifierString is the id's text
                // (Swift's rawValue; Objective-C has no selector of that name).
                let ident: Option<Retained<AnyObject>> = msg_send![&*item, identifier];
                let category = text(&item, objc2::sel!(pointOfInterestCategory), alloc);
                out.push(Place {
                    id: ident.map_or_else(|| Text::new_in(alloc), |i| text(&i, objc2::sel!(identifierString), alloc)),
                    name: text(&item, objc2::sel!(name), alloc),
                    latitude: at.latitude,
                    longitude: at.longitude,
                    address: text(&mark, objc2::sel!(title), alloc),
                    phone: text(&item, objc2::sel!(phoneNumber), alloc),
                    url: url.map_or_else(|| Text::new_in(alloc), |u| text(&u, objc2::sel!(absoluteString), alloc)),
                    category: Text::from_str_in(category.as_str().trim_start_matches("MKPOICategory"), alloc),
                });
            }
            out
        };
        host::with("answering a places request", |h| h.to_conn(conn, &KernelDown::Places { req, places }));
    });
    // SAFETY: -startWithCompletionHandler: with a block of (MKLocalSearchResponse*, NSError*), called once on the main
    // queue; the search is kept in the host's searches until then.
    let _: () = unsafe { msg_send![&*search, startWithCompletionHandler: &*done] };
}
