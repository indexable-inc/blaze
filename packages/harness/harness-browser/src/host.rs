//! The host's state, owned by CEF's UI thread (the main thread): every view, every socket connection, the app's port,
//! the DevTools id table, the configuration. A [`Poster`] hands each command to a single CEF task.
//!
//! The one re-entrancy rule: CEF calls back synchronously (creating a browser asks for its view rect and screen info,
//! closing one may run `OnBeforeClose`, a DevTools message may be answered before the send returns), so no CEF call is
//! ever made inside [`with`]. Each step takes what it needs out of the host (a `Browser`, a `BrowserHost`, a message to
//! send), lets go, and then calls CEF.
//!
//! The one piece of global state is the thread-local [`HOST`]: CEF's tasks and handlers (`CefTask::Execute`, every
//! client handler, Core Location's delegate, MapKit's completion block) are called with no user pointer, so a callback
//! on the UI thread reaches the host only through it.
//!
//! Errors are typed ([`HostError`], [`PaintError`]); their text is made once, at the wire (an `Error` message, a CDP
//! error reply, a close reason), in the host's allocator.
use core::ffi::c_int;
use core::cell::RefCell;
use std::sync::RwLock;
use std::sync::mpsc::Sender;

use blaze_data::{Map, Value};
use blaze_json::{Duplicates, Limits, WriteOptions};
use blaze_own::{Arc, BTreeMap, BTreeSet, SharedAlloc};
use blaze_text::{Put, PutDisplay, Show, Writes};
use cef::*;
use harness_mach::{SendError, SendRight, Source};
use harness_proto::browser::{AppDown, KernelDown, KernelUp, ViewInfo};
use harness_proto::{OwnedVec, cbor, frame};
use objc2_metal::MTLTexture;

use crate::cdp_ids::{Asker, CdpIds, ClientId, HostAsk, HostRequestError, Incoming, OutgoingError};
use crate::disk::StdDisk;
use crate::ring::{Copy as Blit, Frames, Gpu, GpuError, Ring, Slot, Tex};
use crate::slots::{After, LatchError};
use crate::ui::Origin;
use crate::{handlers, kernel, manage};

/// The host's allocator: shared, because frames and commands cross from the socket threads to the UI thread. `main`
/// hands it from its `Heap` grant (`heap.shared()`); pass `.local()` where an `Alloc` is asked for.
pub type Al = SharedAlloc<'static>;
/// Text the host owns: a url, a reason, an error's words at the wire.
pub type Text = blaze_own::String<Al>;

/// A view's size when the opener names none, in points.
pub const DEFAULT_SIZE: [u32; 2] = [1280, 800];
const MAX_VIEWS: usize = 128;
// Bound metadata retained by queued opens and copied into view lists.
pub(crate) const MAX_OPEN_BYTES: usize = 256 * 1024;
/// Bound page titles copied into view lists on every `on_title_change`.
pub(crate) const MAX_TITLE_BYTES: usize = 16 * 1024;
/// Supported device scale factor range for offscreen viewports.
const MIN_SCALE: f32 = 0.25;
const MAX_SCALE: f32 = 8.0;
/// The scale a view renders at until the app says where it draws it (`AppUp::Resize`): CSS pixels, as headless
/// Chromium screenshots them.
pub const DEFAULT_SCALE: f32 = 1.0;
/// Frames per second of a view nobody watches (agents still screenshot it over CDP) and of one the app draws.
pub const FPS_IDLE: i32 = 10;
pub const FPS_WATCHED: i32 = 60;
/// How long views get to close on quit before the loop stops anyway.
pub const QUIT_GRACE_MS: i64 = 5_000;

/// DevTools JSON as serde_json read it: a repeated key keeps its last value.
const JSON: Limits = Limits { duplicates: Duplicates::LastWins, ..Limits::SHIPPED };

// ---------------------------------------------------------------- configuration

/// What the host was started with (main reads it from the environment; the process handler carries it to
/// [`start`]).
pub struct Config {
    /// Mach service name derived from the exact bytes of `HARNESS_HOME`.
    pub service: Text,
    /// `$HARNESS_HOME/browser`.
    pub dir: harness_proto::frame::Bytes<Al>,
    /// `HARNESS_DAEMON_PID`.
    pub daemon_pid: i32,
    pub alloc: Al,
}

// ---------------------------------------------------------------- the command queue

/// What other threads (and CEF callbacks that must not act in place) ask of the UI thread.
pub enum Cmd {
    /// A socket client said hello: its frames go to `tx`.
    Connected { conn: u64, tx: Arc<kernel::Replies, Al> },
    Kernel { conn: u64, msg: KernelUp<Al>, done: Sender<()> },
    /// A socket client is gone.
    Dropped { conn: u64, why: Text },
    /// A page asked for a new window (window.open, target=_blank): open it as a view of its own.
    OpenPopup { opener: u64, url: Text },
    /// The app's port died.
    AppGone,
    /// A location request's bound passed (location.rs): answer it if nothing has.
    LocationWaited { conn: u64, req: u64 },
    Quit { why: Text },
}

/// The one way into the UI thread from elsewhere: a clone goes to each thread that posts (the accept and connection
/// threads, the daemon watch, location's wait).
#[derive(Clone)]
pub struct Poster(Arc<RwLock<bool>, Al>);

impl Poster {
    fn new(alloc: Al) -> Self {
        Self(Arc::new_in(RwLock::new(false), alloc))
    }

    /// Ask the UI thread to run `cmd`. False once the host is stopping (the caller's thread should end).
    pub fn post(&self, cmd: Cmd) -> bool {
        // Keep CEF loaded through post_task *and* the local task's final Release.
        // Teardown takes the write lock before calling cef_shutdown on the UI thread.
        let Ok(stopped) = self.0.read() else { return false };
        if *stopped {
            return false;
        }
        // A rejected task drops its command and any dispatch acknowledgment with it.
        let mut task = handlers::drain_task(cmd, *Arc::allocator(&self.0));
        post_task(ThreadId::UI, Some(&mut task)) == 1
    }

    /// Exclude new posters and wait for in-flight CEF calls to release their tasks.
    fn stop_posting(&self) -> bool {
        let mut stopped = self.0.write().unwrap_or_else(|poison| poison.into_inner());
        !core::mem::replace(&mut *stopped, true)
    }

    /// Stop the message loop (once).
    pub fn stop_loop(&self, why: &str) {
        if self.stop_posting() {
            eprintln!("harness-browser: stopping: {why}");
            quit_message_loop();
        }
    }
}

/// Run one queued command (the drain task, on the UI thread), outside the host's borrow.
pub fn drain(cmd: Cmd) {
    if with("dispatching a command", |_| ()).is_some() {
        handle(cmd);
    }
}

/// The host's poster, for a step on the UI thread that hands one to a thread (location's wait).
pub fn poster() -> Option<Poster> {
    with("taking the host's poster", |h| h.poster.clone())
}

/// The host's allocator, for a CEF callback that makes text before it hands it over. None when the host is not
/// running.
pub fn alloc() -> Option<Al> {
    with("taking the host's allocator", |h| h.alloc)
}

// ---------------------------------------------------------------- errors

/// What a host step refused, naming the view, the url or the connection.
pub enum HostError {
    NotRunning { view: u64 },
    NoView { view: u64 },
    NoBrowser { view: u64 },
    NoBrowserHost { view: u64 },
    UiView { conn: u64, act: &'static str, view: u64, url: Text },
    InvalidSize { w: u32, h: u32, url: Text },
    TooManyViews,
    OpenTooLong,
    InvalidUrl,
    TooManyWaiters { view: u64 },
    /// A UI view's url has no origin it can be held to (ui.rs's words; its error borrows the url).
    UiUrl { shown: Text },
    Quitting { why: Text, url: Text },
    OpenNotRunning { url: Text },
    CreateRefused { view: u64, url: Text },
    NewNoHost { view: u64, url: Text },
    ObserverRefused { view: u64, url: Text },
    ClosedWhileOpening { view: u64, url: Text },
    HostRequest(HostRequestError),
    SendRefused { method: &'static str, view: u64, url: Text },
    HelloTwice { conn: u64 },
    AttachNone { conn: u64, view: u64 },
    CloseNone { conn: u64, view: u64 },
    CdpNone { conn: u64, view: u64 },
    NotAttached { conn: u64, view: u64 },
    Outgoing(OutgoingError),
    InvalidResize { view: u64, w: u32, h: u32, scale: f32 },
    Latch { view: u64, error: LatchError },
    NotUi { view: u64, url: Text },
    PostNotJson { view: u64, url: Text, error: blaze_json::Error },
    NoMainFrame { view: u64, url: Text },
}

impl Show for HostError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::NotRunning { view } => out.str("view ").int(*view).str(": the host is not running"),
            Self::NoView { view } => out.str("there is no view ").int(*view),
            Self::NoBrowser { view } => out.str("view ").int(*view).str(" has no browser yet"),
            Self::NoBrowserHost { view } => out.str("view ").int(*view).str("'s browser has no host"),
            Self::UiView { conn, act, view, url } => out
                .str("connection ")
                .int(*conn)
                .str(" cannot ")
                .str(act)
                .str(" view ")
                .int(*view)
                .str(" (")
                .str(url)
                .str("): it is a UI view, the app's own page"),
            Self::InvalidSize { w, h, url } => out.str("a view ").int(*w).str("x").int(*h).str(" points at ").str(url).str(" is outside the texture size range"),
            Self::TooManyViews => out.str("the host already has ").int(MAX_VIEWS).str(" open views"),
            Self::OpenTooLong => out.str("view URL and owner exceed ").int(MAX_OPEN_BYTES).str(" bytes"),
            Self::InvalidUrl => out.str("view URL contains a NUL byte"),
            Self::TooManyWaiters { view } => out.str("128 requests already await view ").int(*view),
            Self::UiUrl { shown } => out.str(shown),
            Self::Quitting { why, url } => out.str("the host is quitting (").str(why).str("): no view opens for ").str(url),
            Self::OpenNotRunning { url } => out.str("opening ").str(url).str(": the host is not running"),
            Self::CreateRefused { view, url } => out.str("CEF refused to create view ").int(*view).str("'s browser at ").str(url).str(" (cef.log says why)"),
            Self::NewNoHost { view, url } => out.str("view ").int(*view).str("'s new browser at ").str(url).str(" has no host"),
            Self::ObserverRefused { view, url } => out.str("CEF refused a DevTools observer on view ").int(*view).str(" (").str(url).str(")"),
            Self::ClosedWhileOpening { view, url } => out.str("view ").int(*view).str(" (").str(url).str(") closed while it was being opened"),
            Self::HostRequest(e) => out.show(e),
            Self::SendRefused { method, view, url } => out.str("CEF refused to send ").str(method).str(" to view ").int(*view).str(" (").str(url).str(")"),
            Self::HelloTwice { conn } => out.str("connection ").int(*conn).str(" sent hello twice"),
            Self::AttachNone { conn, view } => out.str("connection ").int(*conn).str(" cannot attach to view ").int(*view).str(": there is no such view"),
            Self::CloseNone { conn, view } => out.str("connection ").int(*conn).str(" closed view ").int(*view).str(", which does not exist"),
            Self::CdpNone { conn, view } => out.str("connection ").int(*conn).str(" sent a CDP message to view ").int(*view).str(", which does not exist"),
            Self::NotAttached { conn, view } => out.str("connection ").int(*conn).str(" is not attached to view ").int(*view).str(" (send attach first)"),
            Self::Outgoing(e) => out.show(e),
            Self::InvalidResize { view, w, h, scale } => {
                out.str("the app resized view ").int(*view).str(" to ").int(*w).str("x").int(*h).str(" points at scale ").float(*scale).str(": invalid texture size")
            }
            Self::Latch { view, error } => out.str("view ").int(*view).str(": ").show(error),
            Self::NotUi { view, url } => out.str("the app posted to view ").int(*view).str(" (").str(url).str("), which is not a UI view"),
            Self::PostNotJson { view, url, error } => {
                out.str("the app posted text that is not JSON to UI view ").int(*view).str(" (").str(url).str("): ").put_display(error)
            }
            Self::NoMainFrame { view, url } => out.str("UI view ").int(*view).str(" (").str(url).str(") has no main frame"),
        };
    }
}

/// Why a message did not reach the app.
pub enum ToAppError {
    NoApp,
    Send(SendError),
}

impl Show for ToAppError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::NoApp => out.str("no app is linked"),
            Self::Send(e) => out.show(e),
        };
    }
}

/// Why a paint did not reach the app.
pub enum PaintError {
    Format { view: u64, format: Text },
    NoSurface { view: u64 },
    NoRing { view: u64 },
    BadSlot { view: u64, slot: u8 },
    Gpu { view: u64, doing: &'static str, error: GpuError },
    Port { view: u64, error: harness_mach::Error },
    Ring { view: u64, generation: u32, w: u32, h: u32, error: ToAppError },
    Frame { view: u64, seq: u64, error: ToAppError },
}

impl Show for PaintError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Format { view, format } => out.str("view ").int(*view).str(" painted in ").str(format).str("; the ring takes only BGRA_8888"),
            Self::NoSurface { view } => out.str("view ").int(*view).str("'s paint carried a null or oversized IOSurface"),
            Self::NoRing { view } => out.str("view ").int(*view).str(" has no ring for its frame"),
            Self::BadSlot { view, slot } => out.str("view ").int(*view).str(" has no ring slot ").int(*slot),
            Self::Gpu { view, doing, error } => out.str("view ").int(*view).str("'s ").str(doing).str(": ").show(error),
            Self::Port { view, error } => out.str("view ").int(*view).str("'s ring surfaces as ports: ").show(error),
            Self::Ring { view, generation, w, h, error } => out
                .str("sending view ")
                .int(*view)
                .str("'s ring ")
                .int(*generation)
                .str(" (")
                .int(*w)
                .str("x")
                .int(*h)
                .str("): ")
                .show(error),
            Self::Frame { view, seq, error } => out.str("sending view ").int(*view).str("'s frame ").int(*seq).str(": ").show(error),
        };
    }
}

/// What is wrong with a UI view's binding call.
enum BindingError {
    NotJson(blaze_json::Error),
    NoPayload { params: Text },
}

impl Show for BindingError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::NotJson(e) => out.str("a DevTools event that is not JSON: ").put_display(e),
            Self::NoPayload { params } => out.str("its ").str(BINDING).str(" call carried no string payload: ").str(params),
        };
    }
}

/// What made the host unable to start.
pub enum StartError {
    Gpu(GpuError),
    Kernel(kernel::KernelError),
    CheckIn { service: Text, error: harness_mach::Error },
    Source { service: Text, error: harness_mach::Error },
    Watch(crate::parent::WatchError),
    Borrowed(core::cell::BorrowMutError),
    MissingHost,
}

impl Show for StartError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Gpu(e) => out.show(e),
            Self::Kernel(e) => out.show(e),
            Self::CheckIn { service, error } => out.str("checking in the Mach service ").str(service).str(": ").show(error),
            Self::Source { service, error } => out.str("draining the Mach service ").str(service).str(": ").show(error),
            Self::Watch(e) => out.show(e),
            Self::Borrowed(error) => out.str("the host was borrowed during start: ").put_display(error),
            Self::MissingHost => out.str("the host disappeared during start"),
        };
    }
}

// ---------------------------------------------------------------- the state

/// Who waits for a view's `Opened`.
#[derive(Clone, Copy)]
enum Waiter {
    Kernel { conn: u64, req: u64 },
    App { req: u64 },
}

/// One view (named Page so it never reads as `cef::View`).
pub struct Page {
    browser: Option<Browser>,
    /// Keeps the DevTools observer registered; dropped with the page.
    _observer: Option<Registration>,
    info: ViewInfo<Al>,
    /// The connection that opened it: closing that connection closes the view, unless `keep`.
    opener: Option<u64>,
    keep: bool,
    /// The connections its CDP events go to.
    attached: BTreeSet<u64, Al>,
    waiters: OwnedVec<Waiter, Al>,
    watched: bool,
    frames: Frames,
    /// Why it is closing, once something closed it.
    closing: Option<Text>,
    /// A UI view's lock and first url (README.md, "UI views"); None for every other view.
    ui: Option<UiPage>,
}

/// What a UI view keeps: the url it was opened at (loaded once its binding is in, named in its errors) and that url's
/// origin, which it never leaves.
struct UiPage {
    url: Text,
    origin: Origin<Al>,
    /// The host has loaded `url` (its binding is in): until then nothing may navigate the view.
    loaded: bool,
}

/// The binding a UI view's documents get: `window.harnessPost(string)`.
pub const BINDING: &str = "harnessPost";

pub struct Host {
    dir: harness_proto::frame::Bytes<Al>,
    alloc: Al,
    poster: Poster,
    gpu: Gpu,
    // A rejected Dropped task must not keep a writer thread or connection permit alive.
    conns: BTreeMap<u64, blaze_own::arc::Weak<kernel::Replies, Al>, Al>,
    pages: BTreeMap<u64, Page, Al>,
    queued_popups: usize,
    next_view: u64,
    cdp: CdpIds<Al>,
    app: Option<SendRight>,
    /// The Mach service's receive source (dropping it cancels it).
    _source: Option<Source>,
    quitting: Option<Text>,
    /// Location's state (was location.rs's `LOCATOR` thread-local); None until the first request.
    pub locator: Option<crate::location::Locator>,
    /// The MapKit searches under way (was places.rs's `SEARCHES` thread-local).
    pub searches: BTreeMap<(u64, u64), objc2::rc::Retained<objc2::runtime::AnyObject>, Al>,
    /// The manage window, if open (was manage.rs's `OPEN` thread-local).
    pub manage: Option<manage::Open>,
    // Last to drop, after the views, Mach source and connections.
    _socket: kernel::SocketGuard,
}

thread_local! {
    static HOST: RefCell<Option<Host>> = const { RefCell::new(None) };
}

/// Run `f` on the host. None before start or after teardown, or when called from inside another step (a CEF call
/// made while the host was borrowed, which breaks the rule in the module doc): that is reported, naming `what`.
pub fn with<R>(what: &str, f: impl FnOnce(&mut Host) -> R) -> Option<R> {
    HOST.with(|h| {
        let Ok(mut g) = h.try_borrow_mut() else {
            eprintln!("harness-browser: {what} ran inside another host step (a CEF call made while the host was borrowed); it was not handled");
            return None;
        };
        g.as_mut().map(f)
    })
}

// ---------------------------------------------------------------- sending

/// Send `msg` to connection `conn`, from a step that is not the host's own (location.rs: Core Location's callbacks).
pub fn answer(conn: u64, msg: &KernelDown<Al>) {
    with("an answer to a connection", |h| h.to_conn(conn, msg));
}

/// A DevTools error reply to the client's `id`, keys in sorted order (serde_json's bytes).
pub(crate) fn cdp_error(id: ClientId, message: &str, alloc: Al) -> Text {
    blaze_text::text_in(alloc, |out| out.str(r#"{"error":{"code":-32000,"message":"#).json_str(message).str(r#"},"id":"#).show(&id).str("}"))
}

/// The client's own id in a CDP message it sent, when it has a numeric one (so a refusal can be CDP-shaped).
fn client_id(message: &str, alloc: Al) -> Option<ClientId> {
    match blaze_json::read_in(message.as_bytes(), JSON, alloc).ok()?.get("id")? {
        Value::Int(n) => Some(ClientId::Int(*n)),
        Value::Float(f) => Some(ClientId::Float(*f)),
        Value::Null | Value::Bool(_) | Value::Text(_) | Value::Bytes(_) | Value::List(_) | Value::Map(_) => None,
    }
}

/// `v` as compact JSON text, for an error's words.
fn json_text(v: &Value<Al>, alloc: Al) -> Text {
    match blaze_json::to_string_in(v, WriteOptions::COMPACT, alloc) {
        Ok(t) => t,
        // A value read from JSON always writes back; this names the one that did not instead of hiding it.
        Err(_) => Text::from_str_in("(a value JSON cannot carry)", alloc),
    }
}

/// Send to the app. A dead port clears it (and posts [`Cmd::AppGone`] for the watches it had).
fn send_app(app: &mut Option<SendRight>, poster: &Poster, msg: &AppDown<Al>, ports: &[&SendRight], alloc: Al) -> Result<(), ToAppError> {
    let Some(port) = app.as_ref() else { return Err(ToAppError::NoApp) };
    let r = port.send(cbor::encode(msg, alloc).as_slice(), ports, alloc.local());
    if let Err(SendError::Dead) = r {
        *app = None;
        poster.post(Cmd::AppGone);
    }
    r.map_err(ToAppError::Send)
}

impl Host {
    /// The host's allocator.
    pub fn alloc(&self) -> Al {
        self.alloc
    }

    /// The host's poster (a clone goes to a thread that will post back).
    pub fn poster(&self) -> Poster {
        self.poster.clone()
    }

    /// `e`'s words in the host's allocator, for the wire.
    pub fn shown(&self, e: &impl Show) -> Text {
        blaze_text::text_in(self.alloc, |out| out.show(e))
    }

    pub(crate) fn to_conn(&self, conn: u64, msg: &KernelDown<Al>) {
        self.send_kernel(conn, msg, None);
    }

    fn send_kernel(&self, conn: u64, msg: &KernelDown<Al>, id: Option<ClientId>) {
        if let Some(tx) = self.conns.get(&conn).and_then(|c| c.upgrade()) {
            tx.send(kernel::frame(msg, id, self.alloc));
        }
    }

    fn to_all(&self, msg: &KernelDown<Al>) {
        let mut peers = self.conns.values().filter_map(|c| c.upgrade());
        let Some(first) = peers.next() else { return };
        let f = kernel::frame(msg, None, self.alloc);
        for tx in peers {
            tx.send(match &f {
                Ok(bytes) => frame::Bytes::try_from_slice_in(bytes.as_slice(), self.alloc).map_err(frame::FrameError::Allocation),
                Err(error) => Err(*error),
            });
        }
        first.send(f);
    }

    /// Send a message (no ports) to the app if one is linked; a failure other than "none linked" is reported.
    fn to_app(&mut self, msg: &AppDown<Al>) {
        if self.app.is_none() {
            return;
        }
        if let Err(e) = send_app(&mut self.app, &self.poster, msg, &[], self.alloc) {
            eprintln!("harness-browser: sending {} to the app: {}", app_kind(msg), blaze_text::Shown(&e));
        }
    }

    fn app_error(&mut self, req: Option<u64>, error: Text) {
        eprintln!("harness-browser: app request refused: {}", error.as_str());
        self.to_app(&AppDown::Error { req, error });
    }

    /// Every view's info, in view order. The proto's `ViewInfo` has no `try_clone_in`: `clone` copies in its own
    /// allocator (the report lists it).
    fn views(&self) -> OwnedVec<ViewInfo<Al>, Al> {
        let mut out = OwnedVec::with_capacity_in(self.pages.len().min(MAX_VIEWS), self.alloc);
        out.extend(self.pages.values().map(|p| p.info.clone()));
        out
    }

    /// The views a socket client sees: all but the UI views, which are the app's alone.
    fn kernel_views(&self) -> OwnedVec<ViewInfo<Al>, Al> {
        let mut out = OwnedVec::new_in(self.alloc);
        out.extend(self.pages.values().filter(|p| p.ui.is_none()).map(|p| p.info.clone()));
        out
    }

    /// Why connection `conn` may not `act` on view `view`: it is a UI view (None: it may, or there is no such view).
    fn kernel_refused(&self, conn: u64, act: &'static str, view: u64) -> Option<HostError> {
        let ui = self.pages.get(&view)?.ui.as_ref()?;
        Some(HostError::UiView { conn, act, view, url: ui.url.clone_in(self.alloc) })
    }

    fn views_changed(&mut self) {
        let views = self.views();
        self.to_app(&AppDown::Views { views });
    }

    fn answer(&mut self, w: Waiter, r: Result<ViewInfo<Al>, Text>) {
        match (w, r) {
            (Waiter::Kernel { conn, req }, Ok(view)) => self.to_conn(conn, &KernelDown::Opened { req, view }),
            (Waiter::Kernel { conn, req }, Err(error)) => self.to_conn(conn, &KernelDown::Error { req: Some(req), error }),
            (Waiter::App { req }, Ok(v)) => self.to_app(&AppDown::Opened { req, view: v.view }),
            (Waiter::App { req }, Err(error)) => self.app_error(Some(req), error),
        }
    }

    /// The page's browser host, cloned out to call outside the borrow.
    fn browser_host(&self, view: u64) -> Result<BrowserHost, HostError> {
        let p = self.pages.get(&view).ok_or(HostError::NoView { view })?;
        let b = p.browser.as_ref().ok_or(HostError::NoBrowser { view })?;
        b.host().ok_or(HostError::NoBrowserHost { view })
    }

    /// The page's browser: a CEF reference (refcounted handle), so `clone` here takes a reference, not a copy.
    fn browser(&self, view: u64) -> Result<Browser, HostError> {
        let p = self.pages.get(&view).ok_or(HostError::NoView { view })?;
        p.browser.clone().ok_or(HostError::NoBrowser { view })
    }

    /// Reset watches before changing frame rates outside the host borrow.
    fn reset_watches(&mut self) -> OwnedVec<BrowserHost, Al> {
        let mut hosts = OwnedVec::new_in(self.alloc);
        for page in self.pages.values_mut() {
            if page.watched {
                page.watched = false;
                page.frames.ring = None;
                hosts.extend(page.browser.as_ref().and_then(|browser| browser.host()));
            }
        }
        hosts
    }
}

fn app_kind(msg: &AppDown<Al>) -> &'static str {
    match msg {
        AppDown::Hello { .. } => "hello",
        AppDown::Views { .. } => "views",
        AppDown::Ring { .. } => "a ring",
        AppDown::Frame { .. } => "a frame",
        AppDown::Cursor { .. } => "a cursor",
        AppDown::ImeRect { .. } => "an IME rect",
        AppDown::Opened { .. } => "opened",
        AppDown::Closed { .. } => "closed",
        AppDown::Extensions { .. } => "extensions",
        AppDown::Message { .. } => "a UI view's message",
        AppDown::Link { .. } => "a UI view's link",
        AppDown::Error { .. } => "an error",
    }
}

/// The browser host of `view`, or the error naming it (taken out of the host; call CEF on it afterwards).
pub fn host_of(view: u64) -> Result<BrowserHost, HostError> {
    with("looking up a view", |h| h.browser_host(view)).unwrap_or(Err(HostError::NotRunning { view }))
}

/// The browser of `view` (as [`host_of`]).
pub fn browser_of(view: u64) -> Result<Browser, HostError> {
    with("looking up a view", |h| h.browser(view)).unwrap_or(Err(HostError::NotRunning { view }))
}

// ---------------------------------------------------------------- start and teardown

/// Start serving (CEF's `OnContextInitialized`): the socket, the Mach service, the daemon watch, then the ready line.
/// Any failure prints `harness-browser failed: <why>` on stdout (the daemon reads it) and exits 1.
pub fn start(cfg: Config) {
    if let Err(e) = try_start(cfg) {
        let e = blaze_text::Shown(&e);
        println!("harness-browser failed: {e}");
        eprintln!("harness-browser failed: {e}");
        std::process::exit(1);
    }
    use std::io::Write;
    let mut stdout = std::io::stdout().lock();
    if let Err(error) = writeln!(stdout, "harness-browser ready pid={}", std::process::id()).and_then(|()| stdout.flush()) {
        eprintln!("harness-browser: reporting readiness: {error}");
        std::process::exit(1);
    }
}

fn try_start(config: Config) -> Result<(), StartError> {
    let Config { service, dir, daemon_pid, alloc } = config;
    let gpu = Gpu::new().map_err(StartError::Gpu)?;
    let (listener, socket) = kernel::bind(dir.as_slice()).map_err(StartError::Kernel)?;
    let poster = Poster::new(alloc);
    HOST.with(|h| {
        *h.try_borrow_mut().map_err(StartError::Borrowed)? = Some(Host {
            dir,
            alloc,
            poster: poster.clone(),
            gpu,
            conns: BTreeMap::new_in(alloc),
            pages: BTreeMap::new_in(alloc),
            queued_popups: 0,
            next_view: 1,
            cdp: CdpIds::new(alloc),
            app: None,
            _source: None,
            quitting: None,
            locator: None,
            searches: BTreeMap::new_in(alloc),
            manage: None,
            _socket: socket,
        });
        Ok::<(), StartError>(())
    })?;
    kernel::serve(listener, poster.clone(), alloc).map_err(StartError::Kernel)?;
    let port = harness_mach::RecvPort::check_in(&service).map_err(|error| StartError::CheckIn { service: service.clone_in(alloc), error })?;
    let handler: harness_mach::Handler = blaze_own::Box::new_in(crate::app_link::on_msg, alloc.local());
    let source = Source::on_main_queue(port, handler, alloc.local()).map_err(|error| StartError::Source { service, error })?;
    HOST.with(|h| {
        let mut state = h.try_borrow_mut().map_err(StartError::Borrowed)?;
        state.as_mut().ok_or(StartError::MissingHost)?._source = Some(source);
        Ok::<(), StartError>(())
    })?;
    crate::parent::watch(daemon_pid, poster, alloc).map_err(StartError::Watch)
}

/// After the message loop: drop every view and the Mach source, and remove the socket.
pub fn teardown() {
    let host = HOST.with(|h| h.try_borrow_mut().map(|mut state| state.take()));
    let host = match host {
        Ok(Some(host)) => host,
        Ok(None) => return,
        Err(error) => {
            eprintln!("harness-browser: host borrowed during teardown: {error}");
            return;
        }
    };
    // The panic path in shutdown_step can bypass Poster::stop_loop.
    host.poster.stop_posting();
    if !host.pages.is_empty() {
        let open = blaze_text::text_in(host.alloc, |out| host.pages.keys().fold(out, |out, v| out.str(" ").int(*v)));
        eprintln!("harness-browser: {} view(s) still open at teardown:{}", host.pages.len(), open.as_str());
    }
    drop(host);
}

// ---------------------------------------------------------------- commands

fn handle(cmd: Cmd) {
    match cmd {
        Cmd::Connected { conn, tx } => {
            // A rejected disconnect can leave views behind. Collect only on hello,
            // then release the host borrow before closing any CEF browsers.
            let Some(gone) = with("finding disconnected clients", |h| {
                let mut gone = OwnedVec::new_in(h.alloc);
                for (id, replies) in h.conns.iter() {
                    if replies.strong_count() == 0 {
                        gone.push(*id);
                    }
                }
                gone
            }) else {
                return;
            };
            for &id in gone.iter() {
                dropped(id, "its reader ended");
            }
            with("a connection's hello", |h| {
                h.conns.insert(conn, Arc::downgrade(&tx));
            });
        }
        Cmd::Kernel { conn, msg, done } => {
            kernel_msg(conn, msg);
            if done.send(()).is_err() {
                eprintln!("harness-browser: connection {conn} stopped waiting for command dispatch");
            }
        }
        Cmd::Dropped { conn, why } => dropped(conn, why.as_str()),
        Cmd::OpenPopup { opener, url } => open_popup(opener, url),
        Cmd::AppGone => app_gone(),
        Cmd::LocationWaited { conn, req } => crate::location::waited(conn, req),
        Cmd::Quit { why } => shutdown_step(|| quit(why)),
    }
}

/// What opens a view.
pub struct OpenSpec {
    pub url: Text,
    pub owner: Option<Text>,
    pub size: [u32; 2],
    pub opener: Option<u64>,
    pub keep: bool,
    pub attached: BTreeSet<u64, Al>,
    pub waiter: Option<WaiterSpec>,
    /// A UI view (the app's `AppUp::Open { ui: true }`).
    pub ui: bool,
}

/// Who an opened view answers.
pub enum WaiterSpec {
    Kernel { conn: u64, req: u64 },
    App { req: u64 },
}

/// `{}` as a DevTools params object.
fn no_params(alloc: Al) -> Value<Al> {
    Value::Map(Map::new_in(alloc))
}

/// Truncate `s` to at most `max_bytes` bytes on a valid UTF-8 character boundary.
pub(crate) fn truncate_utf8(s: &str, max_bytes: usize) -> &str {
    if s.len() <= max_bytes {
        return s;
    }
    let mut end = max_bytes;
    while end > 0 && !s.is_char_boundary(end) {
        end = end.saturating_sub(1);
    }
    s.get(..end).unwrap_or("")
}

/// CEF takes signed point dimensions and the offscreen Metal texture must fit in pixels.
fn valid_size([w, h]: [u32; 2], scale: f32) -> bool {
    if !scale.is_finite() || !(MIN_SCALE..=MAX_SCALE).contains(&scale) {
        return false;
    }
    let max_dim = crate::ring::MAX_TEXTURE_DIM;
    let fits = |n: u32| {
        if n == 0 || n > max_dim || i32::try_from(n).is_err() {
            return false;
        }
        let pixels = (f64::from(n) * f64::from(scale)).ceil();
        (1.0..=f64::from(max_dim)).contains(&pixels)
    };
    let scaled = |n: u32| (f64::from(n) * f64::from(scale)).ceil();
    let max_pixels = u32::try_from(harness_mach::iosurface::MAX_FRAME_PIXELS).unwrap_or(u32::MAX);
    fits(w) && fits(h) && scaled(w) * scaled(h) <= f64::from(max_pixels)
}

/// Open a view: the page goes in the table first (CEF asks for its rect while it creates the browser), then the
/// browser, its DevTools observer, and the `Target.getTargetInfo` whose answer gives the waiter its `Opened`.
///
/// A UI view's browser is made at its url, and its DevTools session is sent `Runtime.enable` and
/// `Runtime.addBinding { name: "harnessPost" }` at once; the binding's answer loads its url again ([`devtools`]). So
/// the binding is in that document before any of its script runs. The first load may have no binding: the page draws
/// nothing without it (packages/harness/web), and the reload replaces it.
///
/// # Errors
/// CEF refused the browser or the observer, naming the view and the url; a UI view at a url that is not `file://`,
/// `http://` or `https://`. The waiter is not answered (the caller answers the error).
pub fn open(spec: OpenSpec) -> Result<u64, HostError> {
    let Some(alloc) = alloc() else { return Err(HostError::OpenNotRunning { url: spec.url }) };
    if spec.url.len().saturating_add(spec.owner.as_ref().map_or(0, |owner| owner.len())) > MAX_OPEN_BYTES {
        return Err(HostError::OpenTooLong);
    }
    if spec.url.as_str().contains('\0') {
        return Err(HostError::InvalidUrl);
    }
    if !valid_size(spec.size, DEFAULT_SCALE) {
        let [w, h] = spec.size;
        return Err(HostError::InvalidSize { w, h, url: spec.url });
    }
    let ui = if spec.ui {
        let origin = Origin::of(spec.url.as_str(), alloc).map_err(|e| HostError::UiUrl { shown: blaze_text::text_in(alloc, |out| out.show(&e)) })?;
        Some(UiPage { url: spec.url.clone_in(alloc), origin, loaded: false })
    } else {
        None
    };
    let url = spec.url.clone_in(alloc);
    let is_ui = spec.ui;
    let view = with("opening a view", |h| {
        if let Some(why) = &h.quitting {
            return Err(HostError::Quitting { why: why.clone_in(alloc), url: spec.url.clone_in(alloc) });
        }
        if h.pages.len() >= MAX_VIEWS {
            return Err(HostError::TooManyViews);
        }
        let view = h.next_view;
        h.next_view = h.next_view.wrapping_add(1);
        let mut waiters = OwnedVec::with_capacity_in(1, alloc);
        match spec.waiter {
            Some(WaiterSpec::Kernel { conn, req }) => waiters.push(Waiter::Kernel { conn, req }),
            Some(WaiterSpec::App { req }) => waiters.push(Waiter::App { req }),
            None => {}
        }
        h.pages.insert(
            view,
            Page {
                browser: None,
                _observer: None,
                info: ViewInfo {
                    view,
                    target: Text::new_in(alloc),
                    url: spec.url,
                    title: Text::new_in(alloc),
                    loading: true,
                    can_back: false,
                    can_forward: false,
                    owner: spec.owner,
                    size: spec.size,
                    scale: DEFAULT_SCALE,
                    ui: ui.is_some(),
                },
                opener: spec.opener,
                keep: spec.keep,
                attached: spec.attached,
                waiters,
                watched: false,
                frames: Frames::default(),
                closing: None,
                ui,
            },
        );
        Ok(view)
    })
    .unwrap_or_else(|| Err(HostError::OpenNotRunning { url: url.clone_in(alloc) }))?;
    // A UI view starts at its page too: a browser made with no url has no renderer to answer the Runtime domain, and
    // one made on about:blank turns the load of a file:// page into a new window. Its binding comes with the reload
    // once the binding is in (the function's doc); the page draws nothing until it has the binding.
    let fail = |e: HostError| {
        let gone = with("a view that failed to open", |h| h.pages.remove(&view));
        drop(gone);
        Err(e)
    };
    let info = WindowInfo { windowless_rendering_enabled: 1, shared_texture_enabled: 1, runtime_style: RuntimeStyle::ALLOY, ..Default::default() };
    let settings = BrowserSettings { windowless_frame_rate: FPS_IDLE, ..Default::default() };
    let mut client = handlers::view_client(view);
    let Some(browser) = browser_host_create_browser_sync(Some(&info), Some(&mut client), Some(&CefString::from(url.as_str())), Some(&settings), None, None) else {
        return fail(HostError::CreateRefused { view, url });
    };
    let Some(bhost) = browser.host() else {
        return fail(HostError::NewNoHost { view, url });
    };
    let mut observer = handlers::devtools_observer(view);
    let Some(reg) = bhost.add_dev_tools_message_observer(Some(&mut observer)) else {
        bhost.close_browser(1);
        return fail(HostError::ObserverRefused { view, url });
    };
    // The host's own requests, in the order the session runs them: a UI view's Runtime.enable (bindingCalled is a
    // Runtime event) and its binding first, then the target id every view's opener waits for.
    let asks = with("a new view's own DevTools requests", |h| {
        let page = h.pages.get_mut(&view)?;
        // A CEF reference: `clone` takes one more.
        page.browser = Some(browser.clone());
        page._observer = Some(reg);
        let mut enable = None;
        let mut bind = None;
        if is_ui {
            let mut binding = Map::new_in(alloc);
            binding.insert(Text::from_str_in("name", alloc), Value::Text(Text::from_str_in(BINDING, alloc)));
            enable = Some(("Runtime.enable", h.cdp.host_request(view, HostAsk::RuntimeEnable, "Runtime.enable", no_params(alloc))));
            bind = Some(("Runtime.addBinding", h.cdp.host_request(view, HostAsk::AddBinding, "Runtime.addBinding", Value::Map(binding))));
        }
        let target = Some(("Target.getTargetInfo", h.cdp.host_request(view, HostAsk::TargetInfo, "Target.getTargetInfo", no_params(alloc))));
        Some([enable, bind, target])
    })
    .flatten();
    // Closed while it was being made (its OnBeforeClose already took the page).
    let Some(asks) = asks else { return Err(HostError::ClosedWhileOpening { view, url }) };
    for (method, ask) in asks.into_iter().flatten() {
        let ask = match ask {
            Ok(ask) => ask,
            Err(e) => {
                close(view, blaze_text::text_in(alloc, |out| out.show(&e)));
                return Err(HostError::HostRequest(e));
            }
        };
        if bhost.send_dev_tools_message(Some(ask.as_bytes())) != 1 {
            close(
                view,
                blaze_text::text_in(alloc, |out| out.str("CEF refused the host's ").str(method).str(" for view ").int(view).str(" (").str(url.as_str()).str(")")),
            );
            return Err(HostError::SendRefused { method, view, url });
        }
    }
    with("a new view", |h| h.views_changed());
    Ok(view)
}

/// Close `view` (its `OnBeforeClose` takes it out of the table and tells everyone, with `why`).
pub fn close(view: u64, why: Text) {
    let b = with("closing a view", |h| {
        let page = h.pages.get_mut(&view)?;
        page.closing.get_or_insert(why);
        page.browser.clone()
    })
    .flatten();
    if let Some(host) = b.and_then(|b| b.host()) {
        // Forced: an off-screen view has nowhere to show a beforeunload prompt.
        host.close_browser(1);
    }
}

fn kernel_msg(conn: u64, msg: KernelUp<Al>) {
    let refuse = |h: &Host, req: Option<u64>, e: &HostError| h.to_conn(conn, &KernelDown::Error { req, error: h.shown(e) });
    match msg {
        KernelUp::Hello { .. } => {
            with("a second hello", |h| refuse(h, None, &HostError::HelloTwice { conn }));
        }
        KernelUp::Open { req, url, owner, size, keep } => {
            let Some(alloc) = alloc() else { return };
            let mut attached = BTreeSet::new_in(alloc);
            attached.insert(conn);
            let spec = OpenSpec {
                url,
                owner,
                size: size.unwrap_or(DEFAULT_SIZE),
                opener: Some(conn),
                keep,
                attached,
                waiter: Some(WaiterSpec::Kernel { conn, req }),
                ui: false,
            };
            if let Err(e) = open(spec) {
                with("an open refused", |h| refuse(h, Some(req), &e));
            }
        }
        KernelUp::Attach { req, view } => {
            with("attach", |h| {
                if let Some(e) = h.kernel_refused(conn, "attach to", view) {
                    return refuse(h, Some(req), &e);
                }
                let Some(p) = h.pages.get_mut(&view) else {
                    return refuse(h, Some(req), &HostError::AttachNone { conn, view });
                };
                if p.info.target.is_empty() && p.waiters.len() >= 128 {
                    return refuse(h, Some(req), &HostError::TooManyWaiters { view });
                }
                p.attached.insert(conn);
                if p.info.target.is_empty() {
                    p.waiters.push(Waiter::Kernel { conn, req });
                } else {
                    let info = p.info.clone();
                    h.to_conn(conn, &KernelDown::Opened { req, view: info });
                }
            });
        }
        KernelUp::Cdp { view, message } => cdp(conn, view, message.as_str()),
        KernelUp::Close { view } => {
            let refused = with("close", |h| {
                let e = match h.kernel_refused(conn, "close", view) {
                    Some(e) => e,
                    None if h.pages.contains_key(&view) => return None,
                    None => HostError::CloseNone { conn, view },
                };
                refuse(h, None, &e);
                Some(())
            });
            if let Some(None) = refused {
                if let Some(alloc) = alloc() {
                    close(view, blaze_text::text_in(alloc, |out| out.str("connection ").int(conn).str(" closed it")));
                }
            }
        }
        KernelUp::Views { req } => {
            with("views", |h| {
                let views = h.kernel_views();
                h.to_conn(conn, &KernelDown::Views { req, views });
            });
        }
        KernelUp::Extensions { req } => {
            with("extensions", |h| match crate::extensions::list(&mut StdDisk, h.dir.as_slice(), h.alloc) {
                Ok(extensions) => h.to_conn(conn, &KernelDown::Extensions { req, extensions }),
                Err(e) => h.to_conn(conn, &KernelDown::Error { req: Some(req), error: h.shown(&e) }),
            });
        }
        KernelUp::Location { req } => crate::location::request(conn, req),
        KernelUp::Places { req, query, latitude, longitude, radius_m, limit } => {
            crate::places::request(conn, req, query.as_str(), latitude, longitude, radius_m, limit);
        }
        KernelUp::Manage { req, url } => {
            let r = manage::open(url.as_ref().map(|u| u.as_str()));
            with("manage", |h| match r {
                Ok(()) => h.to_conn(conn, &KernelDown::Done { req }),
                Err(e) => h.to_conn(conn, &KernelDown::Error { req: Some(req), error: h.shown(&e) }),
            });
        }
    }
}

fn cdp(conn: u64, view: u64, message: &str) {
    let refuse = |h: &mut Host, e: &HostError| {
        // CDP-shaped when the client's id can be read, so its client fails that one call.
        let error = h.shown(e);
        match client_id(message, h.alloc) {
            Some(id) => h.send_kernel(conn, &KernelDown::Cdp { view, message: cdp_error(id, error.as_str(), h.alloc) }, Some(id)),
            None => h.to_conn(conn, &KernelDown::Error { req: None, error }),
        }
    };
    let out = with("a CDP message", |h| {
        let attached = match (h.pages.get(&view), h.kernel_refused(conn, "send CDP messages to", view)) {
            (None, _) => Err(HostError::CdpNone { conn, view }),
            (Some(_), Some(e)) => Err(e),
            (Some(p), None) if !p.attached.contains(&conn) => Err(HostError::NotAttached { conn, view }),
            (Some(_), None) => Ok(()),
        };
        let r = attached
            .and_then(|()| h.browser_host(view))
            .and_then(|bh| h.cdp.outgoing(view, conn, message).map(|(id, text)| (bh, id, text)).map_err(HostError::Outgoing));
        match r {
            Ok(x) => Some(x),
            Err(e) => {
                refuse(h, &e);
                None
            }
        }
    })
    .flatten();
    let Some((bh, id, text)) = out else { return };
    if bh.send_dev_tools_message(Some(text.as_bytes())) != 1 {
        with("a CDP message CEF refused", |h| {
            if let Some(Asker::Conn { id: client, .. }) = h.cdp.cancel(id) {
                let why = blaze_text::text_in(h.alloc, |out| out.str("view ").int(view).str("'s browser refused the DevTools message"));
                h.send_kernel(conn, &KernelDown::Cdp { view, message: cdp_error(client, why.as_str(), h.alloc) }, Some(client));
            }
        });
    }
}

fn dropped(conn: u64, why: &str) {
    let Some(Some((close_these, alloc))) = with("a dropped connection", |h| {
        // A later hello may have already handled this disconnect.
        h.conns.remove(&conn)?;
        h.cdp.forget_conn(conn);
        let mut theirs = OwnedVec::new_in(h.alloc);
        for (v, p) in h.pages.iter_mut() {
            p.attached.remove(&conn);
            p.waiters.retain(|w| !matches!(w, Waiter::Kernel { conn: c, .. } if *c == conn));
            if p.opener == Some(conn) && !p.keep {
                theirs.push(*v);
            }
        }
        Some((theirs, h.alloc))
    }) else {
        return;
    };
    for &v in close_these.iter() {
        close(v, blaze_text::text_in(alloc, |out| out.str("connection ").int(conn).str(", which opened it, dropped (").str(why).str(")")));
    }
}

fn open_popup(opener: u64, url: Text) {
    let spec = with("a page's popup", |h| {
        h.queued_popups = h.queued_popups.saturating_sub(1);
        let p = h.pages.get(&opener)?;
        Some(OpenSpec {
            url: url.clone_in(h.alloc),
            owner: Some(blaze_text::text_in(h.alloc, |out| out.str("popup:").int(opener))),
            size: p.info.size,
            opener: p.opener,
            keep: p.keep,
            attached: p.attached.clone_in(h.alloc),
            waiter: None,
            // A UI view's popups never open (popup_requested sends them to the app as links).
            ui: false,
        })
    })
    .flatten();
    let Some(spec) = spec else {
        eprintln!("harness-browser: view {opener} opened {} as a popup, but view {opener} is gone", url.as_str());
        return;
    };
    if let Err(e) = open(spec) {
        with("a popup refused", |h| {
            let error = blaze_text::text_in(h.alloc, |out| out.str("view ").int(opener).str("'s popup ").str(url.as_str()).str(": ").show(&e));
            // app_error logs it too.
            h.app_error(None, error);
        });
    }
}

fn app_gone() {
    let hosts = with("the app's port died", |h| {
        eprintln!("harness-browser: the app's Mach port died; its watches are dropped");
        h.app = None;
        h.reset_watches()
    });
    for bh in hosts.iter().flatten() {
        bh.set_windowless_frame_rate(FPS_IDLE);
    }
}

/// A panic while arming or running the final timer leaves no further chance to stop the loop.
pub fn shutdown_step(step: impl FnOnce()) {
    if crate::callback(None, || Some(step())).is_none() {
        quit_message_loop();
    }
}

/// Quit: close every view, and stop the loop once they are gone or [`QUIT_GRACE_MS`] passed.
pub fn quit(why: Text) {
    let browsers = with("quit", |h| {
        if h.quitting.is_some() {
            return None;
        }
        let alloc = h.alloc;
        let mut browsers = OwnedVec::new_in(alloc);
        for p in h.pages.values_mut() {
            p.closing.get_or_insert_with(|| blaze_text::text_in(alloc, |out| out.str("the host is stopping: ").str(why.as_str())));
            // CEF references.
            browsers.extend(p.browser.clone());
        }
        h.quitting = Some(why.clone_in(alloc));
        Some((browsers, h.poster.clone(), alloc))
    })
    .flatten();
    let Some((browsers, poster, alloc)) = browsers else { return };
    // Either close can reenter the host or panic, even when there are no views.
    let mut t = handlers::force_quit_task();
    if post_delayed_task(ThreadId::UI, Some(&mut t), QUIT_GRACE_MS) != 1 {
        return poster.stop_loop(blaze_text::text_in(alloc, |out| out.str(why.as_str()).str(" (the grace timer could not be posted)")).as_str());
    }
    manage::close();
    if browsers.is_empty() {
        return poster.stop_loop(why.as_str());
    }
    for b in browsers.iter() {
        if let Some(h) = b.host() {
            h.close_browser(1);
        }
    }
}

/// The grace period ran out.
pub fn force_quit() {
    let Some((why, poster)) = with("force quit", |h| {
        let why = blaze_text::text_in(h.alloc, |out| {
            h.pages.keys().fold(out.str("views"), |out, v| out.str(" ").int(*v)).str(" did not close within ").int(QUIT_GRACE_MS).str(" ms of quitting")
        });
        (why, h.poster.clone())
    }) else {
        return;
    };
    poster.stop_loop(why.as_str());
}

// ---------------------------------------------------------------- CEF's callbacks, per view

/// A DevTools message from view `view`'s browser (the observer, on the UI thread). The bytes are only valid during
/// the call: everything is decided and sent before it returns.
pub fn devtools(view: u64, message: &[u8]) {
    /// What the message leaves to do once the host has let go.
    enum Then {
        Close(Text),
        /// A UI view's binding is in: load its page.
        Load(Browser, Text),
    }
    let then = with("a DevTools message", |h| {
        let alloc = h.alloc;
        let r = h.cdp.incoming(view, message);
        match r {
            Err(e) => {
                eprintln!("harness-browser: {}", blaze_text::Shown(&e));
                None
            }
            Ok(Incoming::Orphan { .. }) => None,
            Ok(Incoming::Event) => {
                let p = h.pages.get(&view)?;
                // A UI view has no connection to hear its events (none can attach); its one event of use is a call of
                // its binding, which goes to the app.
                if let Some(u) = &p.ui {
                    match binding_call(message, alloc) {
                        Ok(Some(msg)) => h.to_app(&AppDown::Message { view, msg }),
                        Ok(None) => {}
                        Err(e) => {
                            let error = blaze_text::text_in(alloc, |out| out.str("UI view ").int(view).str(" (").str(u.url.as_str()).str("): ").show(&e));
                            h.app_error(None, error);
                        }
                    }
                    return None;
                }
                // `incoming` read it as JSON, so it is UTF-8.
                let Ok(text) = core::str::from_utf8(message) else {
                    eprintln!("harness-browser: view {view} sent a DevTools event that is not UTF-8; it was not handed on");
                    return None;
                };
                let msg = KernelDown::Cdp { view, message: Text::from_str_in(text, alloc) };
                for c in p.attached.iter() {
                    h.to_conn(*c, &msg);
                }
                None
            }
            Ok(Incoming::Answer { asker: Asker::Conn { conn, id }, message, .. }) => {
                h.send_kernel(conn, &KernelDown::Cdp { view, message }, Some(id));
                None
            }
            Ok(Incoming::Answer { asker: Asker::Host(ask @ (HostAsk::RuntimeEnable | HostAsk::AddBinding)), value, .. }) => {
                let p = h.pages.get(&view)?;
                let url = p.ui.as_ref().map_or_else(|| p.info.url.clone_in(alloc), |u| u.url.clone_in(alloc));
                let method = if ask == HostAsk::AddBinding { "Runtime.addBinding" } else { "Runtime.enable" };
                if let Some(err) = value.get("error") {
                    // Without its binding a UI view cannot talk to the app: it closes, saying why.
                    let err = json_text(err, alloc);
                    return Some(Then::Close(blaze_text::text_in(alloc, |out| {
                        out.str("UI view ").int(view).str(" (").str(url.as_str()).str("): the host's ").str(method).str(" failed: ").str(err.as_str())
                    })));
                }
                if ask != HostAsk::AddBinding {
                    return None;
                }
                let b = p.browser.clone()?;
                if let Some(u) = h.pages.get_mut(&view).and_then(|p| p.ui.as_mut()) {
                    u.loaded = true;
                }
                Some(Then::Load(b, url))
            }
            Ok(Incoming::Answer { asker: Asker::Host(HostAsk::TargetInfo), value, .. }) => {
                let target = value.get("result").and_then(|r| r.get("targetInfo")).and_then(|t| t.get("targetId")).and_then(Value::as_str).map(|t| Text::from_str_in(t, alloc));
                let p = h.pages.get_mut(&view)?;
                let waiters = core::mem::replace(&mut p.waiters, OwnedVec::new_in(alloc));
                match target {
                    Some(t) => {
                        p.info.target = t;
                        let info = p.info.clone();
                        for &w in waiters.iter() {
                            h.answer(w, Ok(info.clone()));
                        }
                        h.views_changed();
                        None
                    }
                    None => {
                        let got = json_text(&value, alloc);
                        let why = blaze_text::text_in(alloc, |out| out.str("view ").int(view).str("'s Target.getTargetInfo gave no targetId: ").str(got.as_str()));
                        for &w in waiters.iter() {
                            h.answer(w, Err(why.clone_in(alloc)));
                        }
                        Some(Then::Close(why))
                    }
                }
            }
        }
    })
    .flatten();
    match then {
        None => {}
        Some(Then::Close(why)) => close(view, why),
        Some(Then::Load(b, url)) => match b.main_frame() {
            Some(f) => f.load_url(Some(&CefString::from(url.as_str()))),
            None => {
                let Some(alloc) = alloc() else { return };
                let why = blaze_text::text_in(alloc, |out| out.str("UI view ").int(view).str(" has no main frame to load ").str(url.as_str()).str(" in"));
                close(view, why);
            }
        },
    }
}

/// The payload of a DevTools event if it is a call of a UI view's binding (`Runtime.bindingCalled` named
/// [`BINDING`]); None for any other event.
///
/// # Errors
/// A `Runtime.bindingCalled` for the binding with no string payload.
fn binding_call(message: &[u8], alloc: Al) -> Result<Option<Text>, BindingError> {
    let e = blaze_json::read_in(message, JSON, alloc).map_err(BindingError::NotJson)?;
    let params = e.get("params");
    let named = params.and_then(|p| p.get("name")).and_then(Value::as_str);
    if e.get("method").and_then(Value::as_str) != Some("Runtime.bindingCalled") || named != Some(BINDING) {
        return Ok(None);
    }
    match params.and_then(|p| p.get("payload")).and_then(Value::as_str) {
        Some(p) => Ok(Some(Text::from_str_in(p, alloc))),
        None => Err(BindingError::NoPayload { params: params.map_or_else(|| Text::from_str_in("null", alloc), |p| json_text(p, alloc)) }),
    }
}

/// `OnBeforeClose`: the view is gone. Everyone hears why; its pending requests and waiters are answered.
pub fn closed(view: u64) {
    let after = with("a view closing", |h| {
        let alloc = h.alloc;
        let mut page = h.pages.remove(&view)?;
        let why = page.closing.take().unwrap_or_else(|| Text::from_str_in("the page closed itself", alloc));
        for &a in h.cdp.forget_view(view).iter() {
            if let Asker::Conn { conn, id } = a {
                let words = blaze_text::text_in(alloc, |out| out.str("view ").int(view).str(" closed before answering: ").str(why.as_str()));
                h.send_kernel(conn, &KernelDown::Cdp { view, message: cdp_error(id, words.as_str(), alloc) }, Some(id));
            }
        }
        for w in page.waiters.iter().copied() {
            h.answer(w, Err(blaze_text::text_in(alloc, |out| out.str("view ").int(view).str(" closed before it opened: ").str(why.as_str()))));
        }
        // Socket clients never saw a UI view.
        if page.ui.is_none() {
            h.to_all(&KernelDown::Closed { view, why: why.clone_in(alloc) });
        }
        h.to_app(&AppDown::Closed { view, why });
        h.views_changed();
        let quit = h.quitting.as_ref().filter(|_| h.pages.is_empty()).map(|q| q.clone_in(alloc));
        Some((page, quit, h.poster.clone()))
    })
    .flatten();
    if let Some((page, quit, poster)) = after {
        // The browser and the observer's registration are released here, outside the borrow.
        drop(page);
        if let Some(why) = quit {
            poster.stop_loop(why.as_str());
        }
    }
}

/// The renderer of `view` ended: the view is closed, saying so.
pub fn renderer_gone(view: u64, status: TerminationStatus, code: c_int, words: &str) {
    let Some(alloc) = alloc() else { return };
    let why = blaze_text::text_in(alloc, |out| {
        let out = out.str("its renderer ended (").put_display(&format_args!("{status:?}")).str(", code ").int(code);
        if words.is_empty() { out.str(")") } else { out.str(": ").str(words).str(")") }
    });
    eprintln!("harness-browser: view {view}: {}", why.as_str());
    close(view, why);
}

fn valid_popup_url(url: &str) -> bool {
    url.len() <= MAX_OPEN_BYTES && !url.contains('\0')
}

/// A page asked for a new window: it opens as a view of its own (posted, so it is made outside CEF's callback). A UI
/// view's never opens: it goes to the app as a link ([`ui_link`]).
pub fn popup_requested(opener: u64, url: &str) {
    if !valid_popup_url(url) {
        eprintln!("harness-browser: view {opener}'s popup URL exceeds {MAX_OPEN_BYTES} bytes or contains a NUL byte");
        return;
    }
    let Some((alloc, poster)) = with("a popup request", |h| (h.alloc, h.poster.clone())) else { return };
    if is_ui(opener) {
        return ui_link(opener, Text::from_str_in(url, alloc));
    }
    // CEF may deliver a burst of requests before the first posted task runs.
    if with("queueing a popup", |h| {
        if h.pages.len().saturating_add(h.queued_popups) >= MAX_VIEWS {
            return false;
        }
        h.queued_popups = h.queued_popups.saturating_add(1);
        true
    }) != Some(true) {
        eprintln!("harness-browser: view {opener}'s popup exceeds the view limit");
        return;
    }
    if !poster.post(Cmd::OpenPopup { opener, url: Text::from_str_in(url, alloc) }) {
        with("releasing a rejected popup", |h| h.queued_popups = h.queued_popups.saturating_sub(1));
        eprintln!("harness-browser: view {opener}'s popup {url} is not opened: the host is stopping");
    }
}

/// The view's rect in points (CEF wants it non-empty).
pub fn view_rect(view: u64) -> Option<Rect> {
    screen(view).map(|(_, rect)| rect)
}

/// The view's scale and rect.
pub fn screen(view: u64) -> Option<(f32, Rect)> {
    with("screen_info", |h| {
        let p = h.pages.get(&view)?;
        let [w, h] = p.info.size;
        let (Ok(width), Ok(height)) = (i32::try_from(w.max(1)), i32::try_from(h.max(1))) else { return None };
        Some((p.info.scale, Rect { x: 0, y: 0, width, height }))
    })
    .flatten()
}

/// Url, title or loading changed: `f` is handed the view's info and the host's allocator (for new text).
pub fn info_changed(view: u64, f: impl FnOnce(&mut ViewInfo<Al>, Al)) {
    with("a view's url, title or loading state", |h| {
        let alloc = h.alloc;
        if let Some(p) = h.pages.get_mut(&view) {
            f(&mut p.info, alloc);
            h.views_changed();
        }
    });
}

pub fn cursor(view: u64, shape: &str) {
    with("a cursor change", |h| {
        if h.pages.get(&view).is_some_and(|p| p.watched) {
            let shape = Text::from_str_in(shape, h.alloc);
            h.to_app(&AppDown::Cursor { view, shape });
        }
    });
}

/// CEF uses signed integer coordinates. Truncate within range and saturate at either edge.
pub(crate) fn cef_coordinate(value: f64) -> i32 {
    if value.is_nan() {
        return 0;
    }
    if value <= f64::from(i32::MIN) {
        return i32::MIN;
    }
    if value >= f64::from(i32::MAX) {
        return i32::MAX;
    }
    // At 2^52 the spacing of f64 values is one, so the fraction bits hold the exact magnitude.
    const BASE: f64 = 4_503_599_627_370_496.0;
    let bits = (BASE + value.abs().trunc()).to_bits() - BASE.to_bits();
    let magnitude = i32::try_from(bits).unwrap_or(i32::MAX);
    if value < 0.0 { -magnitude } else { magnitude }
}

// A span of three signed coordinates fits in 34 bits. Accumulate exact
// 16-bit limbs so rounding to wire precision happens only on the last addition.
fn points(v: i64) -> f32 {
    let [a, b, c, d, e, f, g, h] = v.to_be_bytes();
    let high = f32::from(i16::from_be_bytes([a, b])) * 65_536.0 + f32::from(u16::from_be_bytes([c, d]));
    let mid = high * 65_536.0 + f32::from(u16::from_be_bytes([e, f]));
    mid * 65_536.0 + f32::from(u16::from_be_bytes([g, h]))
}

pub fn ime_rect(view: u64, bounds: &[Rect]) {
    let Some(first) = bounds.first() else { return };
    // Both the far edges and the span between opposite signed coordinates can exceed i32.
    let (mut x0, mut y0) = (first.x, first.y);
    let (mut x1, mut y1) = (i64::MIN, i64::MIN);
    for r in bounds {
        x0 = x0.min(r.x);
        y0 = y0.min(r.y);
        x1 = x1.max(i64::from(r.x) + i64::from(r.width));
        y1 = y1.max(i64::from(r.y) + i64::from(r.height));
    }
    with("an IME range change", |h| {
        if h.pages.get(&view).is_some_and(|p| p.watched) {
            let (x, y) = (i64::from(x0), i64::from(y0));
            h.to_app(&AppDown::ImeRect { view, x: points(x), y: points(y), w: points((x1 - x).max(0)), h: points((y1 - y).max(0)) });
        }
    });
}

/// `OnPopupShow`: a hidden popup's pixels are dropped and the view repainted without it.
pub fn popup_show(view: u64, show: bool) {
    let repaint = with("a popup shown or hidden", |h| {
        let p = h.pages.get_mut(&view)?;
        p.frames.popup.shown = show;
        if show {
            return None;
        }
        p.frames.popup.tex = None;
        h.browser_host(view).ok()
    })
    .flatten();
    if let Some(bh) = repaint {
        bh.invalidate(PaintElementType::VIEW);
    }
}

/// `OnPopupSize`: the popup's rect in view points, kept in pixels.
pub fn popup_size(view: u64, r: &Rect) {
    with("a popup's size", |h| {
        if let Some(p) = h.pages.get_mut(&view) {
            let s = p.info.scale;
            let px = |v: i32| cef_coordinate(f64::from((points(i64::from(v)) * s).round()));
            p.frames.popup.rect = (px(r.x), px(r.y), px(r.width).max(0).unsigned_abs(), px(r.height).max(0).unsigned_abs());
        }
    });
}

/// `OnAcceleratedPaint`: copy CEF's surface into the ring (or the popup texture) and tell the app.
///
/// CEF owns the IOSurface only for this callback. Both blit paths import it on demand and finish synchronously.
pub fn paint(view: u64, popup: bool, paint: handlers::Paint<'_>) {
    let info = paint.info();
    let surface = info.shared_texture_io_surface;
    let format = info.format;
    let after = with("a paint", |h| {
        let Host { pages, gpu, app, poster, alloc, .. } = h;
        let alloc = *alloc;
        let Some(p) = pages.get_mut(&view) else { return After::Nothing };
        if !p.watched || app.is_none() {
            return After::Nothing;
        }
        let r = if format != ColorType::BGRA_8888 {
            Err(PaintError::Format { view, format: blaze_text::text_in(alloc, |out| out.put_display(&format_args!("{format:?}"))) })
        } else {
            // SAFETY: only the CEF handler constructs Paint. CEF lends any non-null
            // IOSurface through this callback, and retain rejects null before use.
            match unsafe { harness_mach::iosurface::Surface::retain(surface) } {
                None => Err(PaintError::NoSurface { view }),
                Some(surface) => {
                    let (w, hh) = surface.size();
                    let mut link = Link { app: &mut *app, poster: &*poster, alloc };
                    let import = || gpu.wrap(&surface);
                    if popup {
                        paint_popup(gpu, &mut link, view, &mut p.frames, import, w, hh)
                    } else {
                        paint_view(gpu, &mut link, view, &mut p.frames, import, w, hh)
                    }
                }
            }
        };
        match r {
            Ok(after) => {
                p.frames.reported = false;
                return after;
            }
            Err(e) if !p.frames.reported => {
                p.frames.reported = true;
                let error = blaze_text::text_in(alloc, |out| out.show(&e));
                eprintln!("harness-browser: {}", error.as_str());
                if app.is_some() {
                    if let Err(why) = send_app(app, poster, &AppDown::Error { req: None, error }, &[], alloc) {
                        eprintln!("harness-browser: reporting paint failure: {}", blaze_text::Shown(&why));
                    }
                }
            }
            Err(_) => {}
        }
        After::Nothing
    });
    if let Some(after) = after {
        follow(view, after);
    }
}

/// What a paint sends through: the app's port, the poster its death is posted to, and the host's allocator.
struct Link<'h> {
    app: &'h mut Option<SendRight>,
    poster: &'h Poster,
    alloc: Al,
}

impl Link<'_> {
    fn send(&mut self, msg: &AppDown<Al>, ports: &[&SendRight]) -> Result<(), ToAppError> {
        send_app(self.app, self.poster, msg, ports, self.alloc)
    }
}

/// How long a view waits to paint again after the app's queue was full.
const FULL_RETRY_MS: i64 = 16;

/// Send slot `slot`'s new picture, the `f.seq`th, and record it in the ring's core: what to do next.
fn send_frame(link: &mut Link<'_>, view: u64, f: &mut Frames, slot: u8) -> Result<After, PaintError> {
    let seq = f.seq;
    let ring = f.ring.as_mut().ok_or(PaintError::NoRing { view })?;
    let generation = ring.state.generation();
    match link.send(&AppDown::Frame { view, generation, slot, seq }, &[]) {
        Ok(()) => Ok(ring.state.sent(slot, seq, true)),
        // The app is not draining: this picture is skipped, and the view paints again shortly.
        Err(ToAppError::Send(SendError::Full)) => Ok(ring.state.sent(slot, seq, false)),
        Err(error) => Err(PaintError::Frame { view, seq, error }),
    }
}

fn paint_view(gpu: &Gpu, link: &mut Link<'_>, view: u64, f: &mut Frames, import: impl FnOnce() -> Result<Tex, GpuError>, w: u32, h: u32) -> Result<After, PaintError> {
    let gpu_err = |doing: &'static str| move |error: GpuError| PaintError::Gpu { view, doing, error };
    if f.ring.as_ref().map_or(true, |r| (r.w, r.h) != (w, h)) {
        f.ring = None;
        let generation = f.next_generation;
        f.next_generation = f.next_generation.wrapping_add(1);
        let ring = Ring::new(gpu, generation, w, h).map_err(gpu_err("new ring"))?;
        let port = |slot: &Slot| slot.surface.to_port().map_err(|error| PaintError::Port { view, error });
        let [a, b, c] = &ring.slots;
        let [first, second, third] = [port(a)?, port(b)?, port(c)?];
        let refs = [&first, &second, &third];
        link.send(&AppDown::Ring { view, generation, w, h, slots: 3 }, &refs)
            .map_err(|error| PaintError::Ring { view, generation, w, h, error })?;
        f.ring = Some(ring);
    }
    // No slot the app cannot sample: this paint is dropped, and the latch that frees one asks for it again.
    let ring = f.ring.as_mut().ok_or(PaintError::NoRing { view })?;
    let Some(slot) = ring.state.claim() else { return Ok(After::Nothing) };
    let src = import().map_err(gpu_err("paint"))?;
    let ring = f.ring.as_ref().ok_or(PaintError::NoRing { view })?;
    let dst = &ring.slots.get(usize::from(slot)).ok_or(PaintError::BadSlot { view, slot })?.tex;
    let main = Blit { src: &src, from: (0, 0), size: (w, h), dst, to: (0, 0) };
    match f.popup_copy(dst) {
        Some(popup) => gpu.blit(&[main, popup]),
        None => gpu.blit(&[main]),
    }
    .map_err(gpu_err("blit"))?;
    f.seq = f.seq.wrapping_add(1);
    send_frame(link, view, f, slot)
}

fn paint_popup(gpu: &Gpu, link: &mut Link<'_>, view: u64, f: &mut Frames, import: impl FnOnce() -> Result<Tex, GpuError>, w: u32, h: u32) -> Result<After, PaintError> {
    let gpu_err = |doing: &'static str| move |error: GpuError| PaintError::Gpu { view, doing, error };
    {
        // Neither a fresh texture nor a reused one is safe to sample after a failed blit.
        let dst = match f.popup.tex.take() {
            Some(t) if (Ok(t.width()), Ok(t.height())) == (usize::try_from(w), usize::try_from(h)) => t,
            Some(_) | None => gpu.private(w, h).map_err(gpu_err("popup texture"))?,
        };
        let src = import().map_err(gpu_err("popup paint"))?;
        gpu.blit(&[Blit { src: &src, from: (0, 0), size: (w, h), dst: &dst, to: (0, 0) }]).map_err(gpu_err("popup blit"))?;
        f.popup.tex = Some(dst);
    }
    // Put it over the newest picture, into a writable slot (never the newest: slots.rs); with no picture yet, the
    // next view paint carries it.
    let Some(ring) = f.ring.as_mut() else { return Ok(After::Nothing) };
    let Some(newest) = ring.state.newest() else { return Ok(After::Nothing) };
    let Some(slot) = ring.state.claim() else { return Ok(After::Nothing) };
    let ring = f.ring.as_ref().ok_or(PaintError::NoRing { view })?;
    let dst = &ring.slots.get(usize::from(slot)).ok_or(PaintError::BadSlot { view, slot })?.tex;
    let src = &ring.slots.get(usize::from(newest)).ok_or(PaintError::BadSlot { view, slot: newest })?.tex;
    let under = Blit { src, from: (0, 0), size: (ring.w, ring.h), dst, to: (0, 0) };
    match f.popup_copy(dst) {
        Some(popup) => gpu.blit(&[under, popup]),
        None => gpu.blit(&[under]),
    }
    .map_err(gpu_err("popup over the newest picture"))?;
    f.seq = f.seq.wrapping_add(1);
    send_frame(link, view, f, slot)
}

/// Do what the ring's core asked for view `view` (outside the host's borrow).
fn follow(view: u64, after: After) {
    match after {
        After::Nothing => {}
        After::Repaint => repaint(view),
        After::RepaintLater => {
            let mut t = handlers::repaint_task(view);
            if post_delayed_task(ThreadId::UI, Some(&mut t), FULL_RETRY_MS) != 1 {
                eprintln!("harness-browser: view {view}'s repaint after a full app queue could not be posted (the host is stopping)");
            }
        }
    }
}

/// Ask view `view` to paint again (a dropped paint, or one the app's full queue refused).
pub fn repaint(view: u64) {
    if let Some(bh) = with("a repaint", |h| h.pages.get(&view).filter(|p| p.watched).and_then(|_| h.browser_host(view).ok())).flatten() {
        bh.invalidate(PaintElementType::VIEW);
    }
}

// ---------------------------------------------------------------- the app's view state (app_link.rs)

/// The app said hello with its port: it replaces any earlier one, and every watch starts over. None when the host is
/// not running.
pub fn app_hello(port: SendRight) -> Option<OwnedVec<BrowserHost, Al>> {
    with("the app's hello", |h| {
        h.app = Some(port);
        let hosts = h.reset_watches();
        h.to_app(&AppDown::Hello { schema: harness_proto::SCHEMA, pid: std::process::id() });
        h.views_changed();
        hosts
    })
}

/// Watch on or off: a new ring at the next paint.
pub fn watch(view: u64, on: bool) -> Result<BrowserHost, HostError> {
    with("a watch", |h| {
        let p = h.pages.get_mut(&view).ok_or(HostError::NoView { view })?;
        p.watched = on;
        p.frames.ring = None;
        p.frames.reported = false;
        h.browser_host(view)
    })
    .unwrap_or(Err(HostError::NotRunning { view }))
}

/// Resize: the new size in points and scale. Answers the host and whether the scale changed.
pub fn resize(view: u64, w: u32, hh: u32, scale: f32) -> Result<(BrowserHost, bool), HostError> {
    if !valid_size([w, hh], scale) {
        return Err(HostError::InvalidResize { view, w, h: hh, scale });
    }
    with("a resize", |h| {
        let p = h.pages.get_mut(&view).ok_or(HostError::NoView { view })?;
        let scaled = p.info.scale != scale;
        p.info.size = [w, hh];
        p.info.scale = scale;
        let bh = h.browser_host(view)?;
        h.views_changed();
        Ok((bh, scaled))
    })
    .unwrap_or(Err(HostError::NotRunning { view }))
}

/// The app latched a slot.
pub fn latched(view: u64, generation: u32, slot: u8) -> Result<(), HostError> {
    let after = with("a latch", |h| {
        let p = h.pages.get_mut(&view).ok_or(HostError::NoView { view })?;
        // With no ring (unwatched, or a new one not yet painted) the latch is about surfaces already dropped here.
        let Some(r) = p.frames.ring.as_mut() else { return Ok(After::Nothing) };
        r.state.latched(generation, slot).map_err(|error| HostError::Latch { view, error })
    })
    .unwrap_or(Err(HostError::NotRunning { view }))?;
    follow(view, after);
    Ok(())
}

/// Send an error (or anything else) to the app from outside the borrow.
pub fn tell_app(msg: AppDown<Al>) {
    with("a message to the app", |h| {
        if let AppDown::Error { req, error } = msg {
            h.app_error(req, error);
        } else {
            h.to_app(&msg);
        }
    });
}

/// Whether a view exists.
pub fn exists(view: u64) -> bool {
    with("a view lookup", |h| h.pages.contains_key(&view)).unwrap_or(false)
}

/// The installed extensions, read from the profile (the app's `Extensions` and `Action`).
///
/// # Errors
/// The profile's extension directories or manifests could not be read, naming the path; the host is not running.
pub fn extensions() -> Option<Result<OwnedVec<harness_proto::browser::Extension<Al>, Al>, crate::extensions::ListError<Al, crate::disk::DiskError>>> {
    with("listing the extensions", |h| crate::extensions::list(&mut StdDisk, h.dir.as_slice(), h.alloc))
}

// ---------------------------------------------------------------- UI views (README.md, "UI views")

/// Whether `view` is a UI view.
pub fn is_ui(view: u64) -> bool {
    with("a UI view lookup", |h| h.pages.get(&view).is_some_and(|p| p.ui.is_some())).unwrap_or(false)
}

/// UI view `view` tried to go to `url`, which it may not: the app hears it as a link to open where it opens links.
pub fn ui_link(view: u64, url: Text) {
    eprintln!("harness-browser: UI view {view} stays on its page; {} goes to the app as a link", url.as_str());
    with("a UI view's link", |h| h.to_app(&AppDown::Link { view, url }));
}

/// A top-level navigation of `view` to `url` (`OnBeforeBrowse` of its main frame): whether it is cancelled. Only a
/// UI view's is: before the host loaded its page (no navigation is the page's then; it is cancelled and logged), or
/// when `url` is outside the origin it opened at (that url goes to the app as a link).
pub fn navigation_refused(view: u64, url: &str) -> bool {
    /// Why a UI view's navigation is cancelled.
    enum No {
        Early,
        Outside(Al),
    }
    let no = with("a navigation", |h| {
        let u = h.pages.get(&view)?.ui.as_ref()?;
        if !u.loaded {
            (!u.origin.admits(url)).then_some(No::Early)
        } else if !u.origin.admits(url) {
            Some(No::Outside(h.alloc))
        } else {
            None
        }
    })
    .flatten();
    match no {
        None => false,
        Some(No::Early) => {
            eprintln!("harness-browser: UI view {view} was navigated to {url} before the host loaded its page; cancelled");
            true
        }
        Some(No::Outside(alloc)) => {
            ui_link(view, Text::from_str_in(url, alloc));
            true
        }
    }
}

/// `AppUp::Post`: the main frame of UI view `view`, and the script that hands `msg` to its page's `harnessRecv`.
///
/// # Errors
/// No such view, a view that is not a UI view, text that is not JSON, or no main frame, naming the view (and its url).
pub fn ui_post(view: u64, msg: &str) -> Result<(Frame, Text), HostError> {
    let (b, url, alloc) = with("a post to a UI view", |h| {
        let alloc = h.alloc;
        let p = h.pages.get(&view).ok_or(HostError::NoView { view })?;
        let ui = p.ui.as_ref().ok_or_else(|| HostError::NotUi { view, url: p.info.url.clone_in(alloc) })?;
        if let Err(error) = blaze_json::read_in(msg.as_bytes(), JSON, alloc) {
            return Err(HostError::PostNotJson { view, url: ui.url.clone_in(alloc), error });
        }
        let b = p.browser.clone().ok_or(HostError::NoBrowser { view })?;
        Ok((b, ui.url.clone_in(alloc), alloc))
    })
    .unwrap_or(Err(HostError::NotRunning { view }))?;
    let f = b.main_frame().ok_or(HostError::NoMainFrame { view, url })?;
    // JSON text is a JavaScript expression; a page with no harnessRecv yet (still loading) gets nothing, and says
    // `ready` once it has one.
    Ok((f, blaze_text::text_in(alloc, |out| out.str("window.harnessRecv && window.harnessRecv(").str(msg).str(");"))))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_size_rejects_extreme_scales_and_point_dimensions() {
        assert!(valid_size(DEFAULT_SIZE, DEFAULT_SCALE));
        assert!(valid_size([3840, 2160], 2.0));
        assert!(valid_size([7680, 4320], 1.0));
        // Tiny scale with huge point viewport must be refused.
        assert!(!valid_size([1_000_000_000, 1_000_000_000], 1e-8));
        // Extreme scale factor must be refused even when pixel area is small.
        assert!(!valid_size([1, 1], 4096.0));
        assert!(!valid_size([100, 100], 0.0));
        assert!(!valid_size([100, 100], -1.0));
        assert!(!valid_size([100, 100], f32::NAN));
        assert!(!valid_size([100, 100], f32::INFINITY));
        assert!(!valid_size([0, 100], 1.0));
        assert!(!valid_size([100, 0], 1.0));
        assert!(!valid_size([16_385, 1], 0.5));
        assert!(!valid_size([8193, 4320], 1.0));
    }

    #[test]
    fn truncate_utf8_respects_char_boundaries() {
        assert_eq!(truncate_utf8("hello", 10), "hello");
        assert_eq!(truncate_utf8("hello", 5), "hello");
        assert_eq!(truncate_utf8("hello", 3), "hel");
        assert_eq!(truncate_utf8("hello", 0), "");
        // 4-byte emoji: cutting mid-sequence backs off to boundary.
        assert_eq!(truncate_utf8("a😀b", 1), "a");
        assert_eq!(truncate_utf8("a😀b", 2), "a");
        assert_eq!(truncate_utf8("a😀b", 4), "a");
        assert_eq!(truncate_utf8("a😀b", 5), "a😀");
        assert_eq!(truncate_utf8("a😀b", 6), "a😀b");
    }

    #[test]
    fn valid_popup_url_rejects_oversized_and_nul() {
        assert!(valid_popup_url("https://example.com/"));
        assert!(!valid_popup_url("https://example.com/\0"));
        let exact = "a".repeat(MAX_OPEN_BYTES);
        assert!(valid_popup_url(&exact));
        let too_long = "a".repeat(MAX_OPEN_BYTES + 1);
        assert!(!valid_popup_url(&too_long));
    }

    #[test]
    fn cef_coordinate_saturates_without_overflow_or_nan() {
        assert_eq!(cef_coordinate(f64::NAN), 0);
        assert_eq!(cef_coordinate(f64::INFINITY), i32::MAX);
        assert_eq!(cef_coordinate(f64::NEG_INFINITY), i32::MIN);
        assert_eq!(cef_coordinate(f64::from(i32::MIN) - 10.0), i32::MIN);
        assert_eq!(cef_coordinate(f64::from(i32::MAX) + 10.0), i32::MAX);
        assert_eq!(cef_coordinate(-42.9), -42);
        assert_eq!(cef_coordinate(42.9), 42);
    }
}
