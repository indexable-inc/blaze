//! The harness browser's messages: the embedded Chromium (CEF) that `harness-browser` runs for one daemon, and the two
//! kinds of client that talk to it. The design is in packages/harness/harness-browser/README.md.
//!
//! - The **kernel** (and any program of the person's) talks to the host over a Unix socket, `$HARNESS_HOME/browser/`
//!   [`SOCK`] (the directory 0700, the socket 0600: no TCP port, nothing another user can reach). Frames are harness's
//!   own (`[type u8][len u32 BE][payload]`, [`crate::frame::T_CBOR`]), each payload one deterministic-CBOR [`KernelUp`]
//!   or [`KernelDown`]. The connection opens with [`KernelUp::Hello`]; the host answers [`KernelDown::Hello`] or an
//!   [`KernelDown::Error`] naming both schemas and closes. DevTools traffic rides inside as [`KernelUp::Cdp`] and
//!   [`KernelDown::Cdp`]: the page target's own CDP messages, JSON text exactly as Chromium reads and writes them.
//! - The **app** (harness-native) talks to the host over Mach, so frames can carry IOSurfaces: the host checks in the
//!   bootstrap service [`service_name`] and the app looks it up (packages/harness/harness-mach). Each Mach message is one
//!   deterministic-CBOR [`AppUp`] or [`AppDown`] plus the port rights it names (an [`AppUp::Hello`] carries the app's
//!   receive port; an [`AppDown::Ring`] carries one IOSurface port per slot, in slot order). Nothing else carries ports.
//!
//! Every view is an off-screen (windowless, Alloy-style) CEF browser; [`ViewInfo`] is what both kinds of client see of
//! one. Coordinates are view points from its top left; a ring's pixels are its points times its scale.
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_data::{Cursor, FromValue, ShapeError, ToValue, Value};
use blaze_hash::Fnv1a64;
use blaze_own::{DefaultIn, HostPath, String};
use crate::OwnedVec;
use blaze_text::{Writes, text_in};

use crate::wire::{Out, float, named, or_default, pair_field, pair_opt, record, single, tag, unknown_tag};

/// The socket's file name, in [`DIR`].
pub const SOCK: &str = "host.sock";

/// The host's state for a daemon at `home` (`$HARNESS_HOME`) is `home`/[`DIR`]: `profile/` (Chromium's profile:
/// cookies, logins, extensions installed from the Web Store), `extensions/` (unpacked extensions loaded at start),
/// [`SOCK`], `cef.log`.
pub const DIR: &str = "browser";

/// `home`/[`DIR`]'s bytes in `alloc` (read them back with [`HostPath::from_bytes`]).
#[must_use]
pub fn dir<A: Allocator>(home: &HostPath, alloc: A) -> crate::frame::Bytes<A> {
    let home = home.as_bytes();
    let mut out = OwnedVec::with_capacity_in(home.len().min(4096) + 1 + DIR.len(), alloc);
    out.extend_from_slice(home);
    if !home.ends_with(b"/") {
        out.push(b'/');
    }
    out.extend_from_slice(DIR.as_bytes());
    out
}

/// The prefix of every [`service_name`].
pub const SERVICE_PREFIX: &str = "inc.indexable.harness.browser.";

/// The Mach bootstrap service the host of the daemon at `home` checks in: [`SERVICE_PREFIX`] and the FNV-1a 64 of
/// `home`'s bytes in sixteen hex digits, so two daemons (two `HARNESS_HOME`s) never share a host. `home` as the daemon
/// resolved it (paths::home), not canonicalized: the daemon hands the name to every client, nobody else derives it.
#[must_use]
pub fn service_name<A: Allocator>(home: &HostPath, alloc: A) -> String<A> {
    let h = Fnv1a64::new().bytes(home.as_bytes()).get();
    text_in(alloc, |out| out.str(SERVICE_PREFIX).hex_fixed(h, 16))
}

/// One view (a page) as the host has it.
#[derive(Clone, PartialEq)]
pub struct ViewInfo<A: Allocator> {
    /// The host's id for it, never reused while the host runs.
    pub view: u64,
    /// DevTools' id for its page target (`Target.getTargetInfo`'s `targetId`).
    pub target: String<A>,
    pub url: String<A>,
    pub title: String<A>,
    pub loading: bool,
    pub can_back: bool,
    pub can_forward: bool,
    /// Who opened it: a kernel cell (`<repl>/<task>`), `app` for a tab the person opened, `popup:<view>` for a page a
    /// page opened (window.open, target=_blank). Left out when None.
    pub owner: Option<String<A>>,
    /// Its size in points, and the device scale it renders at.
    pub size: [u32; 2],
    pub scale: f32,
    /// A UI view ([`AppUp::Open`]'s `ui`): a page of the app's own, which only the app sees. Never set in what a
    /// socket client gets (the host lists UI views to the app alone), so the kernel's wire is unchanged (left out when
    /// false).
    pub ui: bool,
}

/// Nothing known, nothing allocated (what `..Default::default()` filled before).
impl<A: Allocator + Clone> DefaultIn<A> for ViewInfo<A> {
    fn try_default_in(alloc: A) -> Result<Self, blaze_own::AllocFailure> {
        Ok(Self {
            view: 0,
            target: String::new_in(alloc.clone()),
            url: String::new_in(alloc.clone()),
            title: String::new_in(alloc),
            loading: false,
            can_back: false,
            can_forward: false,
            owner: None,
            size: [0, 0],
            scale: 0.0,
            ui: false,
        })
    }
}

/// An extension installed in the profile (from the Web Store through the manage window, or unpacked under
/// `extensions/`), as the host read it from the profile's preferences and the extension's manifest.
#[derive(Clone, PartialEq)]
pub struct Extension<A: Allocator> {
    pub id: String<A>,
    pub name: String<A>,
    pub version: String<A>,
    pub enabled: bool,
    /// Its action's popup page (manifest `action.default_popup`), relative to the extension's root; None when it has
    /// none (and left out).
    pub popup: Option<String<A>>,
    /// `store` or `unpacked`.
    pub source: String<A>,
    /// Where it lives on disk.
    pub path: String<A>,
}

/// Nothing known, nothing allocated.
impl<A: Allocator + Clone> DefaultIn<A> for Extension<A> {
    fn try_default_in(alloc: A) -> Result<Self, blaze_own::AllocFailure> {
        Ok(Self {
            id: String::new_in(alloc.clone()),
            name: String::new_in(alloc.clone()),
            version: String::new_in(alloc.clone()),
            enabled: false,
            popup: None,
            source: String::new_in(alloc.clone()),
            path: String::new_in(alloc),
        })
    }
}

// ---------------------------------------------------------------- kernel <-> host (the Unix socket)

/// A socket client's message.
#[derive(Clone, PartialEq)]
pub enum KernelUp<A: Allocator> {
    /// The first message: the schema the client speaks ([`crate::SCHEMA`]).
    Hello { schema: u32 },
    /// Open a view at `url` (`about:blank` for an empty one), `size` points (1280 by 800 when None). Answered by
    /// [`KernelDown::Opened`] once its page target exists, or [`KernelDown::Error`] with this `req`. The view stays this
    /// connection's: it is closed when the connection drops, unless `keep`. `owner` and `size` left out when None.
    Open { req: u64, url: String<A>, owner: Option<String<A>>, size: Option<[u32; 2]>, keep: bool },
    /// Attach to a view another client opened (a tab the person opened in the app): its CDP messages come to this
    /// connection too. Answered by [`KernelDown::Opened`] with this `req`.
    Attach { req: u64, view: u64 },
    /// One CDP message for the view's page target, JSON text (`{"id":…,"method":…,"params":…}`). Its answer and every
    /// event the page sends come back as [`KernelDown::Cdp`]. Ids are this connection's own: the host renumbers them.
    Cdp { view: u64, message: String<A> },
    /// Close a view.
    Close { view: u64 },
    /// The views there are. Answered by [`KernelDown::Views`].
    Views { req: u64 },
    /// The extensions installed. Answered by [`KernelDown::Extensions`].
    Extensions { req: u64 },
    /// Open the manage window: a Chrome-style CEF window (native, the host's own) at `url`, `chrome://extensions` when
    /// None (and left out). It is where the Web Store installs and where an extension's own UI works in full. Answered
    /// by [`KernelDown::Done`].
    Manage { req: u64, url: Option<String<A>> },
    /// Where the Mac is now, from macOS's Core Location (the host is the app macOS asks the person about; the first
    /// request makes it ask). Answered by [`KernelDown::Location`], or [`KernelDown::Error`] saying why not (Location
    /// Services off, the host refused, no fix in time): nothing else is tried.
    Location { req: u64 },
    /// The places Apple Maps finds for `query` (what a person types into Maps: "coffee", "pharmacy open now", a name)
    /// within `radius_m` metres of a point, at most `limit`, as Maps ranks them. Answered by [`KernelDown::Places`]
    /// (empty when nothing matches), or [`KernelDown::Error`] when the search itself failed.
    Places { req: u64, query: String<A>, latitude: f64, longitude: f64, radius_m: f64, limit: u32 },
}

/// One place Apple Maps found: its identity in Apple Maps (`id`, `MKMapItem.identifier`: what a Map's marker names as
/// `place` to show Apple's own card of it; empty when Maps gives none), its name, where it is (degrees), its address in
/// one line, and what Maps knows of its phone, its own page and its kind (`Cafe`, `Restaurant`, ...), each empty when
/// Maps has none.
#[derive(Clone, PartialEq)]
pub struct Place<A: Allocator> {
    pub id: String<A>,
    pub name: String<A>,
    pub latitude: f64,
    pub longitude: f64,
    pub address: String<A>,
    pub phone: String<A>,
    pub url: String<A>,
    pub category: String<A>,
}

/// The host's message to a socket client.
#[derive(Clone, PartialEq)]
pub enum KernelDown<A: Allocator> {
    /// The answer to [`KernelUp::Hello`].
    Hello { schema: u32, pid: u32 },
    /// A view opened or attached.
    Opened { req: u64, view: ViewInfo<A> },
    /// A CDP message from the view's page target: an answer (with the client's own id) or an event.
    Cdp { view: u64, message: String<A> },
    /// The view is gone (closed by someone, its renderer crashed, the host is stopping): why, in words.
    Closed { view: u64, why: String<A> },
    Views { req: u64, views: OwnedVec<ViewInfo<A>, A> },
    Extensions { req: u64, extensions: OwnedVec<Extension<A>, A> },
    /// Where the Mac is ([`KernelUp::Location`]): degrees, the radius Core Location is sure of in metres, the altitude
    /// in metres when it has one (left out when None), and when the fix was taken (Unix ms).
    Location { req: u64, latitude: f64, longitude: f64, accuracy_m: f64, altitude_m: Option<f64>, at_ms: u64 },
    /// What Apple Maps found ([`KernelUp::Places`]).
    Places { req: u64, places: OwnedVec<Place<A>, A> },
    /// A request with nothing else to say is done.
    Done { req: u64 },
    /// A request refused, naming the thing and why; `req` None (and left out) for the hello or a message that names no
    /// request.
    Error { req: Option<u64>, error: String<A> },
}

// ---------------------------------------------------------------- app <-> host (Mach)

/// CEF's `cef_event_flags_t` bits, as [`Pointer::mods`] and [`Key::mods`] carry them (the app sets them from the NSEvent).
pub mod mods {
    pub const CAPS_LOCK: u32 = 1 << 0;
    pub const SHIFT: u32 = 1 << 1;
    pub const CONTROL: u32 = 1 << 2;
    pub const ALT: u32 = 1 << 3;
    pub const LEFT_BUTTON: u32 = 1 << 4;
    pub const MIDDLE_BUTTON: u32 = 1 << 5;
    pub const RIGHT_BUTTON: u32 = 1 << 6;
    pub const COMMAND: u32 = 1 << 7;
    pub const NUM_LOCK: u32 = 1 << 8;
    pub const KEY_PAD: u32 = 1 << 9;
    pub const IS_REPEAT: u32 = 1 << 13;
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PointerKind {
    Move,
    Down,
    Up,
    /// The pointer left the view.
    Leave,
    Wheel,
}

impl PointerKind {
    /// Its name on the wire.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Move => "move",
            Self::Down => "down",
            Self::Up => "up",
            Self::Leave => "leave",
            Self::Wheel => "wheel",
        }
    }
}

impl<A: Allocator + Clone> ToValue<A> for PointerKind {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.name().to_value(alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for PointerKind {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        named(c, [Self::Move, Self::Down, Self::Up, Self::Leave, Self::Wheel], Self::name)
    }
}

/// A pointer event over a view.
#[derive(Clone, Copy, PartialEq)]
pub struct Pointer {
    pub kind: PointerKind,
    /// View points from its top left.
    pub x: f32,
    pub y: f32,
    /// 0 left, 1 middle, 2 right (Down and Up).
    pub button: u8,
    /// The press's click count (Down and Up).
    pub clicks: u8,
    /// Wheel: how far, in points, positive right and down as the page scrolls (the app has applied natural scrolling).
    pub dx: f32,
    pub dy: f32,
    /// [`mods`] bits.
    pub mods: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum KeyKind {
    /// A key went down (CEF's RAWKEYDOWN).
    Down,
    Up,
    /// The text a key typed, after the app's input method passed on it (CEF's CHAR), one per UTF-16 unit of `chars`.
    Char,
}

impl KeyKind {
    /// Its name on the wire.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Down => "down",
            Self::Up => "up",
            Self::Char => "char",
        }
    }
}

impl<A: Allocator + Clone> ToValue<A> for KeyKind {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.name().to_value(alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for KeyKind {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        named(c, [Self::Down, Self::Up, Self::Char], Self::name)
    }
}

/// A key event for the view that has focus.
#[derive(Clone, PartialEq)]
pub struct Key<A: Allocator> {
    pub kind: KeyKind,
    /// The Mac virtual key code (NSEvent keyCode); the host maps it to Windows' key code, as CEF wants.
    pub code: u16,
    /// NSEvent `characters` and `charactersIgnoringModifiers`.
    pub chars: String<A>,
    pub unmod: String<A>,
    /// [`mods`] bits.
    pub mods: u32,
}

/// An input method's work on the focused view (the app is the NSTextInputClient; the page gets IME composition).
#[derive(Clone, PartialEq)]
pub enum Ime<A: Allocator> {
    /// Marked text: `text` with the selection `sel` (UTF-16 offsets into it), replacing `replace` of the field (UTF-16)
    /// when given (left out when None).
    Set { text: String<A>, sel: [u32; 2], replace: Option<[u32; 2]> },
    /// Text committed (insertText:), replacing `replace` when given.
    Commit { text: String<A>, replace: Option<[u32; 2]> },
    /// The marked text kept as it stands (unmarkText).
    Finish,
    Cancel,
}

#[derive(Clone, PartialEq)]
pub enum Nav<A: Allocator> {
    Back,
    Forward,
    Reload,
    Stop,
    /// Load `url` (the app has turned typed words into a URL or a search).
    Go { url: String<A> },
}

/// The app's message to the host.
#[derive(Clone, PartialEq)]
pub enum AppUp<A: Allocator> {
    /// The first message, carrying one port right: the app's receive port (a send right made from it), where every
    /// [`AppDown`] goes. The host answers [`AppDown::Hello`] then [`AppDown::Views`]. A second hello replaces the first
    /// (the app restarted its link); the host drops a port whose receiver died.
    Hello { schema: u32 },
    /// Send (or stop sending) the view's frames: an [`AppDown::Ring`] at once and whenever its size changes, then an
    /// [`AppDown::Frame`] per new picture.
    Watch { view: u64, on: bool },
    /// The view is drawn `w` by `h` points at device `scale` now (the pane's or the card's box).
    Resize { view: u64, w: u32, h: u32, scale: f32 },
    Pointer { view: u64, ev: Pointer },
    Key { view: u64, ev: Key<A> },
    Ime { view: u64, ev: Ime<A> },
    /// The view has (or lost) the keyboard.
    Focus { view: u64, on: bool },
    /// The app drew ring slot `slot` of generation `generation` (`gen` on the wire) and holds it until it latches
    /// another: the host never writes into it meanwhile.
    Latched { view: u64, generation: u32, slot: u8 },
    Nav { view: u64, go: Nav<A> },
    /// Open a tab (the sidebar's new tab, a link the person opened). Answered by [`AppDown::Opened`].
    ///
    /// With `ui`, a **UI view**: a page of the app's own (`file://`, or an `http://localhost` dev server) that talks to
    /// the app. Its documents have `window.harnessPost(string)`, each call an [`AppDown::Message`]; [`AppUp::Post`]
    /// calls its `window.harnessRecv`. It never leaves `url`'s origin (a `file://` page its own file): any other
    /// top-level navigation, popup or new tab is cancelled and sent as [`AppDown::Link`]. Socket clients neither see nor
    /// drive it.
    Open { req: u64, url: String<A>, ui: bool },
    /// Call UI view `view`'s `window.harnessRecv(<msg>)` in its main frame (nothing when the page defines none yet).
    /// `msg` is JSON text. A view that is not a UI view, or text that is not JSON, is refused naming the view.
    Post { view: u64, msg: String<A> },
    Close { view: u64 },
    /// Open the manage window ([`KernelUp::Manage`]); `url` left out when None.
    Manage { url: Option<String<A>> },
    /// The extensions installed. Answered by [`AppDown::Extensions`].
    Extensions { req: u64 },
    /// Show extension `extension`'s action popup for view `view`: the host opens its popup page as a view of its own
    /// (owner `popup:<view>`) and answers [`AppDown::Opened`]; the app floats it under the pane's toolbar.
    Action { req: u64, view: u64, extension: String<A> },
}

/// The host's message to the app.
#[derive(Clone, PartialEq)]
pub enum AppDown<A: Allocator> {
    Hello { schema: u32, pid: u32 },
    /// Every view, whole, after the hello and whenever one comes, goes or changes (url, title, loading, size).
    Views { views: OwnedVec<ViewInfo<A>, A> },
    /// The view's frames now go to `slots` IOSurfaces (this message's ports, in slot order), `w` by `h` pixels, BGRA8
    /// (sRGB), generation `generation` (`gen` on the wire): the app drops the previous generation's surfaces.
    Ring { view: u64, generation: u32, w: u32, h: u32, slots: u8 },
    /// Slot `slot` of generation `generation` holds the view's newest picture, whole (the GPU finished writing it), the
    /// `seq`th the view painted.
    Frame { view: u64, generation: u32, slot: u8, seq: u64 },
    /// The pointer's shape over the view: a name of harness-native-ui-input-api's `Pointer` (`Arrow`, `Text`, `Hand`,
    /// `ResizeLeftRight`, `ResizeUpDown`, `NotAllowed`, `OpenHand`, `Grabbing`).
    Cursor { view: u64, shape: String<A> },
    /// Where the focused field's composition sits (view points), for the input method's candidate window.
    ImeRect { view: u64, x: f32, y: f32, w: f32, h: f32 },
    Opened { req: u64, view: u64 },
    Closed { view: u64, why: String<A> },
    Extensions { req: u64, extensions: OwnedVec<Extension<A>, A> },
    /// UI view `view`'s page called `window.harnessPost(msg)` ([`AppUp::Open`]'s `ui`): `msg` exactly as it passed it.
    Message { view: u64, msg: String<A> },
    /// UI view `view`'s page tried to go to `url`, outside its origin (a link, `window.open`, a location change): the
    /// host cancelled it, and the app opens it where it opens links.
    Link { view: u64, url: String<A> },
    /// Something the app asked for was refused, naming it; `req` left out when None.
    Error { req: Option<u64>, error: String<A> },
}

// ---------------------------------------------------------------- writing

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for ViewInfo<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("view", &self.view)
            .field("target", &self.target)
            .field("url", &self.url)
            .field("title", &self.title)
            .field("loading", &self.loading)
            .field("can_back", &self.can_back)
            .field("can_forward", &self.can_forward)
            .some("owner", &self.owner)
            .field("size", &self.size)
            .field("scale", &self.scale)
            .unless_false("ui", self.ui);
        o.done()
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Extension<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("id", &self.id)
            .field("name", &self.name)
            .field("version", &self.version)
            .field("enabled", &self.enabled)
            .some("popup", &self.popup)
            .field("source", &self.source)
            .field("path", &self.path);
        o.done()
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for KernelUp<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        match self {
            Self::Hello { schema } => _ = o.tag("t", "hello").field("schema", schema),
            Self::Open { req, url, owner, size, keep } => {
                o.tag("t", "open").field("req", req).field("url", url).some("owner", owner).some("size", size).field("keep", keep);
            }
            Self::Attach { req, view } => _ = o.tag("t", "attach").field("req", req).field("view", view),
            Self::Cdp { view, message } => _ = o.tag("t", "cdp").field("view", view).field("message", message),
            Self::Close { view } => _ = o.tag("t", "close").field("view", view),
            Self::Views { req } => _ = o.tag("t", "views").field("req", req),
            Self::Extensions { req } => _ = o.tag("t", "extensions").field("req", req),
            Self::Manage { req, url } => _ = o.tag("t", "manage").field("req", req).some("url", url),
            Self::Location { req } => _ = o.tag("t", "location").field("req", req),
            Self::Places { req, query, latitude, longitude, radius_m, limit } => {
                o.tag("t", "places")
                    .field("req", req)
                    .field("query", query)
                    .field("latitude", latitude)
                    .field("longitude", longitude)
                    .field("radius_m", radius_m)
                    .field("limit", limit);
            }
        }
        o.done()
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Place<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("id", &self.id)
            .field("name", &self.name)
            .field("latitude", &self.latitude)
            .field("longitude", &self.longitude)
            .field("address", &self.address)
            .field("phone", &self.phone)
            .field("url", &self.url)
            .field("category", &self.category);
        o.done()
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for KernelDown<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        match self {
            Self::Hello { schema, pid } => _ = o.tag("t", "hello").field("schema", schema).field("pid", pid),
            Self::Opened { req, view } => _ = o.tag("t", "opened").field("req", req).field("view", view),
            Self::Cdp { view, message } => _ = o.tag("t", "cdp").field("view", view).field("message", message),
            Self::Closed { view, why } => _ = o.tag("t", "closed").field("view", view).field("why", why),
            Self::Views { req, views } => _ = o.tag("t", "views").field("req", req).field("views", views),
            Self::Extensions { req, extensions } => {
                o.tag("t", "extensions").field("req", req).field("extensions", extensions);
            }
            Self::Location { req, latitude, longitude, accuracy_m, altitude_m, at_ms } => {
                o.tag("t", "location")
                    .field("req", req)
                    .field("latitude", latitude)
                    .field("longitude", longitude)
                    .field("accuracy_m", accuracy_m)
                    .some("altitude_m", altitude_m)
                    .field("at_ms", at_ms);
            }
            Self::Places { req, places } => _ = o.tag("t", "places").field("req", req).field("places", places),
            Self::Done { req } => _ = o.tag("t", "done").field("req", req),
            Self::Error { req, error } => _ = o.tag("t", "error").some("req", req).field("error", error),
        }
        o.done()
    }
}

impl<B: Allocator + Clone> ToValue<B> for Pointer {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("kind", &self.kind)
            .field("x", &self.x)
            .field("y", &self.y)
            .field("button", &self.button)
            .field("clicks", &self.clicks)
            .field("dx", &self.dx)
            .field("dy", &self.dy)
            .field("mods", &self.mods);
        o.done()
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Key<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("kind", &self.kind)
            .field("code", &self.code)
            .field("chars", &self.chars)
            .field("unmod", &self.unmod)
            .field("mods", &self.mods);
        o.done()
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Ime<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        match self {
            Self::Set { text, sel, replace } => _ = o.tag("op", "set").field("text", text).field("sel", sel).some("replace", replace),
            Self::Commit { text, replace } => _ = o.tag("op", "commit").field("text", text).some("replace", replace),
            Self::Finish => _ = o.tag("op", "finish"),
            Self::Cancel => _ = o.tag("op", "cancel"),
        }
        o.done()
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Nav<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        match self {
            Self::Back => _ = o.tag("op", "back"),
            Self::Forward => _ = o.tag("op", "forward"),
            Self::Reload => _ = o.tag("op", "reload"),
            Self::Stop => _ = o.tag("op", "stop"),
            Self::Go { url } => _ = o.tag("op", "go").field("url", url),
        }
        o.done()
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for AppUp<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        match self {
            Self::Hello { schema } => _ = o.tag("t", "hello").field("schema", schema),
            Self::Watch { view, on } => _ = o.tag("t", "watch").field("view", view).field("on", on),
            Self::Resize { view, w, h, scale } => {
                o.tag("t", "resize").field("view", view).field("w", w).field("h", h).field("scale", scale);
            }
            Self::Pointer { view, ev } => _ = o.tag("t", "pointer").field("view", view).field("ev", ev),
            Self::Key { view, ev } => _ = o.tag("t", "key").field("view", view).field("ev", ev),
            Self::Ime { view, ev } => _ = o.tag("t", "ime").field("view", view).field("ev", ev),
            Self::Focus { view, on } => _ = o.tag("t", "focus").field("view", view).field("on", on),
            Self::Latched { view, generation, slot } => {
                o.tag("t", "latched").field("view", view).field("gen", generation).field("slot", slot);
            }
            Self::Nav { view, go } => _ = o.tag("t", "nav").field("view", view).field("go", go),
            Self::Open { req, url, ui } => _ = o.tag("t", "open").field("req", req).field("url", url).field("ui", ui),
            Self::Post { view, msg } => _ = o.tag("t", "post").field("view", view).field("msg", msg),
            Self::Close { view } => _ = o.tag("t", "close").field("view", view),
            Self::Manage { url } => _ = o.tag("t", "manage").some("url", url),
            Self::Extensions { req } => _ = o.tag("t", "extensions").field("req", req),
            Self::Action { req, view, extension } => {
                o.tag("t", "action").field("req", req).field("view", view).field("extension", extension);
            }
        }
        o.done()
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for AppDown<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        match self {
            Self::Hello { schema, pid } => _ = o.tag("t", "hello").field("schema", schema).field("pid", pid),
            Self::Views { views } => _ = o.tag("t", "views").field("views", views),
            Self::Ring { view, generation, w, h, slots } => {
                o.tag("t", "ring").field("view", view).field("gen", generation).field("w", w).field("h", h).field("slots", slots);
            }
            Self::Frame { view, generation, slot, seq } => {
                o.tag("t", "frame").field("view", view).field("gen", generation).field("slot", slot).field("seq", seq);
            }
            Self::Cursor { view, shape } => _ = o.tag("t", "cursor").field("view", view).field("shape", shape),
            Self::ImeRect { view, x, y, w, h } => {
                o.tag("t", "ime_rect").field("view", view).field("x", x).field("y", y).field("w", w).field("h", h);
            }
            Self::Opened { req, view } => _ = o.tag("t", "opened").field("req", req).field("view", view),
            Self::Closed { view, why } => _ = o.tag("t", "closed").field("view", view).field("why", why),
            Self::Extensions { req, extensions } => {
                o.tag("t", "extensions").field("req", req).field("extensions", extensions);
            }
            Self::Message { view, msg } => _ = o.tag("t", "message").field("view", view).field("msg", msg),
            Self::Link { view, url } => _ = o.tag("t", "link").field("view", view).field("url", url),
            Self::Error { req, error } => _ = o.tag("t", "error").some("req", req).field("error", error),
        }
        o.done()
    }
}

// ---------------------------------------------------------------- reading

impl<A: Allocator + Clone> FromValue<A> for ViewInfo<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        record(c, |f| {
            Ok(Self {
                view: f.take("view")?,
                target: f.take("target")?,
                url: f.take("url")?,
                title: f.take("title")?,
                loading: f.take("loading")?,
                can_back: f.take("can_back")?,
                can_forward: f.take("can_forward")?,
                owner: f.take_opt("owner")?,
                size: pair_field(f, "size")?,
                scale: single(f, "scale")?,
                ui: or_default(f, "ui", &a)?,
            })
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for Extension<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        record(c, |f| {
            Ok(Self {
                id: f.take("id")?,
                name: f.take("name")?,
                version: f.take("version")?,
                enabled: f.take("enabled")?,
                popup: f.take_opt("popup")?,
                source: f.take("source")?,
                path: f.take("path")?,
            })
        })
    }
}

const KERNEL_UP: &[&str] = &["hello", "open", "attach", "cdp", "close", "views", "extensions", "manage", "location", "places"];
const KERNEL_DOWN: &[&str] =
    &["hello", "opened", "cdp", "closed", "views", "extensions", "location", "places", "done", "error"];
const IME: &[&str] = &["set", "commit", "finish", "cancel"];
const NAV: &[&str] = &["back", "forward", "reload", "stop", "go"];
const APP_UP: &[&str] = &[
    "hello", "watch", "resize", "pointer", "key", "ime", "focus", "latched", "nav", "open", "post", "close", "manage",
    "extensions", "action",
];
const APP_DOWN: &[&str] =
    &["hello", "views", "ring", "frame", "cursor", "ime_rect", "opened", "closed", "extensions", "message", "link", "error"];

impl<A: Allocator + Clone> FromValue<A> for KernelUp<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        Ok(match tag(c, "t")? {
            "hello" => record(c, |f| Ok(Self::Hello { schema: f.take("schema")? }))?,
            "open" => record(c, |f| {
                Ok(Self::Open {
                    req: f.take("req")?,
                    url: f.take("url")?,
                    owner: f.take_opt("owner")?,
                    size: pair_opt(f, "size")?,
                    keep: or_default(f, "keep", a)?,
                })
            })?,
            "attach" => record(c, |f| Ok(Self::Attach { req: f.take("req")?, view: f.take("view")? }))?,
            "cdp" => record(c, |f| Ok(Self::Cdp { view: f.take("view")?, message: f.take("message")? }))?,
            "close" => record(c, |f| Ok(Self::Close { view: f.take("view")? }))?,
            "views" => record(c, |f| Ok(Self::Views { req: f.take("req")? }))?,
            "extensions" => record(c, |f| Ok(Self::Extensions { req: f.take("req")? }))?,
            "manage" => record(c, |f| Ok(Self::Manage { req: f.take("req")?, url: f.take_opt("url")? }))?,
            "location" => record(c, |f| Ok(Self::Location { req: f.take("req")? }))?,
            "places" => record(c, |f| {
                Ok(Self::Places {
                    req: f.take("req")?,
                    query: f.take("query")?,
                    latitude: float(f, "latitude")?,
                    longitude: float(f, "longitude")?,
                    radius_m: float(f, "radius_m")?,
                    limit: f.take("limit")?,
                })
            })?,
            _ => return Err(unknown_tag(c, "t", KERNEL_UP)),
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for Place<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        record(c, |f| {
            Ok(Self {
                id: or_default(f, "id", &a)?,
                name: f.take("name")?,
                latitude: float(f, "latitude")?,
                longitude: float(f, "longitude")?,
                address: f.take("address")?,
                phone: f.take("phone")?,
                url: f.take("url")?,
                category: f.take("category")?,
            })
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for KernelDown<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        Ok(match tag(c, "t")? {
            "hello" => record(c, |f| Ok(Self::Hello { schema: f.take("schema")?, pid: f.take("pid")? }))?,
            "opened" => record(c, |f| Ok(Self::Opened { req: f.take("req")?, view: f.take("view")? }))?,
            "cdp" => record(c, |f| Ok(Self::Cdp { view: f.take("view")?, message: f.take("message")? }))?,
            "closed" => record(c, |f| Ok(Self::Closed { view: f.take("view")?, why: f.take("why")? }))?,
            "views" => record(c, |f| Ok(Self::Views { req: f.take("req")?, views: f.take("views")? }))?,
            "extensions" => record(c, |f| Ok(Self::Extensions { req: f.take("req")?, extensions: f.take("extensions")? }))?,
            "location" => record(c, |f| {
                Ok(Self::Location {
                    req: f.take("req")?,
                    latitude: float(f, "latitude")?,
                    longitude: float(f, "longitude")?,
                    accuracy_m: float(f, "accuracy_m")?,
                    altitude_m: crate::wire::float_opt(f, "altitude_m")?,
                    at_ms: f.take("at_ms")?,
                })
            })?,
            "places" => record(c, |f| Ok(Self::Places { req: f.take("req")?, places: f.take("places")? }))?,
            "done" => record(c, |f| Ok(Self::Done { req: f.take("req")? }))?,
            "error" => record(c, |f| Ok(Self::Error { req: f.take_opt("req")?, error: f.take("error")? }))?,
            _ => return Err(unknown_tag(c, "t", KERNEL_DOWN)),
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for Pointer {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        record(c, |f| {
            Ok(Self {
                kind: f.take("kind")?,
                x: single(f, "x")?,
                y: single(f, "y")?,
                button: or_default(f, "button", a)?,
                clicks: or_default(f, "clicks", a)?,
                dx: crate::wire::single_or_zero(f, "dx")?,
                dy: crate::wire::single_or_zero(f, "dy")?,
                mods: or_default(f, "mods", a)?,
            })
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for Key<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        record(c, |f| {
            Ok(Self {
                kind: f.take("kind")?,
                code: f.take("code")?,
                chars: or_default(f, "chars", a)?,
                unmod: or_default(f, "unmod", a)?,
                mods: or_default(f, "mods", a)?,
            })
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for Ime<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        Ok(match tag(c, "op")? {
            "set" => record(c, |f| {
                Ok(Self::Set { text: f.take("text")?, sel: pair_field(f, "sel")?, replace: pair_opt(f, "replace")? })
            })?,
            "commit" => record(c, |f| Ok(Self::Commit { text: f.take("text")?, replace: pair_opt(f, "replace")? }))?,
            "finish" => Self::Finish,
            "cancel" => Self::Cancel,
            _ => return Err(unknown_tag(c, "op", IME)),
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for Nav<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        Ok(match tag(c, "op")? {
            "back" => Self::Back,
            "forward" => Self::Forward,
            "reload" => Self::Reload,
            "stop" => Self::Stop,
            "go" => record(c, |f| Ok(Self::Go { url: f.take("url")? }))?,
            _ => return Err(unknown_tag(c, "op", NAV)),
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for AppUp<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        Ok(match tag(c, "t")? {
            "hello" => record(c, |f| Ok(Self::Hello { schema: f.take("schema")? }))?,
            "watch" => record(c, |f| Ok(Self::Watch { view: f.take("view")?, on: f.take("on")? }))?,
            "resize" => record(c, |f| {
                Ok(Self::Resize { view: f.take("view")?, w: f.take("w")?, h: f.take("h")?, scale: single(f, "scale")? })
            })?,
            "pointer" => record(c, |f| Ok(Self::Pointer { view: f.take("view")?, ev: f.take("ev")? }))?,
            "key" => record(c, |f| Ok(Self::Key { view: f.take("view")?, ev: f.take("ev")? }))?,
            "ime" => record(c, |f| Ok(Self::Ime { view: f.take("view")?, ev: f.take("ev")? }))?,
            "focus" => record(c, |f| Ok(Self::Focus { view: f.take("view")?, on: f.take("on")? }))?,
            "latched" => record(c, |f| {
                Ok(Self::Latched { view: f.take("view")?, generation: f.take("gen")?, slot: f.take("slot")? })
            })?,
            "nav" => record(c, |f| Ok(Self::Nav { view: f.take("view")?, go: f.take("go")? }))?,
            "open" => record(c, |f| Ok(Self::Open { req: f.take("req")?, url: f.take("url")?, ui: or_default(f, "ui", &a)? }))?,
            "post" => record(c, |f| Ok(Self::Post { view: f.take("view")?, msg: f.take("msg")? }))?,
            "close" => record(c, |f| Ok(Self::Close { view: f.take("view")? }))?,
            "manage" => record(c, |f| Ok(Self::Manage { url: f.take_opt("url")? }))?,
            "extensions" => record(c, |f| Ok(Self::Extensions { req: f.take("req")? }))?,
            "action" => record(c, |f| {
                Ok(Self::Action { req: f.take("req")?, view: f.take("view")?, extension: f.take("extension")? })
            })?,
            _ => return Err(unknown_tag(c, "t", APP_UP)),
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for AppDown<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        Ok(match tag(c, "t")? {
            "hello" => record(c, |f| Ok(Self::Hello { schema: f.take("schema")?, pid: f.take("pid")? }))?,
            "views" => record(c, |f| Ok(Self::Views { views: f.take("views")? }))?,
            "ring" => record(c, |f| {
                Ok(Self::Ring {
                    view: f.take("view")?,
                    generation: f.take("gen")?,
                    w: f.take("w")?,
                    h: f.take("h")?,
                    slots: f.take("slots")?,
                })
            })?,
            "frame" => record(c, |f| {
                Ok(Self::Frame { view: f.take("view")?, generation: f.take("gen")?, slot: f.take("slot")?, seq: f.take("seq")? })
            })?,
            "cursor" => record(c, |f| Ok(Self::Cursor { view: f.take("view")?, shape: f.take("shape")? }))?,
            "ime_rect" => record(c, |f| {
                Ok(Self::ImeRect {
                    view: f.take("view")?,
                    x: single(f, "x")?,
                    y: single(f, "y")?,
                    w: single(f, "w")?,
                    h: single(f, "h")?,
                })
            })?,
            "opened" => record(c, |f| Ok(Self::Opened { req: f.take("req")?, view: f.take("view")? }))?,
            "closed" => record(c, |f| Ok(Self::Closed { view: f.take("view")?, why: f.take("why")? }))?,
            "extensions" => record(c, |f| Ok(Self::Extensions { req: f.take("req")?, extensions: f.take("extensions")? }))?,
            "message" => record(c, |f| Ok(Self::Message { view: f.take("view")?, msg: f.take("msg")? }))?,
            "link" => record(c, |f| Ok(Self::Link { view: f.take("view")?, url: f.take("url")? }))?,
            "error" => record(c, |f| Ok(Self::Error { req: f.take_opt("req")?, error: f.take("error")? }))?,
            _ => return Err(unknown_tag(c, "t", APP_DOWN)),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cbor::{decode, encode};
    use blaze_own::testing::TestHeap;

    fn s(text: &str) -> String<TestHeap> {
        String::from_str_in(text, TestHeap)
    }

    #[test]
    fn messages_round_trip() -> Result<(), crate::cbor::Error<TestHeap>> {
        let a = TestHeap;
        let up: AppUp<TestHeap> = AppUp::Pointer {
            view: 3,
            ev: Pointer { kind: PointerKind::Down, x: 1.5, y: 2.0, button: 0, clicks: 2, dx: 0.0, dy: 0.0, mods: mods::SHIFT },
        };
        assert!(decode::<AppUp<_>, _>(encode(&up, a).as_slice(), a)? == up);
        let down = KernelDown::Opened {
            req: 1,
            view: ViewInfo { view: 7, target: s("T"), size: [1280, 800], scale: 2.0, ..ViewInfo::default_in(a) },
        };
        assert!(decode::<KernelDown<_>, _>(encode(&down, a).as_slice(), a)? == down);
        let ring: AppDown<TestHeap> = AppDown::Ring { view: 7, generation: 2, w: 2560, h: 1600, slots: 3 };
        assert!(decode::<AppDown<_>, _>(encode(&ring, a).as_slice(), a)? == ring);
        let open = AppUp::Open { req: 4, url: s("file:///a/index.html"), ui: true };
        assert!(decode::<AppUp<_>, _>(encode(&open, a).as_slice(), a)? == open);
        let msg = AppDown::Message { view: 7, msg: s(r#"{"t":"ready"}"#) };
        assert!(decode::<AppDown<_>, _>(encode(&msg, a).as_slice(), a)? == msg);
        Ok(())
    }

    #[test]
    fn a_view_that_is_not_ui_writes_no_ui_field() -> Result<(), crate::cbor::Error<TestHeap>> {
        // The kernel's fixtures (KernelDown::Opened, Views) stay byte for byte what they were.
        let a = TestHeap;
        let plain = ViewInfo { view: 1, ..ViewInfo::default_in(a) };
        let ui = ViewInfo { ui: true, ..plain.clone() };
        let plain_bytes = encode(&plain, a);
        assert!(!plain_bytes.as_slice().windows(2).any(|w| w == b"ui"));
        assert!(encode(&ui, a) != plain_bytes);
        assert!(decode::<ViewInfo<_>, _>(encode(&ui, a).as_slice(), a)? == ui);
        Ok(())
    }

    /// The exact names: the same FNV-1a 64 the inline loop computed before (offset 0xcbf29ce484222325, prime
    /// 0x100000001b3), so a host started by an older daemon is found by a newer app.
    #[test]
    fn service_names_are_fnv1a_of_home() {
        let a = service_name(HostPath::from_text("/Users/a/.harness"), TestHeap);
        let b = service_name(HostPath::from_text("/tmp/h"), TestHeap);
        assert_eq!(a.as_str(), "inc.indexable.harness.browser.58b498fd59b90ca9");
        assert_eq!(b.as_str(), "inc.indexable.harness.browser.6cc132ddf2745d9c");
    }

    #[test]
    fn dir_joins_one_slash() {
        assert_eq!(dir(HostPath::from_text("/h"), TestHeap).as_slice(), b"/h/browser");
        assert_eq!(dir(HostPath::from_text("/h/"), TestHeap).as_slice(), b"/h/browser");
    }
}
