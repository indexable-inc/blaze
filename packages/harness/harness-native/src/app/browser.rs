//! The embedded browser in the app (packages/harness/harness-browser's README, "App ⇄ host: Mach" and "In the app"): the
//! Mach link to the daemon's browser host, every `ui.Browser` node drawn as its view's live surface, the browser pane on
//! the right (`hn.WebPane`, its state on `hn.web`), and the person's pointer, keys and input method forwarded to the view
//! that has them.
//!
//! The link. On first use (a node that shows a view, or the pane opened) the app asks the daemon for `browser` once, on a
//! thread of its own (the request blocks until the host is up); the answer names the host's Mach service. The app looks
//! it up, makes a receive port drained on the main queue (harness-mach's `Source`), and sends `AppUp::Hello` with a send
//! right to it. What arrives is queued and handled at the next frame: `Views` (url, title, loading, history), `Ring` (the
//! view's IOSurfaces, into Media), `Frame` (its newest slot, into Media, which latches it once the GPU is done with the
//! one shown and reports `AppUp::Latched` back), `Cursor` (the node's pointer shape), `ImeRect` (the candidate window),
//! `Opened`, `Closed`, `Extensions`, `Error`. Anything refused (no daemon, no host, a lost link, a bad ring) is shown on
//! the plate of every node it leaves without a picture, naming the harness browser and what the daemon or host said;
//! nothing stands in for it. Opening the pane again after a lost link asks the daemon again.
//!
//! On screen. A view is watched (`AppUp::Watch`) while a node showing it is drawn, unwatched when none is. The pane's view
//! is told its box (`AppUp::Resize`, its laid points at the frame's device scale) whenever that changes; a chat card
//! never resizes the page (an agent drives it at its own size): it shows the ring scaled to the card, cut to its shape.
//!
//! Input. The pane's page (or a popup) takes the pointer: moves, presses, releases, leaving and the wheel, in view points
//! with CEF's modifier bits; a press on it gives it `BrowserFocus`, and a press anywhere else takes it away. While a view
//! has it the keys go there (`AppUp::Key` with the Mac key code and the characters) after the bindings in ctx.Browser
//! (cmd+L, cmd+[, cmd+], cmd+R: scene/20-keys.flecs), and the input method's work goes through the window's
//! NSTextInputClient path as `AppUp::Ime` (setMarkedText: Set, insertText: Commit, unmarkText: Finish). A card's press
//! opens its view in the pane; a `web:open:<url>` action (a check's row on a pull request's hover card), an `open:` web
//! link and a chat's link or chip (a pull request, an issue, a page) open that page in the pane as a view of its own
//! ([`App::open_target`]), and so does a file a chat or a cell names, as a `file://` page; Option-pressed, either opens
//! outside (the system's browser, the file's own app).
//!
//! UI views. The app's own pages (packages/harness/web) are views too, opened by key ([`App::ui_view`]) with
//! `AppUp::Open { ui: true }`: the app posts to a page ([`App::ui_post`]: its `window.harnessRecv`) and drains what the
//! page posted ([`App::ui_messages`]: its `window.harnessPost`). A node showing one is drawn like the pane's page: the
//! page is resized to the node's box, takes the pointer, and takes the keys once a press gave the node BrowserFocus. A
//! link the page follows out of itself (`AppDown::Link`) opens in the pane. A lost host's UI views are opened again on
//! the next link, under new numbers; the pane never picks a UI view as its page.
use super::*;
use harness_mach::iosurface::Surface as IoSurface;
use harness_mach::{Msg, RecvPort, SendRight, Source};
use harness_native_render::media::{BrowserSpec, Media, Spec as MediaSpec, browser as mb};
use harness_native_ui_browser_api::{BrowserFocus, BrowserView};
use harness_native_ui_input_api::Cursor;
use harness_native_ui_text_api::Surface;
use harness_proto::browser::{self as hb, KeyKind, PointerKind, mods};
use crate::proto::{self, AppDown, AppUp, H, Reply, Request, owned};

/// The host's protocol in the app's protocol allocator ([`crate::proto::H`]).
type Extension = hb::Extension<H>;
type ViewInfo = hb::ViewInfo<H>;
type Ime = hb::Ime<H>;
type Nav = hb::Nav<H>;
use core::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::mpsc::{Receiver, TryRecvError};

mod drag;
mod fileview;

/// The `file://` URL of absolute path `path`: each byte outside the unreserved set and `/` percent-encoded.
pub(super) fn file_url(path: &str) -> String {
    let mut out = String::from("file://");
    for b in path.bytes() {
        if b.is_ascii_alphanumeric() || b"/-._~".contains(&b) {
            out.push(char::from(b));
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

/// The pane's state, on `hn.web` (scene/widgets/web.flecs): the view it shows (0 none yet), whether it is open (asked
/// for: it shows only once it has a page, [`App::web_shown`]), its width in points as last dragged (0: hn.WebPane's).
#[derive(Component, Clone, Copy, Debug, Default, PartialEq)]
pub struct WebState {
    pub view: u64,
    pub open: bool,
    pub width: f32,
}

pub(super) fn register(world: &World) {
    world.component::<WebState>().writable();
}

const WEB: &str = "hn::web";
/// The page the pane opens on when the host has no view to show it.
const BLANK: &str = "about:blank";
/// The Chrome Web Store, opened in the host's manage window from the extensions menu.
const STORE: &str = "https://chromewebstore.google.com";
/// Mac virtual key codes the edit commands and the address field use.
const KEY_A: u16 = 0;
const KEY_X: u16 = 7;
const KEY_C: u16 = 8;
const KEY_V: u16 = 9;
const KEY_RETURN: u16 = 36;
const KEY_BACKSPACE: u16 = 51;
const KEY_ESCAPE: u16 = 53;
/// The toolbar's glyphs (codicons, like look.rs's): chevron-left, chevron-right, refresh, extensions, close.
const BACK_ICON: &str = "\u{EAB5}";
const FORWARD_ICON: &str = "\u{EAB6}";
const RELOAD_ICON: &str = "\u{EB37}";
const EXT_ICON: &str = "\u{EAE6}";
const CLOSE_ICON: &str = "\u{EA76}";

/// How often a broken link to the host is made again: this many times in this many seconds.
const RECONNECTS: usize = 3;
const RECONNECT_SECS: u64 = 60;

// Each Mach message can carry 256 KiB and eight send rights. A lost ring or latch
// would desynchronize the link, so reconnect on overflow instead of skipping it.
const MAX_PENDING_MESSAGES: usize = 256;

/// What the main-queue handler hands the frame: messages with their port rights, or why the link broke.
#[derive(Default)]
struct Inbox {
    downs: Vec<(AppDown, Vec<SendRight>)>, // alloc: the messages between two frames
    broke: Option<String>,
}

enum Handshake {
    AwaitingHello,
    Accepted,
}

/// The link to the host.
enum Conn {
    /// Not asked yet (nothing has wanted a view).
    Idle,
    /// The daemon is being asked on its thread: the host's Mach service, or the daemon's refusal.
    Asking(Receiver<Result<String, String>>),
    /// A receive source and its latch sink share only this connection's inbox.
    Linked { _source: Source, host: Rc<SendRight>, inbox: Rc<RefCell<Inbox>>, handshake: Handshake },
    /// Why there is no link, naming the harness browser and what refused.
    Failed(String),
}

/// What an `AppUp::Open` or `Action` was for, by its request id.
enum Opening {
    /// A node's `src`.
    Src(String),
    /// The pane, which had no view.
    Pane,
    /// An extension's action popup.
    Popup,
    /// The UI view of this key ([`App::ui_view`]).
    Ui(String),
}

/// A UI view the app asked for ([`App::ui_view`]): a page of the app's own, which talks to it.
struct UiView {
    url: String,
    state: UiState,
}

#[derive(Clone, Debug, PartialEq)]
enum UiState {
    /// To open, once the link is up.
    Want,
    /// `AppUp::Open { ui: true }` sent with this request id.
    Opening(u64),
    Open(u64),
    /// The host refused it or closed it, saying why: it stays so until its url changes or the link is made again.
    Failed(String),
}

pub(super) struct Browser {
    conn: Conn,
    /// When the link was asked for again after breaking ([`Browser::fail`]), within the last RECONNECT_SECS.
    reconnects: Vec<std::time::Instant>, // alloc: at most RECONNECTS
    /// The host was lost and the link is being made again: the pane's view is the old host's, to let go of.
    lost: bool,
    /// The pid the host's last `Hello` gave. A host with another pid numbers its views from one again, so every view
    /// number the app holds from the old one (the pane's, the cards', a chat's links) names nothing, or another page.
    host_pid: Option<u32>,
    latch_set: bool,
    pub(in crate::app) media: Option<Rc<RefCell<Media>>>,
    wake: Wake,
    /// The host's views as its last `Views` said, and whether one has come.
    views: HashMap<u64, ViewInfo>,
    listed: bool,
    opening: HashMap<u64, Opening>,
    next_req: u64,
    /// Each `src` opened, its view; each refused, why.
    opened: HashMap<String, u64>,
    refused: HashMap<String, String>,
    /// Views the host closed, and why; a view's ring or frame it could not take.
    closed: HashMap<u64, String>,
    errors: HashMap<u64, String>,
    /// The host's last error that named no request.
    note: Option<String>,
    watched: BTreeSet<u64>,
    /// The pane's view's box as last sent: points and the device scale's bits.
    sized: HashMap<u64, (u32, u32, u32)>,
    cursors: HashMap<u64, Pointer>,
    ime_rect: HashMap<u64, [f32; 4]>,
    /// The node with BrowserFocus, and the view a press holds (its moves and release go there wherever the pointer is).
    focus: Option<u64>,
    grab: Option<(u64, u64)>,
    /// The view the pointer was last over (it hears Leave when the pointer goes).
    over: Option<(u64, u64)>,
    marked: Option<String>,
    /// The pane's fold: 0 shut, 1 open.
    x: Spring,
    clip: u64,
    pane: u64,
    /// The address field's words while it is edited.
    url: Option<String>,
    menu: bool,
    ext_req: Option<u64>,
    extensions: Option<Vec<Extension>>,
    popup: Option<u64>,
    /// A page to open in the pane as a view of its own once the link is up (a check's log from a chat card, `web:open:`).
    go: Option<String>,
    /// The pane's left edge while it is dragged (drag.rs).
    drag: Option<drag::Grab>,
    /// The UI views, by the key the app named each with.
    ui: BTreeMap<String, UiView>,
    /// What UI views' pages posted (`AppDown::Message`) since the last [`App::ui_messages`].
    ui_inbox: Vec<(u64, String)>, // alloc: the messages between two drains
    /// What the Mach link's buffers and each message's bytes are made in (the app's heap, main thread only).
    alloc: blaze_own::Alloc<'static>,
    /// What the protocol's messages are held in (`App::shared`, src/proto.rs).
    shared: H,
}

impl Browser {
    pub(super) fn new(wake: Wake, clip: u64, pane: u64, alloc: blaze_own::Alloc<'static>, shared: H) -> Self {
        Self {
            conn: Conn::Idle,
            reconnects: Vec::new(),
            lost: false,
            host_pid: None,
            latch_set: false,
            media: None,
            wake,
            views: HashMap::new(),
            listed: false,
            opening: HashMap::new(),
            next_req: 1,
            opened: HashMap::new(),
            refused: HashMap::new(),
            closed: HashMap::new(),
            errors: HashMap::new(),
            note: None,
            watched: BTreeSet::new(),
            sized: HashMap::new(),
            cursors: HashMap::new(),
            ime_rect: HashMap::new(),
            focus: None,
            grab: None,
            over: None,
            marked: None,
            x: Spring::at(0.0),
            clip,
            pane,
            url: None,
            menu: false,
            ext_req: None,
            extensions: None,
            popup: None,
            go: None,
            drag: None,
            ui: BTreeMap::new(),
            ui_inbox: Vec::new(),
            alloc,
            shared,
        }
    }

    /// `s` in the protocol's allocator.
    fn text(&self, s: &str) -> proto::Str {
        proto::text(s, self.shared)
    }

    /// Whether `view` is one of the app's UI views, open now.
    fn is_ui(&self, view: u64) -> bool {
        self.ui.values().any(|u| u.state == UiState::Open(view))
    }

    /// Every UI view is to be opened again: the link that knew them is gone (or a new one is made), and with it the
    /// host's numbers for them.
    fn ui_reset(&mut self) {
        for u in self.ui.values_mut() {
            u.state = UiState::Want;
        }
    }

    fn req(&mut self) -> u64 {
        let r = self.next_req;
        self.next_req += 1;
        r
    }

    /// Send `m` to the host; a refused send breaks the link, naming what was sent and why.
    fn up(&mut self, m: &AppUp) {
        let Conn::Linked { host, handshake: Handshake::Accepted, .. } = &self.conn else { return };
        if let Err(e) = host.send(proto::encode(m, self.shared).as_slice(), &[], self.alloc) {
            self.fail(format!("the harness browser's link broke sending {}: {e}", what(m)));
        }
    }

    fn fail(&mut self, why: String) {
        eprintln!("harness-native: browser: {why}");
        // A link that was up and broke is the host gone (restarted, crashed): the daemon starts another when asked, so
        // the link is asked for again, at most RECONNECTS times in RECONNECT_SECS (a host that keeps dying is said, not
        // chased). Its views went with it: what the app knew of them is dropped, and the pane lets go of its page.
        let now = std::time::Instant::now();
        self.reconnects.retain(|t| now.duration_since(*t).as_secs() < RECONNECT_SECS);
        let again = self.live() && self.reconnects.len() < RECONNECTS;
        if self.live() {
            if let Some(media) = &self.media {
                media.borrow_mut().browser_reset();
            }
            self.latch_set = false;
            self.ui_inbox.clear();
        }
        self.ui_reset();
        if again {
            self.reconnects.push(now);
            self.views.clear();
            self.closed.clear();
            self.errors.clear();
            self.lost = true;
            self.conn = Conn::Idle;
        } else {
            self.conn = Conn::Failed(why);
        }
    }

    fn live(&self) -> bool {
        matches!(self.conn, Conn::Linked { handshake: Handshake::Accepted, .. })
    }

    /// Ask the daemon for the host, once, on a thread of its own.
    fn ask(&mut self) {
        let (tx, rx) = std::sync::mpsc::channel();
        let (wake, a) = (self.wake.clone(), self.shared);
        let spawned = std::thread::Builder::new().name("harness-browser-ask".into()).spawn(move || {
            let r = match crate::link::request(Request::Browser, a) {
                Ok(Ok(Reply::Browser { service, .. })) => Ok(owned(&service)),
                Ok(Ok(other)) => Err(format!("the daemon answered `browser` with {}", proto::describe(&other, a))),
                Ok(Err(e)) => Err(format!("the daemon refused `browser`: {e}")),
                Err(e) => Err(format!("no daemon to ask for it ({}): {e}", crate::link::sock().display())),
            };
            let _ = tx.send(r);
            wake();
        });
        self.conn = match spawned {
            Ok(_) => Conn::Asking(rx),
            Err(e) => Conn::Failed(format!("Not connected to the harness browser: no thread to ask the daemon on: {e}")),
        };
    }

    /// Look up the host's service, make our port and say hello.
    fn connect(&mut self, service: &str) -> Result<(), String> {
        let host = SendRight::look_up(service).map_err(|e| format!("looking up its Mach service {service}: {e}"))?;
        let port = RecvPort::new().map_err(|e| format!("making the app's receive port: {e}"))?;
        let mine = port.make_send().map_err(|e| format!("making a send right to the app's port: {e}"))?;
        let inbox = Rc::new(RefCell::new(Inbox::default()));
        let receiver = inbox.clone();
        let (wake, alloc, a) = (self.wake.clone(), self.alloc, self.shared);
        let handler: harness_mach::Handler = blaze_own::Box::new_in(
            move |m: Result<Msg<&[u8]>, harness_mach::Error>| {
                let mut i = receiver.borrow_mut();
                if i.broke.is_some() {
                    return;
                }
                if i.downs.len() >= MAX_PENDING_MESSAGES {
                    i.broke = Some("browser host message queue full".to_owned());
                    drop(i);
                    wake();
                    return;
                }
                match m {
                    Ok(Msg { body, ports }) => match proto::decode::<AppDown>(body, a) {
                        Ok(d) => i.downs.push((d, ports.into_iter().collect())),
                        Err(e) => i.broke = Some(format!("the host sent {e}")),
                    },
                    Err(e) => i.broke = Some(format!("receiving from the host: {e}")),
                }
                drop(i);
                wake();
            },
            alloc,
        );
        let source = Source::on_main_queue(port, handler, alloc)
        .map_err(|e| format!("draining the app's port on the main queue: {e}"))?;
        // What was asked on an earlier link is answered on that link's port, which is gone: an open still waiting
        // would hold the pane (it opens nothing while one is) forever.
        self.opening.clear();
        self.ext_req = None;
        // Hello resets every host watch, even if a send failed midway through the previous frame's watch list.
        self.watched.clear();
        self.sized.clear();
        self.ui_reset();
        host.send(proto::encode(&AppUp::Hello { schema: harness_proto::SCHEMA }, a).as_slice(), &[&mine], alloc)
            .map_err(|e| format!("sending hello to {service}: {e}"))?;
        self.conn = Conn::Linked { _source: source, host: Rc::new(host), inbox, handshake: Handshake::AwaitingHello };
        Ok(())
    }
}

/// An AppUp's name, for an error.
fn what(m: &AppUp) -> &'static str {
    match m {
        AppUp::Hello { .. } => "hello",
        AppUp::Watch { .. } => "watch",
        AppUp::Resize { .. } => "resize",
        AppUp::Pointer { .. } => "a pointer event",
        AppUp::Key { .. } => "a key",
        AppUp::Ime { .. } => "the input method's text",
        AppUp::Focus { .. } => "focus",
        AppUp::Latched { .. } => "latched",
        AppUp::Nav { .. } => "a navigation",
        AppUp::Open { .. } => "open",
        AppUp::Post { .. } => "a post to a UI view",
        AppUp::Close { .. } => "close",
        AppUp::Manage { .. } => "manage",
        AppUp::Extensions { .. } => "extensions",
        AppUp::Action { .. } => "an extension's action",
    }
}

/// A shape name the host sends (`AppDown::Cursor`) as the pointer the app sets.
fn shape(name: &str) -> Option<Pointer> {
    Some(match name {
        "Arrow" => Pointer::Arrow,
        "Text" => Pointer::Text,
        "VerticalText" => Pointer::VerticalText,
        "Hand" => Pointer::Hand,
        "OpenHand" => Pointer::OpenHand,
        "Grabbing" => Pointer::Grabbing,
        "ResizeLeftRight" => Pointer::ResizeLeftRight,
        "ResizeLeft" => Pointer::ResizeLeft,
        "ResizeRight" => Pointer::ResizeRight,
        "ResizeUpDown" => Pointer::ResizeUpDown,
        "NotAllowed" => Pointer::NotAllowed,
        _ => return None,
    })
}

/// CEF's modifier bits for `m`, with the left button's while it is held.
fn bits(m: KeyMods, held: bool) -> u32 {
    let mut b = 0;
    for (on, bit) in [(m.shift, mods::SHIFT), (m.ctrl, mods::CONTROL), (m.alt, mods::ALT), (m.cmd, mods::COMMAND)] {
        if on {
            b |= bit;
        }
    }
    if held {
        b |= mods::LEFT_BUTTON;
    }
    b
}

/// A URL's host and path, for a card's second line.
fn short(url: &str) -> &str {
    let s = url.split_once("://").map_or(url, |(_, rest)| rest);
    s.strip_prefix("www.").unwrap_or(s).trim_end_matches('/')
}

/// What the address field's words go to: a URL as typed (a scheme, or a dotted host), else a search.
fn address(typed: &str) -> String {
    let t = typed.trim();
    if t.contains("://") || t.starts_with("about:") {
        t.to_owned()
    } else if !t.contains(' ') && t.contains('.') {
        format!("https://{t}")
    } else {
        let q: String = t
            .bytes()
            .map(|b| match b {
                b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'-' | b'_' | b'.' | b'~' => char::from(b).to_string(),
                b' ' => "+".into(),
                _ => format!("%{b:02X}"),
            })
            .collect();
        format!("https://www.google.com/search?q={q}")
    }
}

fn set_if<T: ComponentId + PartialEq + Clone>(e: EntityView<'_>, v: T) {
    if e.try_cloned::<&T>().as_ref() != Some(&v) {
        e.set(v);
    }
}

impl App {
    /// Shown into from `set_media`: Media holds the views' rings.
    pub(in crate::app) fn browser_media(&mut self, media: Rc<RefCell<Media>>) {
        if let Some(old) = self.browser.media.replace(media.clone()) {
            if Rc::ptr_eq(&old, &media) {
                return;
            }
            old.borrow_mut().browser_reset();
        }
        // A new renderer has none of the old rings. Let the next paint request fresh ones for visible views.
        for view in core::mem::take(&mut self.browser.watched) {
            self.browser.up(&AppUp::Watch { view, on: false });
        }
        self.browser.latch_set = false;
    }

    fn web(&self) -> WebState {
        self.world.world_ref().try_lookup(WEB).and_then(|e| e.try_cloned::<&WebState>()).unwrap_or_default()
    }

    fn set_web(&mut self, s: WebState) {
        if let Some(e) = self.world.world_ref().try_lookup(WEB) {
            set_if(e, s);
        }
        self.poke();
    }

    /// The pane's page node.
    fn web_page(&self) -> Option<u64> {
        View::of(self.world.entity_from_id(self.browser.pane)).part("page").map(|p| p.id())
    }

    /// cmd+shift+B: open the pane (on the view it last showed, else the newest, else a new blank one) or shut it.
    pub(super) fn toggle_web(&mut self) {
        let mut s = self.web();
        s.open = !s.open;
        if s.open {
            self.browser.note = None;
            if matches!(self.browser.conn, Conn::Failed(_)) {
                self.browser.conn = Conn::Idle;
            }
            let b = &self.browser;
            if s.view == 0 || b.closed.contains_key(&s.view) || (b.listed && !b.views.contains_key(&s.view)) {
                // Never a UI view: those are the app's own pages, drawn where the app puts them.
                s.view = b.views.values().filter(|i| !i.ui && !b.closed.contains_key(&i.view)).map(|i| i.view).max().unwrap_or(0);
            }
            self.set_web(s);
            self.web_focus_page();
        } else {
            self.web_shut(s);
        }
    }

    /// Shut the pane at `s` (its `open` cleared): the keyboard, the address and the extensions menu leave with it.
    fn web_shut(&mut self, s: WebState) {
        self.set_web(WebState { open: false, ..s });
        self.web_blur();
        self.browser.menu = false;
        self.browser.url = None;
    }

    /// Whether the pane shows: open, with its page's picture in (or a reason the harness browser gave for there being
    /// none: a refused link or open, a view it closed or whose frames it could not take). It never stands open on nothing:
    /// asked for before the page is made and has drawn, it opens on the page's first frame.
    pub(super) fn web_shown(&self) -> bool {
        let s = self.web();
        let b = &self.browser;
        if !s.open {
            return false;
        }
        if matches!(b.conn, Conn::Failed(_)) || b.note.is_some() {
            return true;
        }
        s.view != 0
            && !b.closed.contains_key(&s.view)
            && (b.errors.contains_key(&s.view) || b.media.as_ref().is_some_and(|m| m.borrow().browser_showing(s.view)))
    }

    /// Open `url` in the pane, as a view of its own (the pane shows it once the host made it; what the pane showed stays
    /// a view): the pane opens, the link is asked for if it is not up, and the next frame sends the open.
    fn web_open(&mut self, url: &str) {
        self.browser.note = None;
        if matches!(self.browser.conn, Conn::Failed(_)) {
            self.browser.conn = Conn::Idle;
        }
        self.browser.go = Some(url.to_owned());
        let s = self.web();
        self.set_web(WebState { open: true, ..s });
        self.web_focus_page();
    }

    /// Open what a press on a link names (an `open:` action, a chat's link or inline component: `<url>`, `<path>` or
    /// `<line>:<path>`) in the pane on the right, as a view of its own: a web page, or a file or folder as a `file://`
    /// page (a text file as fileview.rs's page of it: markdown rendered, its line marked). With Option held (`alt`) it opens outside instead, as crate::open says: a page in the system's browser, a
    /// file in the app its kind opens in, at its line.
    pub(crate) fn open_target(&mut self, target: &str, alt: bool) {
        if alt {
            return crate::open::open(target, false);
        }
        let (line, path) = match target.split_once(':') {
            Some((n, rest)) if rest.starts_with('/') && !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) => (n.parse::<u32>().ok(), rest),
            Some(_) | None => (None, target),
        };
        if target.starts_with("https://") || target.starts_with("http://") || target.starts_with("file://") {
            self.web_open(target);
        } else if path.starts_with('/') {
            // A text file as a page of its own (fileview.rs): markdown rendered, the line it was opened at marked. Anything
            // else (a folder, a picture, a page) as the file itself.
            let shown = fileview::page(path, line);
            self.web_open(&file_url(shown.as_deref().and_then(|p| p.to_str()).unwrap_or(path)));
        } else {
            eprintln!("harness-native: open {target:?}: not a web link or an absolute path");
            return;
        }
        self.poke();
    }

    /// Open the pane on `view`, its page focused.
    fn web_show(&mut self, view: u64) {
        let s = self.web();
        self.set_web(WebState { view, open: true, ..s });
        self.web_focus_page();
    }

    fn web_focus_page(&mut self) {
        if let Some(p) = self.web_page() {
            self.browser_focus(Some(p));
        }
    }

    /// Give BrowserFocus to `node` (None: to nothing), telling the views that gain and lose the keyboard.
    pub(super) fn browser_focus(&mut self, node: Option<u64>) {
        if self.browser.focus == node {
            return;
        }
        let old = self.browser.focus.take();
        let old_view = old.and_then(|n| self.node_view(self.world.entity_from_id(n)));
        let new_view = node.and_then(|n| self.node_view(self.world.entity_from_id(n)));
        if let Some(old) = old {
            let e = self.world.entity_from_id(old);
            if e.is_alive() && e.has(BrowserFocus::id()) {
                e.remove(BrowserFocus::id());
            }
        }
        if let Some(v) = old_view {
            self.browser.up(&AppUp::Focus { view: v, on: false });
        }
        if let Some(n) = node {
            self.world.entity_from_id(n).add(BrowserFocus::id());
            self.browser.focus = Some(n);
            if let Some(v) = new_view {
                self.browser.up(&AppUp::Focus { view: v, on: true });
            }
            // The keyboard leaves the tree and the panes.
            self.tree_focus = false;
        }
        self.browser.marked = None;
        self.poke();
    }

    fn web_blur(&mut self) {
        self.browser_focus(None);
    }

    /// Whether a browser view has the keyboard (ctx.Browser).
    pub(super) fn browser_focused(&self) -> bool {
        self.browser.focus.is_some() || self.browser.url.is_some()
    }

    /// cmd+L: edit the pane's address, starting from the page's.
    pub(super) fn web_focus_url(&mut self) {
        let s = self.web();
        if !s.open {
            self.set_web(WebState { open: true, ..s });
        }
        let now = self.browser.views.get(&s.view).map(|v| owned(&v.url)).unwrap_or_default();
        self.browser.url = Some(if now == BLANK { String::new() } else { now });
        self.poke();
    }

    /// Back, forward, reload: the focused view's (the pane's when nothing else has the keys).
    pub(super) fn web_nav(&mut self, go: Nav) {
        let Some(view) = self.browser.focus.and_then(|n| self.node_view(self.world.entity_from_id(n))).or_else(|| {
            let v = self.web().view;
            (v != 0).then_some(v)
        }) else {
            return;
        };
        self.browser.up(&AppUp::Nav { view, go });
        self.poke();
    }

    /// The view a node (a ui.Browser) shows now: its own, or the one its `src` opened.
    fn node_view(&self, e: EntityView<'_>) -> Option<u64> {
        let bv = e.try_cloned::<&BrowserView>()?;
        if bv.view != 0 {
            return Some(bv.view);
        }
        self.browser.opened.get(bv.src.as_str()).copied()
    }

    /// A `web:` action (scene/widgets/web.flecs, a card's press).
    pub(super) fn web_action(&mut self, a: &str) {
        // `show:<view>` (a card) or `show:<view>:<url>` (a chat's page row): the view, while the host still has it;
        // else the page at its address, opened again.
        if let Some(rest) = a.strip_prefix("show:") {
            let (v, url) = rest.split_once(':').map_or((rest, None), |(v, u)| (v, Some(u)));
            let Ok(v) = v.parse::<u64>() else {
                eprintln!("harness-native: browser: no action web:{a}");
                return;
            };
            let b = &self.browser;
            let there = !b.closed.contains_key(&v) && (b.views.contains_key(&v) || !b.listed);
            match url {
                Some(url) if !there => self.web_open(url),
                Some(_) | None => self.web_show(v),
            }
            return;
        }
        if let Some(url) = a.strip_prefix("open:") {
            self.web_open(url);
            self.poke();
            return;
        }
        if let Some(id) = a.strip_prefix("ext:") {
            let view = self.web().view;
            let req = self.browser.req();
            self.browser.opening.insert(req, Opening::Popup);
            let extension = self.browser.text(id);
            self.browser.up(&AppUp::Action { req, view, extension });
            self.browser.menu = false;
            return;
        }
        match a {
            "back" => self.web_nav(Nav::Back),
            "forward" => self.web_nav(Nav::Forward),
            "reload" => self.web_nav(Nav::Reload),
            "url" => self.web_focus_url(),
            "close" => self.toggle_web(),
            "extensions" => {
                self.browser.menu = !self.browser.menu;
                if self.browser.menu {
                    let req = self.browser.req();
                    self.browser.ext_req = Some(req);
                    self.browser.extensions = None;
                    self.browser.up(&AppUp::Extensions { req });
                }
            }
            "manage" => {
                self.browser.menu = false;
                self.browser.up(&AppUp::Manage { url: None });
            }
            "store" => {
                self.browser.menu = false;
                let url = Some(self.browser.text(STORE));
                self.browser.up(&AppUp::Manage { url });
            }
            _ => eprintln!("harness-native: browser: no action web:{a}"),
        }
        self.poke();
    }

    // ---- UI views (harness-browser's README, "UI views") -------------------------------------------------------------

    /// The UI view for `key` at `url`: a page of the app's own (`file://`, or the dev server's `http://localhost`) that
    /// talks to the app ([`App::ui_post`], [`App::ui_messages`]). Asked for once (the link is made if it is not up);
    /// Some once the host has opened it, None before, and None while it is refused or closed ([`App::ui_failed`]
    /// says why). A new `url` for the key (the dev server came or went) closes its view and opens one at the new url.
    /// When the host is lost and the link made again, the view is opened again, under a new number.
    pub(super) fn ui_view(&mut self, key: &str, url: &str) -> Option<u64> {
        let b = &mut self.browser;
        let old = match b.ui.get(key) {
            Some(u) if u.url == url => None,
            Some(u) => Some(u.state.clone()),
            None => Some(UiState::Want),
        };
        let new = old.is_some();
        if let Some(old) = old {
            // The page moved: the view at the old url closes (an open still on its way is closed when it is answered).
            if let UiState::Open(view) = old {
                b.up(&AppUp::Close { view });
            }
            b.ui.insert(key.to_owned(), UiView { url: url.to_owned(), state: UiState::Want });
        }
        let state = b.ui.get(key).map(|u| u.state.clone());
        match state {
            Some(UiState::Open(view)) => Some(view),
            Some(UiState::Want) if b.live() => {
                let req = b.req();
                b.opening.insert(req, Opening::Ui(key.to_owned()));
                let url = b.text(url);
                b.up(&AppUp::Open { req, url, ui: true });
                if let Some(u) = b.ui.get_mut(key) {
                    u.state = UiState::Opening(req);
                }
                self.poke();
                None
            }
            Some(UiState::Want | UiState::Opening(_) | UiState::Failed(_)) | None => {
                if new {
                    // Not linked yet: the next frame asks for the link (`browser_frame_start`), and a later call opens it.
                    self.poke();
                }
                None
            }
        }
    }

    /// Why the UI view for `key` is not there: the host refused or closed it (None: it is open, or on its way).
    pub(super) fn ui_failed(&self, key: &str) -> Option<&str> {
        match &self.browser.ui.get(key)?.state {
            UiState::Failed(why) => Some(why.as_str()),
            UiState::Want | UiState::Opening(_) | UiState::Open(_) => None,
        }
    }

    /// Hand `msg` (JSON text) to UI view `view`'s page: its `window.harnessRecv(msg)`. A view that is not one of the
    /// app's open UI views is refused here, naming it; with no link up the message goes nowhere, said so (the page
    /// says `ready` again on the view a new link opens, and gets the state then).
    pub(super) fn ui_post(&mut self, view: u64, msg: &str) {
        if !self.browser.is_ui(view) {
            eprintln!("harness-native: browser: a post to view {view}, which is not an open UI view, is not sent: {msg}");
            return;
        }
        if !self.browser.live() {
            eprintln!("harness-native: browser: a post to UI view {view} is not sent: the harness browser is not linked");
            return;
        }
        let msg = self.browser.text(msg);
        self.browser.up(&AppUp::Post { view, msg });
    }

    /// What UI views' pages posted (`window.harnessPost`) since the last call, in order: the view and the text.
    pub(super) fn ui_messages(&mut self) -> Vec<(u64, String)> {
        core::mem::take(&mut self.browser.ui_inbox)
    }

    // ---- each frame -----------------------------------------------------------------------------------------------

    /// Before the world's progress: the link (asked, answered, its messages handled), the pane's fold, and every
    /// ui.Browser node's picture key, pointer shape and plate (and a card's title, address and hairline).
    pub(super) fn browser_frame_start(&mut self, dt: f32) {
        let mut nodes: Vec<(u64, BrowserView)> = Vec::new(); // alloc: this frame's browser nodes
        self.world.new_query::<&BrowserView>().each_entity(|e, bv| nodes.push((e.id().0, bv.clone())));
        if core::mem::take(&mut self.browser.lost) {
            // The host that held the pane's page is gone, and another's views are numbered from one again.
            let s = self.web();
            self.set_web(WebState { view: 0, ..s });
        }
        let wanted = self.web().open || !nodes.is_empty() || !self.browser.ui.is_empty();
        if wanted && matches!(self.browser.conn, Conn::Idle) {
            self.browser.ask();
        }
        let answer = match &self.browser.conn {
            Conn::Asking(rx) => Some(rx.try_recv()),
            Conn::Idle | Conn::Linked { .. } | Conn::Failed(_) => None,
        };
        match answer {
            Some(Ok(Ok(service))) => {
                if let Err(e) = self.browser.connect(&service) {
                    self.browser.fail(format!("Not connected to the harness browser: {e}"));
                }
            }
            Some(Ok(Err(e))) => self.browser.fail(format!("Not connected to the harness browser: {e}")),
            Some(Err(TryRecvError::Disconnected)) => {
                self.browser.fail("Not connected to the harness browser: the thread asking the daemon ended".into())
            }
            Some(Err(TryRecvError::Empty)) | None => {}
        }
        self.browser_drain();
        self.browser_latch_sink();
        self.browser_fold(dt);
        // The pane shows its view.
        let s = self.web();
        if let Some(p) = self.web_page() {
            set_if(self.world.entity_from_id(p), BrowserView { view: s.view, src: "".into() });
        }
        // A page asked for (`web:open:`) opens as a view of its own, the pane's once it is made; an open pane with no view
        // gets a blank one. A refused open stays refused (its plate says why) until the pane is opened again.
        if s.open
            && self.browser.live()
            && self.browser.note.is_none()
            && !self.browser.opening.values().any(|o| matches!(o, Opening::Pane))
        {
            let url = match self.browser.go.take() {
                Some(url) => Some(url),
                None if s.view == 0 => Some(BLANK.to_owned()),
                None => None,
            };
            if let Some(url) = url {
                let req = self.browser.req();
                self.browser.opening.insert(req, Opening::Pane);
                let url = self.browser.text(&url);
                self.browser.up(&AppUp::Open { req, url, ui: false });
            }
        }
        for (e, bv) in nodes {
            self.browser_node(e, &bv);
        }
        self.browser_pane();
    }

    /// Media's latch sink: sends `Latched` on the host's right (set once both exist).
    fn browser_latch_sink(&mut self) {
        if self.browser.latch_set {
            return;
        }
        let Some(media) = self.browser.media.clone() else { return };
        let Conn::Linked { host, inbox, handshake: Handshake::Accepted, .. } = &self.browser.conn else { return };
        let (host, inbox) = (Rc::downgrade(host), inbox.clone());
        let (alloc, a, wake) = (self.browser.alloc, self.browser.shared, self.browser.wake.clone());
        media.borrow_mut().set_browser_latch(Box::new(move |view, generation, slot| {
            let Some(h) = host.upgrade() else { return };
            if inbox.borrow().broke.is_some() {
                return;
            }
            if let Err(e) = h.send(proto::encode(&AppUp::Latched { view, generation, slot }, a).as_slice(), &[], alloc) {
                inbox.borrow_mut().broke = Some(format!("the harness browser's link broke sending latched for view {view}: {e}"));
                wake();
            }
        }));
        self.browser.latch_set = true;
    }

    /// Handle what the host sent since the last frame.
    fn browser_drain(&mut self) {
        let Conn::Linked { inbox, .. } = &self.browser.conn else { return };
        let Inbox { downs, broke } = core::mem::take(&mut *inbox.borrow_mut());
        if let Some(why) = broke {
            self.browser.fail(why);
            self.poke_why("browser");
            return;
        }
        if downs.is_empty() {
            return;
        }
        self.poke_why("browser");
        let media = self.browser.media.clone();
        for (d, ports) in downs {
            self.browser_down(d, ports, media.as_ref());
            // A reply sent while handling this message may have broken the link.
            if !self.browser.live() {
                break;
            }
        }
    }

    /// A host other than the one the app last knew answered (the old one crashed or was restarted, and the daemon
    /// started another): forget its view numbers. The rings were already dropped when the link broke.
    fn browser_new_host(&mut self) {
        let b = &mut self.browser;
        b.views.clear();
        b.listed = false;
        b.opened.clear();
        b.refused.clear();
        b.closed.clear();
        b.errors.clear();
        b.watched.clear();
        b.sized.clear();
        b.cursors.clear();
        b.ime_rect.clear();
        b.popup = None;
        b.grab = None;
        b.over = None;
        let s = self.web();
        self.set_web(WebState { view: 0, ..s });
    }

    /// The pane's view is gone (the host closed it, or no longer lists it): it moves to the newest page left, or shuts
    /// when none is. The pane never stands on a view that names nothing.
    fn web_gone(&mut self, view: u64) {
        let s = self.web();
        if s.view != view {
            return;
        }
        let b = &self.browser;
        match b.views.values().filter(|i| !i.ui && i.view != view && !b.closed.contains_key(&i.view)).map(|i| i.view).max() {
            Some(next) => self.set_web(WebState { view: next, ..s }),
            None => self.web_shut(WebState { view: 0, ..s }),
        }
    }

    fn browser_down(&mut self, d: AppDown, ports: Vec<SendRight>, media: Option<&Rc<RefCell<Media>>>) {
        let b = &mut self.browser;
        if !ports.is_empty() && !matches!(&d, AppDown::Ring { .. }) {
            b.fail(format!("the harness browser sent {} ports with a message other than a ring", ports.len()));
            return;
        }
        if !b.live() && !matches!(&d, AppDown::Hello { .. }) {
            let why = if let AppDown::Error { req: None, error } = &d {
                format!("the harness browser refused hello: {error}")
            } else {
                "the harness browser sent a message before hello".into()
            };
            b.fail(why);
            return;
        }
        match d {
            AppDown::Hello { schema, pid } => {
                if b.live() {
                    b.fail("the harness browser sent a second hello".into());
                    return;
                }
                if schema != harness_proto::SCHEMA {
                    b.fail(format!("the harness browser speaks schema {schema}, expected {}", harness_proto::SCHEMA));
                    return;
                }
                let Conn::Linked { handshake, .. } = &mut b.conn else { return };
                *handshake = Handshake::Accepted;
                if b.host_pid.replace(pid).is_some_and(|old| old != pid) {
                    self.browser_new_host();
                }
            }
            AppDown::Views { views } => {
                b.views = views.into_iter().map(|v| (v.view, v)).collect();
                b.listed = true;
                // Whatever the app held that the host no longer lists is gone with it. The host lists a view before it
                // answers its open (host.rs `open`), so a view just opened is never mistaken for a gone one.
                let gone: BTreeSet<u64> = b.opened.values().chain(b.popup.iter()).chain(b.watched.iter()).copied().filter(|v| !b.views.contains_key(v)).collect(); // alloc: rarely any
                b.opened.retain(|_, v| b.views.contains_key(v));
                if b.popup.is_some_and(|p| !b.views.contains_key(&p)) {
                    b.popup = None;
                }
                for v in &gone {
                    b.watched.remove(v);
                    b.sized.remove(v);
                    if let Some(m) = media {
                        m.borrow_mut().browser_forget(*v);
                    }
                }
                let pane = self.web().view;
                if pane != 0 && !self.browser.views.contains_key(&pane) {
                    self.web_gone(pane);
                }
            }
            AppDown::Ring { view, generation, w, h, slots } => {
                let Some(media) = media else { return };
                if ports.len() != usize::from(slots) {
                    b.errors.insert(
                        view,
                        format!("the harness browser sent view {view}'s ring generation {generation} with {} ports for {slots} slots", ports.len()),
                    );
                    return;
                }
                let surfaces: Result<Vec<IoSurface>, String> = ports
                    .iter()
                    .enumerate()
                    .map(|(i, p)| IoSurface::from_port(p).map_err(|e| format!("view {view}'s ring slot {i}: {e}")))
                    .collect();
                match surfaces.and_then(|s| media.borrow_mut().browser_ring(view, generation, w, h, s)) {
                    Ok(()) => {
                        b.errors.remove(&view);
                    }
                    Err(e) => {
                        b.errors.insert(view, format!("the harness browser's frames: {e}"));
                    }
                }
            }
            AppDown::Frame { view, generation, slot, seq } => {
                let Some(media) = media else { return };
                if let Err(e) = media.borrow_mut().browser_frame(view, generation, slot, seq) {
                    b.errors.insert(view, format!("the harness browser's frames: {e}"));
                }
            }
            AppDown::Cursor { view, shape: name } => match shape(&name) {
                Some(p) => {
                    b.cursors.insert(view, p);
                }
                None => eprintln!("harness-native: browser: view {view}'s pointer shape {name:?} is not one the app knows"),
            },
            AppDown::ImeRect { view, x, y, w, h } => {
                b.ime_rect.insert(view, [x, y, w, h]);
            }
            AppDown::Opened { req, view } => match b.opening.remove(&req) {
                Some(Opening::Src(src)) => {
                    b.opened.insert(src, view);
                }
                Some(Opening::Pane) => {
                    let s = self.web();
                    self.set_web(WebState { view, ..s });
                }
                Some(Opening::Popup) => b.popup = Some(view),
                Some(Opening::Ui(key)) => match b.ui.get_mut(&key) {
                    Some(u) if u.state == UiState::Opening(req) => u.state = UiState::Open(view),
                    // Asked for at a url it no longer has (or no longer asked for at all): a newer open stands in for it.
                    Some(_) | None => b.up(&AppUp::Close { view }),
                },
                None => {}
            },
            AppDown::Closed { view, why } => {
                if let Some((key, u)) = b.ui.iter_mut().find(|(_, u)| u.state == UiState::Open(view)) {
                    let error = format!("the harness browser closed UI view {view} ({}) of {key}: {why}", u.url);
                    eprintln!("harness-native: browser: {error}");
                    u.state = UiState::Failed(error);
                }
                b.closed.insert(view, owned(&why));
                b.watched.remove(&view);
                b.sized.remove(&view);
                if b.popup == Some(view) {
                    b.popup = None;
                }
                if let Some(m) = media {
                    m.borrow_mut().browser_forget(view);
                }
                self.web_gone(view);
            }
            AppDown::Extensions { req, extensions } => {
                if b.ext_req == Some(req) {
                    b.extensions = Some(extensions.into_iter().collect());
                }
            }
            AppDown::Message { view, msg } => {
                if b.ui_inbox.len() >= MAX_PENDING_MESSAGES {
                    b.fail(format!("browser UI message queue full for view {view}"));
                    return;
                }
                b.ui_inbox.push((view, owned(&msg)));
            }
            AppDown::Link { view, url } => {
                // A UI view's page went for a link outside it: the link opens where a chat's would.
                eprintln!("harness-native: browser: UI view {view} opens {url}");
                self.open_target(&url, false);
            }
            AppDown::Error { req, error } => {
                let error = owned(&error);
                eprintln!("harness-native: browser: the host refused: {error}");
                match req.and_then(|r| b.opening.remove(&r).map(|o| (r, o))) {
                    Some((_, Opening::Src(src))) => {
                        b.refused.insert(src, error);
                    }
                    Some((r, Opening::Ui(key))) => {
                        if let Some(u) = b.ui.get_mut(&key).filter(|u| u.state == UiState::Opening(r)) {
                            u.state = UiState::Failed(error);
                        }
                    }
                    Some((_, Opening::Pane | Opening::Popup)) | None => b.note = Some(error),
                }
            }
        }
    }

    /// Spring the pane's clip toward its width (shown) or 0 (shut, or first opened with no page yet), on the sidebar's
    /// spring; the pane keeps its full width.
    fn browser_fold(&mut self, dt: f32) {
        let mut moved = false;
        let full = self.web_width();
        // Out already and still open: it stays out while a page opened in it loads (the new view has no frame yet, so
        // `web_shown` is false for a moment), never folding away and coming out again.
        let stays = self.web().open && self.browser.x.x > 0.0;
        let target = f32::from(u8::from(self.web_shown() || stays));
        let w = self.world.world_ref();
        if !self.browser.x.settled(target) {
            let tune = crate::look::tune(w, "sidebar");
            if !settle(&mut self.browser.x, target, tune, dt) {
                self.browser.x = Spring::at(target);
            }
            moved = true;
        }
        let pane = w.entity_from_id(self.browser.pane);
        if let Some(mut z) = pane.try_cloned::<&Size>() {
            z.w = Sizing::fixed(full);
            set_if(pane, z);
        }
        let clip = w.entity_from_id(self.browser.clip);
        if let Some(mut z) = clip.try_cloned::<&Size>() {
            // The seam's hairline rides with it.
            z.w = Sizing::fixed(((full + 1.0) * self.browser.x.x.clamp(0.0, 1.0)).round());
            set_if(clip, z);
        }
        if moved {
            self.poke();
        }
    }

    /// Why a node shows no picture (empty: it has one).
    fn plate_words(&self, view: Option<u64>, src: &str) -> String {
        let b = &self.browser;
        if let Conn::Failed(why) = &b.conn {
            return why.clone();
        }
        let Some(view) = view else {
            if let Some(why) = b.refused.get(src) {
                return format!("The harness browser could not open {src}: {why}");
            }
            if let Some(why) = b.note.as_ref().filter(|_| src.is_empty()) {
                return format!("The harness browser refused: {why}");
            }
            // The pane has no page only while it folds away (it shuts when its last page goes): no words over it.
            return if src.is_empty() { String::new() } else { format!("Opening {}", short(src)) };
        };
        if let Some(why) = b.closed.get(&view) {
            return format!("The harness browser closed this page: {why}");
        }
        if let Some(why) = b.errors.get(&view) {
            return why.clone();
        }
        if !b.live() {
            return "Connecting to the harness browser".into();
        }
        if b.listed && !b.views.contains_key(&view) {
            return format!("The harness browser has no view {view}");
        }
        if b.media.as_ref().is_some_and(|m| m.borrow().browser_showing(view)) { String::new() } else { "Loading".into() }
    }

    /// Fill one ui.Browser node, and the card around it when it is one.
    fn browser_node(&mut self, node: u64, bv: &BrowserView) {
        let e = self.world.entity_from_id(node);
        let src = bv.src.as_str();
        let mut view = self.node_view(e);
        if view.is_none()
            && !src.is_empty()
            && self.browser.live()
            && !self.browser.refused.contains_key(src)
            && !self.browser.opening.values().any(|o| matches!(o, Opening::Src(s) if s == src))
        {
            let req = self.browser.req();
            self.browser.opening.insert(req, Opening::Src(src.to_owned()));
            let url = self.browser.text(src);
            self.browser.up(&AppUp::Open { req, url, ui: false });
        }
        if view.is_some_and(|v| v == 0) {
            view = None;
        }
        let v = View::of(e);
        // The pane's page and a UI view's node draw the page at their own box (the page is resized to it, and takes
        // the pointer); a card shows a page at the page's size, scaled to it.
        let own = Some(e.id().0) == self.web_page() || view.is_some_and(|v| self.browser.is_ui(v));
        if let Some(pic) = v.part("pic") {
            set_if(pic.entity(), Surface { key: view.map_or(0, mb::key), cover: i32::from(!own) });
            let shape = view.and_then(|v| self.browser.cursors.get(&v).copied()).unwrap_or(Pointer::Arrow);
            set_if(pic.entity(), Cursor { shape: if own || e.has(BrowserFocus::id()) { shape } else { Pointer::Arrow } });
        }
        let words = self.plate_words(view, src);
        if let Some(t) = v.part("plate").and_then(|p| p.part("text")) {
            t.text(&words);
        }
        let info = view.and_then(|v| self.browser.views.get(&v));
        if own {
            return;
        }
        // A card (hn.GenBrowser): its shape follows the page's, its press opens the pane on it.
        if let Some([width, height]) = info.map(|i| i.size) {
            if width > 0 && height > 0 {
                let ratio = crate::app::scalar(f64::from(width) / f64::from(height));
                set_if(e, harness_native_ui_layout_api::Aspect { ratio });
            }
        }
        let Some(card) = e.parent().map(View::of).filter(|c| c.part("meta").is_some()) else { return };
        if let Some(v) = view {
            card.action(&format!("web:show:{v}"));
        }
        let (title, url, loading) = info.map_or((String::new(), src.to_owned(), view.is_none() && !src.is_empty()), |i| {
            (if i.title.is_empty() { short(&i.url).to_owned() } else { owned(&i.title) }, owned(&i.url), i.loading)
        });
        if let Some(m) = card.part("meta") {
            if let Some(t) = m.part("title") {
                t.text(&title);
            }
            if let Some(u) = m.part("url") {
                u.text(short(&url));
            }
        }
        if let Some(l) = card.part("load") {
            hairline(l.entity(), loading);
        }
    }

    /// The pane's toolbar, hairline, extensions menu and popup.
    fn browser_pane(&mut self) {
        let w = self.world.world_ref();
        let pane = View::of(w.entity_from_id(self.browser.pane));
        let s = self.web();
        let info = self.browser.views.get(&s.view).cloned();
        if let Some(bar) = pane.part("bar") {
            // The toolbar is out of the way: the page fills the pane, and the bar (back, forward, reload, the address,
            // close) comes while the address is edited (cmd+L), the extensions menu is open, or the pointer is at the
            // pane's top (over the bar, or the strip of the page it would take), so the pane can be closed with the
            // pointer.
            let reach = view::prefab(self.world.world_ref(), "hn.WebPane")
                .and_then(|p| View::of(p).part("bar"))
                .and_then(|b| b.entity().try_cloned::<&Size>())
                .map_or(0.0, |s| s.h.value);
            let near = pane.entity().try_cloned::<&Laid>().is_some_and(|l| {
                let (px, py) = (self.pointer.x, self.pointer.y);
                l.w > 0.0 && px >= l.x && px < l.x + l.w && py >= l.y && py < l.y + reach
            });
            let want = if self.browser.url.is_some() || self.browser.menu || near {
                view::prefab(self.world.world_ref(), "hn.WebPane").and_then(|p| View::of(p).part("bar")).and_then(|b| b.entity().try_cloned::<&Size>())
            } else {
                bar.entity().try_cloned::<&Size>().map(|s| Size { h: Sizing::fixed(0.0), ..s })
            };
            if let Some(want) = want {
                if bar.entity().try_cloned::<&Size>() != Some(want) {
                    bar.set(want);
                }
            }
            for (part, glyph) in
                [("back", BACK_ICON), ("forward", FORWARD_ICON), ("reload", RELOAD_ICON), ("ext", EXT_ICON), ("close", CLOSE_ICON)]
            {
                if let Some(i) = bar.part(part).and_then(|b| b.part("icon")) {
                    i.icon(glyph);
                }
            }
            if let Some(t) = bar.part("url").and_then(|u| u.part("text")) {
                let shown = match &self.browser.url {
                    Some(draft) => format!("{draft}\u{258F}"),
                    None => info.as_ref().map(|i| owned(&i.url)).filter(|u| u != BLANK).unwrap_or_default(),
                };
                t.text(&shown);
            }
        }
        if let Some(l) = pane.part("page").and_then(|p| p.part("load")) {
            hairline(l.entity(), info.as_ref().is_some_and(|i| i.loading));
        }
        let Some(holder) = pane.part("menu") else { return };
        let menu = self.browser.menu && s.open;
        let popup = self.browser.popup.filter(|_| s.open);
        let floats = menu.then_some(("plate", "hn.WebMenu", 0u64)).into_iter().chain(popup.map(|p| ("popup", "hn.WebPopup", p)));
        let ext = pane.part("bar").and_then(|b| b.part("ext")).map(|b| b.id());
        let bar = pane.part("bar").map(|b| b.id());
        let rows = self.web_menu_rows();
        let hovered: Vec<u64> = w
            .entity_named(APP)
            .target(Hovered::id(), 0)
            .map(|t| core::iter::successors(Some(t), |n| n.parent()).take(4).map(|n| n.id().0).collect())
            .unwrap_or_default();
        view::for_each_of(holder, floats, |f, view, _| {
            if view == 0 {
                if let Some(x) = ext {
                    f.anchored(x);
                }
                let keyed = rows.iter().enumerate().map(|(i, r)| (format!("r{i}"), r.0, r));
                view::for_each_of(f, keyed, |row, (_, label, about, action), _| {
                    if let Some(l) = row.part("label") {
                        l.text(label);
                    }
                    if let Some(a) = row.part("about") {
                        a.text(about);
                    }
                    if !action.is_empty() {
                        row.action(action);
                        view::menu::light(row.entity(), hovered.contains(&row.id()));
                    }
                });
            } else {
                if let Some(b) = bar {
                    f.anchored(b);
                }
                if let Some(p) = f.part("page") {
                    set_if(p.entity(), BrowserView { view, src: "".into() });
                }
            }
        });
    }

    /// The extensions menu's rows: (prefab, label, about, action).
    fn web_menu_rows(&self) -> Vec<(&'static str, String, String, String)> {
        let mut rows = Vec::new();
        match &self.browser.extensions {
            None => rows.push(("ui.MenuNote", "Reading the extensions".to_owned(), String::new(), String::new())),
            Some(list) if list.iter().all(|e| !e.enabled) => {
                rows.push(("ui.MenuNote", "No extensions installed".to_owned(), String::new(), String::new()));
            }
            Some(list) => {
                for x in list.iter().filter(|e| e.enabled) {
                    let (about, action) = match &x.popup {
                        Some(_) => (owned(&x.version), format!("web:ext:{}", x.id)),
                        None => ("No popup".to_owned(), String::new()),
                    };
                    rows.push((if action.is_empty() { "ui.MenuNote" } else { "ui.MenuItem" }, owned(&x.name), about, action));
                }
            }
        }
        rows.push(("ui.MenuSep", String::new(), String::new(), String::new()));
        rows.push(("ui.MenuItem", "Manage extensions\u{2026}".into(), String::new(), "web:manage".into()));
        rows.push(("ui.MenuItem", "Chrome Web Store\u{2026}".into(), String::new(), "web:store".into()));
        rows
    }

    /// After the paint: which views are on screen (their rings kept, watched; the rest unwatched), and the boxes of the
    /// views drawn at their own size: the pane's, and each UI view's.
    pub(super) fn browser_frame_end(&mut self, d: &mut Draw, scale: f32) {
        if !self.browser.live() {
            return;
        }
        let w = self.world.world_ref();
        let pane_page = self.web_page();
        let open = self.web().open;
        let mut shown: BTreeSet<u64> = BTreeSet::new();
        let mut boxes: Vec<(u64, Laid)> = Vec::new(); // alloc: this frame's sized views, the pane's and the UI views'
        let mut nodes = Vec::new();
        w.new_query::<&BrowserView>().each_entity(|e, _| nodes.push(e.id().0));
        for n in nodes {
            let e = w.entity_from_id(n);
            let Some(view) = self.node_view(e).filter(|v| *v != 0) else { continue };
            let pane = Some(n) == pane_page;
            if d.surface_keys.contains(&mb::key(view)) || (pane && open) {
                shown.insert(view);
                if pane || self.browser.is_ui(view) {
                    if let Some(l) = View::of(e).part("pic").and_then(|p| p.entity().try_cloned::<&Laid>()) {
                        boxes.push((view, l));
                    }
                }
            }
        }
        for &view in &shown {
            d.media.push(MediaSpec::Browser(BrowserSpec { view }));
        }
        let gone: Vec<u64> = self.browser.watched.difference(&shown).copied().collect();
        let new: Vec<u64> = shown.difference(&self.browser.watched).copied().collect();
        for view in gone {
            self.browser.watched.remove(&view);
            self.browser.up(&AppUp::Watch { view, on: false });
        }
        for view in new {
            self.browser.watched.insert(view);
            self.browser.up(&AppUp::Watch { view, on: true });
        }
        for (view, l) in boxes.into_iter().filter(|(_, l)| l.w >= 1.0 && l.h >= 1.0) {
            let pixels = |size: f32| u32::try_from(crate::app::whole(size.round())).unwrap_or(u32::MAX);
            let at = (pixels(l.w), pixels(l.h), scale.to_bits());
            if self.browser.sized.get(&view) != Some(&at) {
                self.browser.sized.insert(view, at);
                self.browser.up(&AppUp::Resize { view, w: at.0, h: at.1, scale });
            }
        }
    }

    // ---- input ----------------------------------------------------------------------------------------------------

    /// The live browser node under the pointer (the pane's page, a popup's, a UI view's, or a node with BrowserFocus):
    /// the node, its view and its picture's box.
    fn browser_under(&self) -> Option<(u64, u64, Laid)> {
        let w = self.world.world_ref();
        let hit = w.entity_named(APP).target(Hovered::id(), 0)?;
        let node = core::iter::successors(Some(hit), |n| n.parent()).take(4).find(|n| n.has(BrowserView::id()))?;
        let id = node.id().0;
        let live = Some(id) == self.web_page()
            || node.has(BrowserFocus::id())
            || self.node_view(node).is_some_and(|v| self.browser.popup == Some(v) || self.browser.is_ui(v));
        if !live {
            return None;
        }
        let view = self.node_view(node).filter(|v| *v != 0)?;
        let l = View::of(node).part("pic")?.entity().try_cloned::<&Laid>()?;
        Some((id, view, l))
    }

    /// The box of the view `view`'s live node (for a grab, wherever the pointer is now).
    fn browser_box(&self, node: u64) -> Option<Laid> {
        View::of(self.world.entity_from_id(node)).part("pic")?.entity().try_cloned::<&Laid>()
    }

    fn browser_pointer(&mut self, view: u64, l: Laid, kind: PointerKind, button: u8, clicks: u8, m: KeyMods) {
        let (x, y) = (self.pointer.x - l.x, self.pointer.y - l.y);
        let held = self.browser.grab.is_some() && !matches!(kind, PointerKind::Up);
        let ev = hb::Pointer { kind, x, y, button, clicks, dx: 0.0, dy: 0.0, mods: bits(m, held) };
        self.browser.up(&AppUp::Pointer { view, ev });
    }

    /// The pointer moved: to the view a press holds, else the live view under it (the one it left hears Leave). True
    /// when a view took it.
    pub(super) fn browser_pointer_move(&mut self, m: KeyMods) -> bool {
        if let Some((node, view)) = self.browser.grab {
            if let Some(l) = self.browser_box(node) {
                self.browser_pointer(view, l, PointerKind::Move, 0, 0, m);
            }
            return true;
        }
        let under = self.browser_under();
        let now = under.map(|(n, v, _)| (n, v));
        if let Some((n, v)) = self.browser.over.filter(|o| Some(*o) != now) {
            if let Some(l) = self.browser_box(n) {
                self.browser_pointer(v, l, PointerKind::Leave, 0, 0, m);
            }
        }
        self.browser.over = now;
        let Some((_, view, l)) = under else { return false };
        self.browser_pointer(view, l, PointerKind::Move, 0, 0, m);
        true
    }

    /// A press: on a live view it focuses it and goes there (true); anywhere else the views lose the keyboard, the
    /// address field its edit, and the extensions menu closes unless the press is on it.
    pub(super) fn browser_pointer_down(&mut self, b: Button, clicks: isize, m: KeyMods) -> bool {
        let button = match b {
            Button::Left => 0,
            Button::Middle => 1,
            Button::Right => 2,
            Button::None | Button::WheelUp | Button::WheelDown => return false,
        };
        if let Some((node, view, l)) = self.browser_under() {
            self.browser.url = None;
            self.browser.menu = false;
            self.browser_focus(Some(node));
            self.browser.grab = Some((node, view));
            let clicks = u8::try_from(clicks.max(1)).unwrap_or(u8::MAX);
            self.browser_pointer(view, l, PointerKind::Down, button, clicks, m);
            return true;
        }
        let w = self.world.world_ref();
        let on = |part: &str| {
            let pane = View::of(w.entity_from_id(self.browser.pane));
            let Some(target) = pane.part(part).map(|p| p.id()) else { return false };
            w.entity_named(APP)
                .target(Hovered::id(), 0)
                .is_some_and(|h| core::iter::successors(Some(h), |n| n.parent()).take(12).any(|n| n.id().0 == target))
        };
        let (on_menu, on_bar) = (on("menu"), on("bar"));
        if !on_menu && !on_bar {
            self.browser.menu = false;
            self.browser.url = None;
            if self.browser.focus.is_some() {
                self.web_blur();
            }
        }
        false
    }

    /// A release: to the view the press went to (true).
    pub(super) fn browser_pointer_up(&mut self, b: Button, m: KeyMods) -> bool {
        let Some((node, view)) = self.browser.grab.take() else { return false };
        let button = match b {
            Button::Middle => 1,
            Button::Right => 2,
            Button::Left | Button::None | Button::WheelUp | Button::WheelDown => 0,
        };
        if let Some(l) = self.browser_box(node) {
            let clicks = u8::try_from(self.press.0.max(1)).unwrap_or(u8::MAX);
            self.browser_pointer(view, l, PointerKind::Up, button, clicks, m);
        }
        true
    }

    /// A scroll over a live view: to the page, in points, positive down and right as the page scrolls (true).
    pub(super) fn browser_wheel(&mut self, ev: &Wheel, m: KeyMods) -> bool {
        let Some((_, view, l)) = self.browser_under() else { return false };
        let z = self.zoom();
        // AppKit's deltas are positive when the content moves down (toward the top of the page); lines are 40 points.
        let k = if ev.precise { 1.0 / z } else { 40.0 };
        let (x, y) = (self.pointer.x - l.x, self.pointer.y - l.y);
        let ev = hb::Pointer { kind: PointerKind::Wheel, x, y, button: 0, clicks: 0, dx: -ev.dx * k, dy: -ev.dy * k, mods: bits(m, false) };
        self.browser.up(&AppUp::Pointer { view, ev });
        true
    }

    /// The view with the keyboard, when its node is alive.
    fn focused_view(&self) -> Option<u64> {
        let n = self.browser.focus?;
        let e = self.world.entity_from_id(n);
        if !e.is_alive() {
            return None;
        }
        self.node_view(e).filter(|v| *v != 0)
    }

    /// A key no binding took: into the address field while it is edited, else to the focused view (true).
    pub(super) fn browser_key(&mut self, k: &term::KeyIn<'_>) -> bool {
        if let Some(draft) = self.browser.url.as_mut() {
            if matches!(k.action, KeyAction::Release) || k.mods.cmd || k.mods.ctrl {
                return true;
            }
            match k.code {
                KEY_RETURN => {
                    let url = address(draft);
                    self.browser.url = None;
                    if !url.is_empty() {
                        let view = self.web().view;
                        if view != 0 {
                            let url = self.browser.text(&url);
                            self.browser.up(&AppUp::Nav { view, go: Nav::Go { url } });
                        }
                    }
                    self.web_focus_page();
                }
                KEY_ESCAPE => {
                    self.browser.url = None;
                    self.web_focus_page();
                }
                KEY_BACKSPACE => {
                    draft.pop();
                }
                _ => draft.push_str(k.text),
            }
            self.poke();
            return true;
        }
        let Some(view) = self.focused_view() else { return false };
        if k.composing {
            return true;
        }
        let mods = bits(k.mods, false) | if matches!(k.action, KeyAction::Repeat) { mods::IS_REPEAT } else { 0 };
        let unmod = self.browser.text(&k.unshifted.map(String::from).unwrap_or_default());
        let release = matches!(k.action, KeyAction::Release);
        let kind = if release { KeyKind::Up } else { KeyKind::Down };
        let chars = self.browser.text(k.text);
        self.browser.up(&AppUp::Key { view, ev: hb::Key { kind, code: k.code, chars: chars.clone(), unmod: unmod.clone(), mods } });
        // What the key typed, as CEF's CHAR events (not for Command or Control chords: those are commands).
        if !release && !k.text.is_empty() && !k.mods.cmd && !k.mods.ctrl {
            self.browser.up(&AppUp::Key { view, ev: hb::Key { kind: KeyKind::Char, code: k.code, chars, unmod, mods } });
        }
        true
    }

    /// An edit command (Command-A, -C, -X, -V from the menu or its key) for the focused view: sent as its keys, so the page
    /// does it with its own pasteboard (true).
    pub(super) fn browser_edit(&mut self, code: u16) -> bool {
        let Some(view) = self.focused_view() else { return false };
        let c = match code {
            KEY_A => "a",
            KEY_X => "x",
            KEY_C => "c",
            KEY_V => "v",
            _ => "",
        };
        let mods = mods::COMMAND;
        for kind in [KeyKind::Down, KeyKind::Up] {
            let (chars, unmod) = (self.browser.text(c), self.browser.text(c));
            self.browser.up(&AppUp::Key { view, ev: hb::Key { kind, code, chars, unmod, mods } });
        }
        true
    }

    pub(super) fn browser_copy(&mut self) -> bool {
        self.browser_edit(KEY_C)
    }

    pub(super) fn browser_cut(&mut self) -> bool {
        self.browser_edit(KEY_X)
    }

    pub(super) fn browser_select_all(&mut self) -> bool {
        self.browser_edit(KEY_A)
    }

    /// Text pasted: into the address field while it is edited (its first line), else the focused page pastes its own.
    pub(super) fn browser_paste(&mut self, text: &str) -> bool {
        if let Some(draft) = self.browser.url.as_mut() {
            draft.push_str(text.lines().next().unwrap_or(""));
            self.poke();
            return true;
        }
        self.browser_edit(KEY_V)
    }

    /// Text an input method, the emoji picker or dictation committed (insertText:): the focused view's (true).
    pub(super) fn browser_commit(&mut self, text: &str) -> bool {
        if let Some(draft) = self.browser.url.as_mut() {
            draft.push_str(text);
            self.poke();
            return true;
        }
        let Some(view) = self.focused_view() else { return false };
        self.browser.marked = None;
        let text = self.browser.text(text);
        self.browser.up(&AppUp::Ime { view, ev: Ime::Commit { text, replace: None } });
        self.poke();
        true
    }

    /// The input method's marked text (setMarkedText:, unmarkText): the focused view's composition (true).
    pub(super) fn browser_set_marked(&mut self, text: Option<&str>) -> bool {
        if self.browser.url.is_some() {
            return true;
        }
        let Some(view) = self.focused_view() else { return false };
        let ev = match text {
            Some(s) if !s.is_empty() => {
                let Ok(n) = u32::try_from(s.encode_utf16().count()) else {
                    eprintln!("harness-native: browser composition exceeds the UTF-16 selection range");
                    return false;
                };
                self.browser.marked = Some(s.to_owned());
                Ime::Set { text: self.browser.text(s), sel: [n, n], replace: None }
            }
            Some(_) => {
                self.browser.marked = None;
                Ime::Cancel
            }
            None => {
                if self.browser.marked.take().is_none() {
                    return true;
                }
                Ime::Finish
            }
        };
        self.browser.up(&AppUp::Ime { view, ev });
        self.poke();
        true
    }

    /// The focused view's marked text (Some: a view has the keyboard).
    pub(super) fn browser_marked(&self) -> Option<Option<String>> {
        self.focused_view()?;
        Some(self.browser.marked.clone())
    }

    /// Where the input method's candidate window goes (window points): the focused view's composition, as its host said.
    pub(super) fn browser_caret_rect(&self) -> Option<Option<[f32; 4]>> {
        let view = self.focused_view()?;
        let l = self.browser_box(self.browser.focus?)?;
        let z = self.zoom();
        Some(self.browser.ime_rect.get(&view).map(|&[x, y, w, h]| [(l.x + x) * z, (l.y + y) * z, w * z, h * z]))
    }
}

/// A loading hairline: across its row while `on`, else none.
fn hairline(e: EntityView<'_>, on: bool) {
    if let Some(mut z) = e.try_cloned::<&Size>() {
        z.w = if on { Sizing::GROW } else { Sizing::fixed(0.0) };
        set_if(e, z);
    }
}
