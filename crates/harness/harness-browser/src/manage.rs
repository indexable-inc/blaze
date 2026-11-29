//! The manage window: one Chrome-style CEF Views window of the host's own (`CEF_RUNTIME_STYLE_CHROME`, with Chrome's
//! toolbar), in the same profile as the views, where the Web Store installs and where an extension's own UI works in
//! full. One at a time: a second `Manage` loads its url in the open window and brings it to the front.
//!
//! Its state is the host's `manage` field; every CEF call here is made after the host has let go of it (host.rs's
//! re-entrancy rule).
use blaze_text::{Put, Show, Writes};
use cef::*;

use crate::{handlers, host};

/// Where the window opens when the request names no url.
pub const DEFAULT_URL: &str = "chrome://extensions";

/// The open window and its one browser view (CEF references).
pub struct Open {
    window: Window,
    view: BrowserView,
}

/// What CEF refused, naming the url.
pub enum ManageError<'u> {
    NoPage { url: &'u str },
    ViewRefused { url: &'u str },
    WindowRefused { url: &'u str },
    NotRunning,
}

impl Show for ManageError<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::NoPage { url } => out.str("the manage window has no page to load ").str(url).str(" in"),
            Self::ViewRefused { url } => out.str("CEF refused the manage window's browser view at ").str(url),
            Self::WindowRefused { url } => out.str("CEF refused the manage window at ").str(url),
            Self::NotRunning => out.str("the manage window: the host is not running"),
        };
    }
}

/// The open window's references, taken out of the host (CEF `clone` takes a reference).
fn current() -> Option<(Window, BrowserView)> {
    host::with("looking up the manage window", |h| h.manage.as_ref().map(|o| (o.window.clone(), o.view.clone()))).flatten()
}

/// Open the manage window at `url` (`chrome://extensions` when None), or load `url` in the one already open.
///
/// # Errors
/// CEF refused the browser view or the window, naming the url.
pub fn open(url: Option<&str>) -> Result<(), ManageError<'_>> {
    let url = url.unwrap_or(DEFAULT_URL);
    if let Some((window, view)) = current() {
        let frame = view.browser().and_then(|b| b.main_frame()).ok_or(ManageError::NoPage { url })?;
        frame.load_url(Some(&CefString::from(url)));
        window.activate();
        window.bring_to_top();
        return Ok(());
    }
    let mut client = handlers::plain_client();
    let mut delegate = handlers::manage_view_delegate();
    let settings = BrowserSettings::default();
    let view = browser_view_create(Some(&mut client), Some(&CefString::from(url)), Some(&settings), None, None, Some(&mut delegate))
        .ok_or(ManageError::ViewRefused { url })?;
    let mut wd = handlers::manage_window(view.clone());
    let window = window_create_top_level(Some(&mut wd)).ok_or(ManageError::WindowRefused { url })?;
    host::with("keeping the manage window", |h| h.manage = Some(Open { window, view })).ok_or(ManageError::NotRunning)
}

/// The window was destroyed (its delegate).
pub fn destroyed() {
    let gone = host::with("forgetting the manage window", |h| h.manage.take()).flatten();
    // The window and view references are released here, outside the borrow.
    drop(gone);
}

/// Close it, if open (the host is quitting).
pub fn close() {
    if let Some((window, _)) = current() {
        window.close();
    }
}
