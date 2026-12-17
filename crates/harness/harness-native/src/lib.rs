//! harness-native: the harness as a native macOS app (AppKit, Metal, flecs), on den's native stack. See README.md.
//! A library so that other hosts stand on the same scene: [`scene::world`] is the app's world before anything runs in it
//! (its tokens, the prims and the `hn.*` widgets), which harness-video loads a video's scene into. The binary
//! (src/main.rs) is [`main`].
//!
//! Apple only (AppKit or UIKit, Metal): off Apple targets the crate is empty, and the binary says so.
#![cfg(target_vendor = "apple")]
mod app;
mod audio;
pub mod config;
mod music;
use harness_native_render::{boxdraw, draw, gpu, pack, text};
mod gallery;
mod haptic;
mod keys;
mod frame_io;
mod link;
mod look;
mod open;
mod pane;
mod prefs;
mod proto;
mod resize;
pub mod scene;
mod shot;
mod single;
mod term;
#[cfg(target_os = "ios")]
mod ios;
#[cfg(target_os = "macos")]
mod window;
mod world_api;

/// What `main` (src/main.rs) was granted and read, handed to the app whole: the heap its long-lived state is made in and
/// every environment variable it reads. The app keeps both ([`app::App::alloc`], `App::config`).
pub struct Grants {
    /// From `main`'s `Heap` grant (`bstd::mem::Heap::alloc`).
    pub alloc: blaze_own::Alloc<'static>,
    /// The same heap as a value that crosses threads (`bstd::mem::Heap::shared`): what a terminal and the Ghostty config's
    /// watch thread are made in.
    pub shared: blaze_own::SharedAlloc<'static>,
    /// Read once from `main`'s `Env` grant ([`config::Config::read`]).
    pub config: config::Config,
}

#[cfg(target_os = "ios")]
pub fn main(grants: Grants) {
    ios::run(grants)
}

/// The app on `grants`: a shot when `HARNESS_NATIVE_SHOT` asks for one, else the window.
#[cfg(target_os = "macos")]
pub fn main(grants: Grants) {
    if let Some(path) = grants.config.get(config::Var::Shot).map(str::to_owned) {
        if let Err(e) = link::ensure_daemon(&grants.config) {
            eprintln!("harness-native: {e}");
        }
        if let Err(e) = objc2::rc::autoreleasepool(|_| shot::run(&path, grants)) {
            eprintln!("harness-native: {e}");
            std::process::exit(1);
        }
        return;
    }
    // One app: a second launch focuses the first (on the session it was asked for) and goes.
    let select = single::select(&grants.config);
    let ask = select.map_or(single::Ask::Focus, single::Ask::Select);
    let listener = match single::claim(grants.config.harness_home(), ask) {
        Ok(Some(l)) => Some(l),
        Ok(None) => return,
        Err(e @ single::SingleError::Relay { .. }) => {
            // A failed handoff does not mean the other instance has exited.
            eprintln!("harness-native: {e}");
            std::process::exit(1);
        }
        Err(e) => {
            eprintln!("harness-native: {e}");
            None
        }
    };
    if let Err(e) = link::ensure_daemon(&grants.config) {
        eprintln!("harness-native: {e}");
    }
    window::run(listener, select, grants);
}
