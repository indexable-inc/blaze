//! harness-native: the harness as a native macOS app (AppKit, Metal, flecs), on den's native stack. See README.md.
//! A library so that other hosts stand on the same scene: [`scene::world`] is the app's world before anything runs in it
//! (its tokens, the prims and the `hn.*` widgets), which harness-video loads a video's scene into. The binary
//! (src/main.rs) is [`main`].
//!
//! Apple only (AppKit or UIKit, Metal): off Apple targets the crate is empty, and the binary says so.
#![cfg(target_vendor = "apple")]
#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
mod app;
mod audio;
mod main_queue;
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

/// Keep native coordinates and scene numbers within the finite drawing range.
fn narrow(value: f64) -> f32 {
    let limit = f64::from(f32::MAX);
    blaze_ecs::guarded::f64_to_f32_no_cast(value.clamp(-limit, limit)).unwrap_or(0.0)
}

/// Convert counters without decimal formatting in the audio and glyph loops.
/// Two exact 16-bit halves need just one rounding at the final addition.
fn unsigned_f32(n: u64) -> f32 {
    let from_word = |small: u32| {
        let [a, b, c, d] = small.to_le_bytes();
        f32::from(u16::from_le_bytes([c, d])) * 65_536.0 + f32::from(u16::from_le_bytes([a, b]))
    };
    if let Ok(small) = u32::try_from(n) {
        return from_word(small);
    }
    // Keep 24 significant bits and round the discarded suffix to nearest, ties to even.
    let shift = 40 - n.leading_zeros();
    let high = n >> shift;
    let low = n - (high << shift);
    let half = 1_u64 << (shift - 1);
    let rounded = high + u64::from(low > half || (low == half && high & 1 != 0));
    let scale = f32::from_bits((127 + shift) << 23);
    from_word(u32::try_from(rounded).unwrap_or(1 << 24)) * scale
}

fn signed_f32(n: i64) -> f32 {
    let magnitude = unsigned_f32(n.unsigned_abs());
    if n < 0 { -magnitude } else { magnitude }
}

/// Truncate a duration, pixel count or sample index, saturating at both ends.
fn whole(value: f64) -> u64 {
    if value.is_nan() || value < 1.0 {
        return 0;
    }
    if value >= 18_446_744_073_709_551_616.0 {
        return u64::MAX;
    }
    // The unbiased binary64 exponent is now 0..=63. Move the implicit one
    // to bit 63, then shift the fractional part out of the word.
    let bits = value.to_bits();
    let exponent = (bits >> 52) - 1023;
    let significand = (1 << 52) | (bits & ((1 << 52) - 1));
    (significand << 11) >> (63 - exponent)
}

fn pixel(value: f64) -> i32 {
    match i32::try_from(whole(value.abs())) {
        Ok(n) if value < 0.0 => -n,
        Ok(n) => n,
        Err(_) if value < 0.0 => i32::MIN,
        Err(_) => i32::MAX,
    }
}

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
