//! harness-video: a video from a flecs scene (README.md). The scene is the native stack's UI (ui.* prims, layout, motion,
//! draw) with a root that carries [`Video`] and a timeline of `Cue`s as data; this drives it on a fixed frame clock
//! (frame `i` is at `i / fps` seconds, never the wall clock), draws each frame with the app's Metal renderer offscreen,
//! converts it to HDR10 on the GPU straight into the encoder's pixel buffer (`hdr.rs`), and encodes it with VideoToolbox on
//! the media engine into an mp4 by AVAssetWriter (`encode.rs`). No ffmpeg.
//!
//!     harness-video SCENE.flecs OUT.mp4            the whole video (H.265 Main 10 on VideoToolbox, HDR10: PQ, BT.2020, 4:2:0 10-bit)
//!     harness-video SCENE.flecs OUT.png AT         one frame, at AT seconds
//!     harness-video SCENE.flecs DIR/ EVERY         a frame every EVERY seconds, DIR/<ms>.png (to look the video over)
//!     harness-video SCENE.flecs OUT.wav            the soundtrack alone
//!
//! The soundtrack is synthesised offline (harness-native-blaze's `sound`), deterministic, placed binaurally, and written
//! lossless (ALAC) by AVAssetWriter: the `BlazeMark`'s score from the mark's own timeline, plus every `Sound` the scene
//! declares under its frame as data. A scene with neither is silent.
//!
//! The scene is loaded into the app's own world (`harness_native::scene::world`: the app's tokens, the `ui.*` prims with
//! the `cue.*` moves and `voice.*` voices, and the `hn.*` widgets), so a video names the same tokens and is made of the
//! same parts as the app, and declares only what is its own. Its directory holds the media its `Picture`s name.
//!
//! A driver over Metal, VideoToolbox and AVFoundation, entered through bstd (`run_with_heap`: its arguments, its standard
//! error and the process heap are grants `main` hands down; every collection here is in that heap). PNGs are bstd's
//! (`bstd::image::encode`). The wav, pngs and publication of the completed mp4 go through `main`'s `Fs` grant
//! ([`place`]: an absolute path's directory as a second tree, `Fs::home`; a relative one beneath where the command
//! started), and the encoder's waits through its `Clock` grant. Left on std: the scene's directory, a `std::path` the
//! painter takes (`Painter::media`, harness-native-render's), and the mp4's path, which AVAssetWriter takes as a URL.
//!
//! macOS only (Metal, VideoToolbox): every item is gated on it, and off macOS the binary is the stub `main` below, so
//! blaze's workspace check and tests on Linux pass over it.
#[cfg(target_os = "macos")]
mod encode;
#[cfg(target_os = "macos")]
mod hdr;
#[cfg(target_os = "macos")]
mod scene;

#[cfg(target_os = "macos")]
use std::path::Path;

#[cfg(target_os = "macos")]
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap, replace_linear};
#[cfg(target_os = "macos")]
use blaze_text::{Put, PutDisplay, Show, Shown, Writes, show_with};
#[cfg(target_os = "macos")]
use bstd::clock::Clock as HostClock;
#[cfg(target_os = "macos")]
use bstd::entry::{Exit, Os, Status};
#[cfg(target_os = "macos")]
use bstd::fs::{Content, Dir, Fs, FsError, HomeError, ReadWrite, RemoveAllOpts, TempDirError, Unsynced, WalkError, WalkLimits};
#[cfg(target_os = "macos")]
use bstd::path::PathError;
#[cfg(target_os = "macos")]
use bstd::image::{Color, Depth, Image, ImageError};
#[cfg(target_os = "macos")]
use bstd::io::Missing;
#[cfg(target_os = "macos")]
use bstd::mem::Heap;
#[cfg(target_os = "macos")]
use bstd::out::{Out, OutError};
#[cfg(target_os = "macos")]
use bstd::{Cx, Io};
#[cfg(target_os = "macos")]
use harness_native_api::Clock;
#[cfg(target_os = "macos")]
use harness_native_flecs::prelude::*;
#[cfg(target_os = "macos")]
use harness_native_render::draw::Draw;
#[cfg(target_os = "macos")]
use harness_native_render::gpu::{Dest, MAX_FRAME_PIXELS, Renderer, RendererError};
#[cfg(target_os = "macos")]
use harness_native_render::pack::Frame;
#[cfg(target_os = "macos")]
use harness_native_render::paint::{Painter, PainterOpts, Upload};
#[cfg(target_os = "macos")]
use harness_native_render::text::TypeLook;
#[cfg(target_os = "macos")]
use harness_native_ui_draw_api::Paint;
#[cfg(target_os = "macos")]
use harness_native_ui_layout_api::Viewport;
#[cfg(target_os = "macos")]
use harness_native_ui_node_api::Laid;
#[cfg(target_os = "macos")]
use harness_native_ui_timeline::CueErrors;
#[cfg(target_os = "macos")]
use objc2_metal::MTLTexture;

#[cfg(not(target_os = "macos"))]
fn main() {
    eprintln!("harness-video: videos are rendered with Metal and VideoToolbox, on macOS only (README.md)");
    std::process::exit(1)
}

/// A scene's video: the root node it is on is the frame, `width` by `height` points drawn at `scale` device pixels a
/// point, `fps` frames a second for `seconds`.
#[cfg(target_os = "macos")]
#[derive(Component, Clone, Copy, Default, PartialEq)]
pub struct Video {
    pub width: f32,
    pub height: f32,
    pub fps: f32,
    pub seconds: f32,
    pub scale: f32,
}

/// The heap's text, for the paths an error names.
#[cfg(target_os = "macos")]
struct Text {
    value: cap::String,
    heap: Alloc<'static>,
}

#[cfg(target_os = "macos")]
fn diagnostic(
    heap: Alloc<'static>,
    write: impl for<'o, 's, 'a> FnOnce(&'o mut blaze_text::put::TextSink<'s, 'a>) -> &'o mut blaze_text::put::TextSink<'s, 'a>,
) -> Text {
    let value = with alloc = heap { blaze_text::frame_text_in(write) };
    Text { value, heap }
}

#[cfg(target_os = "macos")]
impl Drop for Text {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.value, cap::String::new()).drop_with(self.heap);
    }
}

#[cfg(target_os = "macos")]
impl Show for Text {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(self.value.as_str());
    }
}

/// A scene query or diagnostic can outlive the scope that collected it on an error.
/// Keep its heap grant for teardown on both success and early return.
#[cfg(target_os = "macos")]
struct Scratch<T> {
    values: cap::Vec<T>,
    alloc: Alloc<'static>,
}

#[cfg(target_os = "macos")]
impl<T> Scratch<T> {
    fn new(alloc: Alloc<'static>) -> Self {
        Self { values: cap::Vec::new(), alloc }
    }

    fn push(&mut self, value: T) {
        with alloc = self.alloc { self.values.push(value) }
    }
}

#[cfg(target_os = "macos")]
impl<T> Drop for Scratch<T> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.values, cap::Vec::new()).drop_with(self.alloc);
    }
}

/// What the command could not do. `'a` is the command line's: an argument an error names is borrowed from it.
#[cfg(target_os = "macos")]
enum VideoError<'a> {
    /// The arguments are none of the four forms.
    Usage,
    BadTime { arg: &'a str },
    /// The app's scene world, a scene or the painter refused; harness-native and harness-native-render say why in
    /// text today (their errors become this variant's type when those crates type them).
    App { why: std::string::String },
    NoVideo { scene: &'a str },
    ManyVideos { scene: &'a str, paths: Scratch<Text> },
    /// A side, the rate, the length or the scale is not above 0.
    BadVideo { scene: &'a str, video: Video },
    /// 4:2:0 needs whole, even sides in pixels.
    OddPixels { scene: &'a str, video: Video, pw: f32, ph: f32 },
    PixelRange { scene: &'a str, side: f32, why: core::num::TryFromIntError },
    /// A `Sound` under the frame with a value out of its range.
    BadSound { path: Text, at: f32, dur: f32, freq: f32, amp: f32, pos: f32, sweep: f32 },
    BadMark { path: Text, start: f32, exit: f32, limit: f32 },
    FireTooLong { path: Text, dur: f32, limit: f32 },
    MixTooLong { seconds: f32, rate: u32 },
    ManyMarks { paths: Scratch<Text> },
    /// The timeline's cues at a frame.
    Cues(CueErrors<'static>),
    /// The painter could not draw nodes of a frame.
    Painted { frame: u32, time: f32, why: Scratch<std::string::String> },
    /// The glyph atlas overflowed: the frame would miss glyphs.
    AtlasOverflow { frame: u32, time: f32 },
    NoSoundtrack { scene: &'a str },
    /// A file could not be written at `path`.
    Write { path: Text, why: WriteWhy },
    Cleanup { out: &'a str, failed: Option<Text>, why: WalkError<core::convert::Infallible> },
    Pixels { path: Text, why: AllocFailure },
    PaintedNodes(AllocFailure),
    Wav(AllocFailure),
    Png { path: Text, why: ImageError },
    NoMetal,
    /// The renderer could not be made on the device: a shader, a brand mark or a Metal object.
    Renderer(RendererError),
    NoFrames,
    MissingEncoder { out: &'a str },
    /// The mp4's encoder, at `out`.
    Encode { out: &'a str, error: encode::EncodeError },
    Hdr(hdr::HdrError),
    /// Standard error refused a line.
    Said(OutError),
}

#[cfg(target_os = "macos")]
const USAGE: &str = "usage: harness-video SCENE OUT.mp4 | OUT.png AT | DIR/ EVERY | OUT.wav";

// Each stereo f32 track can occupy 128 MiB. The mixer keeps multiple tracks live.
// This also keeps the WAV size (36 + 4 * frames) within the RIFF u32 field.
#[cfg(target_os = "macos")]
const MAX_MIX_FRAMES: u32 = 1 << 24;

/// Round a nonnegative frame count or timestamp, saturating oversized requests.
/// The binary64 significand has 52 stored bits plus the implicit leading one.
#[cfg(target_os = "macos")]
fn rounded_count(value: f64) -> u64 {
    let rounded = value.round();
    if rounded.is_nan() || rounded < 1.0 {
        return 0;
    }
    if !rounded.is_finite() {
        return u64::MAX;
    }
    let bits = rounded.to_bits();
    let exponent = (bits >> 52) - 1023;
    if exponent >= 64 {
        return u64::MAX;
    }
    let mantissa = (bits & ((1 << 52) - 1)) | (1 << 52);
    if exponent <= 52 { mantissa >> (52 - exponent) } else { mantissa << (exponent - 52) }
}

#[cfg(target_os = "macos")]
fn frame_index(seconds: f32, fps: f32) -> u32 {
    if !(seconds > 0.0 && fps > 0.0) {
        return 0;
    }
    u32::try_from(rounded_count(f64::from(seconds) * f64::from(fps))).unwrap_or(u32::MAX)
}

/// Whether `(seconds, sr)` produces a valid, non-empty soundtrack within `MAX_MIX_FRAMES`.
/// Matches `soundtrack`'s exact `f32` frame count (`to_usize(seconds * to_f32(sr))`) so
/// validation and synthesis agree on zero-frame and `MAX_MIX_FRAMES` boundaries.
#[cfg(target_os = "macos")]
fn valid_mix_frames(seconds: f32, sr: u32) -> bool {
    if !(1..=384_000).contains(&sr) || !seconds.is_finite() || seconds <= 0.0 {
        return false;
    }
    let mix_frames = harness_native_blaze::numeric::to_usize(
        seconds * harness_native_blaze::numeric::to_f32(sr),
    );
    let max_mix = usize::try_from(MAX_MIX_FRAMES).unwrap_or(usize::MAX);
    mix_frames > 0 && mix_frames <= max_mix
}

/// Round only once at the timeline's f32 precision.
#[cfg(target_os = "macos")]
fn timeline_number(value: u32) -> f32 {
    let [a, b, c, d] = value.to_le_bytes();
    f32::from(u16::from_le_bytes([c, d])) * 65_536.0 + f32::from(u16::from_le_bytes([a, b]))
}

#[cfg(target_os = "macos")]
impl Show for VideoError<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            VideoError::Usage => _ = out.str(USAGE),
            VideoError::BadTime { arg } => _ = out.debug(*arg).str(": expected finite seconds, AT >= 0 or EVERY > 0"),
            VideoError::App { why } => _ = out.str(why),
            VideoError::PaintedNodes(why) => _ = out.str("collecting painted nodes: ").put_display(why),
            VideoError::Wav(why) => _ = out.str("encoding WAV audio: ").put_display(why),
            VideoError::NoVideo { scene } => {
                out.str(scene).str(": no entity has a Video (the root node of the frame carries one)");
            }
            VideoError::ManyVideos { scene, paths } => {
                let paths = paths.values.as_slice();
                out.str(scene).str(": ").int(paths.len()).str(" entities have a Video (").join(paths.iter(), ", ");
                out.str("); a scene is one video");
            }
            VideoError::BadVideo { scene, video } => {
                out.str(scene).str(": Video ").debug(video).str(": expected finite positive values and a representable frame clock");
            }
            VideoError::OddPixels { scene, video, pw, ph } => {
                out.str(scene).str(": Video ").debug(video).str(" is ").float(*pw).byte(b'x').float(*ph);
                out.str(" pixels; expected even sides between 2 and 16384 and at most ").int(MAX_FRAME_PIXELS).str(" pixels");
            }
            VideoError::PixelRange { scene, side, why } => {
                out.str(scene).str(": pixel side ").float(*side).str(" does not fit u16: ").put_display(why);
            }
            VideoError::BadSound { path, at, dur, freq, amp, pos, sweep } => {
                out.show(path).str(": sound at ").float(*at).str(" for ").float(*dur).str(" s, ").float(*freq);
                out.str(" Hz, gain ").float(*amp).str(", pan ").float(*pos).str(", sweep ").float(*sweep);
                out.str(": expected finite values, nonnegative onset, duration, pitch and gain, pan within -1 to 1");
            }
            VideoError::BadMark { path, start, exit, limit } => {
                out.show(path).str(": BlazeMark start ").float(*start).str(", exit ").float(*exit);
                out.str(": expected finite times and fire duration within ").float(*limit).str(" s");
            }
            VideoError::FireTooLong { path, dur, limit } => {
                out.show(path).str(": fire duration ").float(*dur).str(" s exceeds ").float(*limit).str(" s");
            }
            VideoError::MixTooLong { seconds, rate } => {
                out.float(*seconds).str(" s at ").int(*rate).str(" Hz exceeds the mix limit of ").int(MAX_MIX_FRAMES).str(" frames");
            }
            VideoError::ManyMarks { paths } => {
                let paths = paths.values.as_slice();
                out.int(paths.len()).str(" BlazeMarks (").join(paths.iter(), ", ").str("): the soundtrack follows one");
            }
            VideoError::Cues(cues) => _ = out.show(cues),
            VideoError::Painted { frame, time, why } => {
                out.str("frame ").int(*frame).str(" (").float_fixed(*time, 3).str(" s):\n");
                out.join(why.values.as_slice().iter().map(std::string::String::as_str), "\n");
            }
            VideoError::AtlasOverflow { frame, time } => {
                out.str("frame ").int(*frame).str(" (").float_fixed(*time, 3);
                out.str(" s): the glyph atlas overflowed; the frame would miss glyphs");
            }
            VideoError::NoSoundtrack { scene } => _ = out.str(scene).str(": no BlazeMark and no Sound, so no soundtrack"),
            VideoError::Write { path, why } => _ = out.show(path).str(": ").show(why),
            VideoError::Cleanup { out: path, failed, why } => {
                match failed {
                    Some(error) => _ = out.show(error),
                    None => _ = out.str(path).str(" was published"),
                }
                out.str(", but removing the staging directory failed: ").put_display(why);
            }
            VideoError::Pixels { path, why } => _ = out.show(path).str(": allocating PNG pixels: ").put_display(why),
            VideoError::Png { path, why } => _ = out.show(path).str(": ").put_display(why),
            VideoError::NoMetal => _ = out.str("no Metal device"),
            VideoError::Renderer(e) => _ = out.show(e),
            VideoError::NoFrames => _ = out.str("no frames to draw"),
            VideoError::MissingEncoder { out: path } => _ = out.str(path).str(": missing movie encoder"),
            VideoError::Encode { out: path, error } => _ = out.str(path).str(": ").show(error),
            VideoError::Hdr(e) => _ = out.show(e),
            VideoError::Said(e) => _ = out.str("standard error: ").put_display(e),
        }
    }
}

/// The world with the scene loaded, its painter, and the Video it found.
#[cfg(target_os = "macos")]
struct Stage {
    world: World,
    painter: Painter,
    video: Video,
    pixels: (u16, u16),
    /// The entity that carries the Video: the frame, and what the soundtrack's sounds are under.
    root: u64,
    /// The heap `main` was granted: the stage's lists and its errors' text.
    alloc: Alloc<'static>,
}

#[cfg(target_os = "macos")]
impl Stage {
    fn load(scene: &str, alloc: Alloc<'static>) -> Result<Self, VideoError<'_>> {
        Self::load_with(scene, alloc, |world| scene::build(world, scene))
    }

    fn load_with<'a>(
        scene: &'a str,
        alloc: Alloc<'static>,
        build_scene: impl FnOnce(&World) -> Result<(), std::string::String>,
    ) -> Result<Self, VideoError<'a>> {
        let app = |why| VideoError::App { why };
        // The app's own world (its tokens, the prims and the `hn.*` widgets), so a video is made of what the app is.
        let world = harness_native::scene::world().map_err(app)?;
        world.component::<Video>().writable();
        let dir = Path::new(scene).parent().unwrap_or_else(|| Path::new("."));
        build_scene(&world).map_err(app)?;
        let w = world.world_ref();
        harness_native_ui_layout::install(w);
        harness_native_ui_input::install(w);
        harness_native_ui_motion::install(w);
        harness_native_ui_draw::install(w);
        let mut paths = Scratch::new(alloc);
        let mut found = None;
        world.new_query::<&Video>().each_entity(|e, v| {
            paths.push(diagnostic(alloc, |o| o.show(&e.path())));
            found = Some((e.id().0, *v));
        });
        if paths.values.len() > 1 {
            return Err(VideoError::ManyVideos { scene, paths });
        }
        let (root, video) = found.ok_or(VideoError::NoVideo { scene })?;
        let values = [video.width, video.height, video.fps, video.seconds, video.scale];
        let timescale = (f64::from(video.fps) * 1000.0).round();
        if values.iter().any(|&x| !x.is_finite() || x <= 0.0)
            || !(1.0..=f64::from(i32::MAX)).contains(&timescale)
            || frame_index(video.seconds, video.fps) == u32::MAX
        {
            return Err(VideoError::BadVideo { scene, video });
        }
        let (pw, ph) = (video.width * video.scale, video.height * video.scale);
        // Match harness-native-render's crate-private gpu::TEXTURE_EDGE before allocating audio.
        let invalid = || VideoError::OddPixels { scene, video, pw, ph };
        let side = |x: f32| {
            if !(2.0..=16_384.0).contains(&x) || x % 2.0 != 0.0 {
                return Err(invalid());
            }
            u16::try_from(rounded_count(f64::from(x))).map_err(|why| VideoError::PixelRange { scene, side: x, why })
        };
        let pixels = (side(pw)?, side(ph)?);
        if usize::from(pixels.0) * usize::from(pixels.1) > MAX_FRAME_PIXELS {
            return Err(invalid());
        }
        let mut painter = Painter::new(PainterOpts {
            look: TypeLook { code_scale: 1.0, plain: true, ..TypeLook::default() },
            forms: harness_native_render::inline::forms(world.world_ref()),
            alloc,
        });
        painter.media = Some(dir.to_path_buf());
        Ok(Self { world, painter, video, pixels, root, alloc })
    }

    /// The soundtrack at `sr` Hz: the one `BlazeMark`'s score (if any) and every `Sound` the scene declares, or None for
    /// a scene with neither.
    fn sound(&self, sr: u32) -> Result<Option<Vec<[f32; 2]>>, VideoError<'static>> {
        use harness_native_blaze::sound::{Note, Voice as V};
        use harness_native_ui_text_api::{BlazeMark, Text};
        use harness_native_ui_timeline_api::{Gain, GlyphsIn, Lasts, Onset, Pan, Pitch, Sound, Voice};
        let alloc = self.alloc;
        // Fire renders its full duration before mixing. Allow the score's 6.2 s
        // burn-out tail beyond the clip, including on clips shorter than a note.
        let fire_limit = self.video.seconds + 6.2;
        let mut paths = Scratch::new(alloc);
        let mut found = None;
        self.world.new_query::<&BlazeMark>().each_entity(|e, m| {
            paths.push(diagnostic(alloc, |o| o.show(&e.path())));
            found = Some(*m);
        });
        // Each glyph that arrives (a `GlyphsIn`) rings as it does, in time order.
        let mut glints = Scratch::new(alloc);
        self.world.new_query::<(&GlyphsIn, &Text)>().each(|(g, t)| {
            if !g.at.is_finite() || !g.per.is_finite() {
                return;
            }
            let n = t.s.as_str().chars().filter(|c| !c.is_whitespace()).count();
            for i in 0..n {
                let at = g.at + g.per * timeline_number(u32::try_from(i).unwrap_or(u32::MAX));
                if at.is_finite() && at >= 0.0 {
                    glints.push(at);
                }
            }
        });
        // Equal times are the same number, so an unstable sort gives the same order every run.
        glints.values.as_mut_slice().sort_unstable_by(f32::total_cmp);
        // The scene's own sounds (a `Sound` and its `Onset` under the frame; the rest default as the voice's prefab would leave them),
        // sorted by time then path so the mix is the same every run.
        let mut notes = Scratch::new(alloc);
        let mut bad = None;
        self.world.new_query::<(&Sound, &Onset)>().each_entity(|e, (s, o)| {
            // Only the video's own: the app's scene has sounds too (its cues, `hn.sound`).
            if !core::iter::successors(e.parent(), |p| p.parent()).any(|p| p.id().0 == self.root) {
                return;
            }
            let dur = e.try_get::<&Lasts>(|l| l.dur).unwrap_or(0.0);
            let freq = e.try_get::<&Pitch>(|p| p.hz).unwrap_or(0.0);
            let amp = e.try_get::<&Gain>(|g| g.amp).unwrap_or(0.0);
            let Pan { pos, sweep } = e.try_get::<&Pan>(|p| *p).unwrap_or_default();
            if bad.is_some() {
                return;
            }
            if [o.at, dur, amp, freq].iter().any(|v| !v.is_finite() || *v < 0.0)
                || !(-1.0..=1.0).contains(&pos) || !sweep.is_finite() {
                bad = Some(VideoError::BadSound { path: diagnostic(alloc, |o| o.show(&e.path())), at: o.at, dur, freq, amp, pos, sweep });
                return;
            }
            if s.voice == Voice::Fire && (!fire_limit.is_finite() || dur > fire_limit) {
                bad = Some(VideoError::FireTooLong { path: diagnostic(alloc, |o| o.show(&e.path())), dur, limit: fire_limit });
                return;
            }
            let voice = match s.voice {
                Voice::Bell => V::Bell,
                Voice::Mallet => V::Mallet,
                Voice::Bass => V::Bass,
                Voice::Click => V::Click,
                Voice::Thud => V::Thud,
                Voice::Whoosh => V::Whoosh,
                Voice::Fire => V::Fire,
            };
            notes.push((diagnostic(alloc, |o| o.show(&e.path())), Note { voice, at: o.at, dur, freq, amp, pan: pos, sweep }));
        });
        if let Some(err) = bad {
            return Err(err);
        }
        // Paths are unique, so (time, path) is a total order and an unstable sort gives the same mix every run.
        notes.values.as_mut_slice().sort_unstable_by(|a, b| a.1.at.total_cmp(&b.1.at).then_with(|| a.0.value.as_str().cmp(b.0.value.as_str())));
        let mut played = Scratch {
            values: with alloc = alloc { cap::Vec::with_capacity(notes.values.len().min(4096)) },
            alloc,
        };
        for (_, n) in notes.values.as_slice() {
            played.push(*n);
        }
        drop(notes);
        if paths.values.len() > 1 {
            return Err(VideoError::ManyMarks { paths });
        }
        let mark = match found.zip(paths.values.pop()) {
            None => None,
            Some((m, path)) => {
                let exit = (m.exit > m.start).then_some(m.exit);
                // Match sound::score, including the extra fade after an explicit exit.
                let lit = m.start + harness_native_blaze::mark::IGNITE_AT;
                let burns = exit.map_or(self.video.seconds, |t| t + 0.6) - lit;
                if !fire_limit.is_finite() || !burns.is_finite() || !m.start.is_finite() || !m.exit.is_finite()
                    || m.start.abs() > fire_limit || m.exit.abs() > fire_limit || burns > fire_limit
                {
                    return Err(VideoError::BadMark { path, start: m.start, exit: m.exit, limit: fire_limit });
                }
                Some((m.start, exit))
            }
        };
        if mark.is_none() && played.values.is_empty() {
            return Ok(None);
        }
        if !valid_mix_frames(self.video.seconds, sr) {
            return Err(VideoError::MixTooLong { seconds: self.video.seconds, rate: sr });
        }
        let glints = if mark.is_some() { glints.values.as_slice() } else { &[] };
        Ok(Some(harness_native_blaze::sound::soundtrack(sr, self.video.seconds, mark, glints, played.values.as_slice(), 7)))
    }

    /// Step the world to frame `i` (`dt` since the last step) and flatten it into a Draw.
    fn frame(&mut self, i: u32, dt: f32, upload: &mut Upload<'_>) -> Result<Draw, VideoError<'static>> {
        let v = self.video;
        let time = timeline_number(i) / v.fps;
        let w = self.world.world_ref();
        self.world.set(Viewport { w: v.width, h: v.height });
        let next = w.try_get::<&Paint>(|p| p.frame).unwrap_or(0).wrapping_add(1);
        self.world.set(Paint { frame: next });
        self.world.set(Clock { time, moving: false });
        harness_native_ui_timeline::apply(w, time, self.alloc).map_err(VideoError::Cues)?;
        self.painter.typeset(w);
        self.world.progress_time(dt);
        // Words whose size changed lay out again in this frame (bounded, as the app's frame is).
        for _ in 0..3 {
            if self.painter.typeset(w) == 0 {
                break;
            }
            self.world.progress_time(0.0);
        }
        harness_native_ui_input::end_frame_in(w, self.alloc);
        let sc = v.scale;
        let mut d = Draw {
            frame: Frame {
                view: [v.width, v.height],
                scale: sc,
                time,
                dark: 1.0,
                live: sc,
                textfx: [hdr::HEADROOM, 0.0],
                tune: [0.82, 1.12, 1.0, 0.0],
                slug: [0.0, 1.0, 1.0, 0.0],
                place: [0.0; 4],
            },
            clear: [0.0, 0.0, 0.0, 1.0],
            ..Draw::default()
        };
        let mut errors = Scratch::new(self.alloc);
        let heap = self.alloc;
        let painted = with alloc = heap { harness_native_ui_draw::painted_in(w) };
        let painted = LinearGuard::new(painted.map_err(VideoError::PaintedNodes)?, |v| v.drop_with(heap));
        for &(id, p) in painted.iter() {
            let e = w.entity_from_id(id);
            let Some(laid) = e.try_cloned::<&Laid>() else { continue };
            let laid = if p.w > 0.0 || p.h > 0.0 { Laid { x: p.x, y: p.y, w: p.w, h: p.h } } else { laid };
            if p.alpha <= 0.002 || (p.clipped && (p.clip_w <= 0.0 || p.clip_h <= 0.0)) {
                continue;
            }
            if let Err(err) = self.painter.node(&mut d, e, &p, laid, p.dark(true), false, sc, upload) {
                errors.push(err);
            }
        }
        if !errors.values.is_empty() {
            return Err(VideoError::Painted { frame: i, time, why: errors });
        }
        if self.painter.end_frame() {
            return Err(VideoError::AtlasOverflow { frame: i, time });
        }
        Ok(d)
    }
}

/// What the command line asked for.
#[cfg(target_os = "macos")]
#[derive(Clone, Copy)]
enum Want<'a> {
    Audio(&'a str),
    Frames(Frames<'a>),
}

#[cfg(target_os = "macos")]
#[derive(Clone, Copy)]
enum Frames<'a> {
    Video(&'a str),
    Still(&'a str, f32),
    Sheet(&'a str, f32),
}

#[cfg(target_os = "macos")]
fn parse<'a>(args: &[&'a str]) -> Result<(&'a str, Want<'a>), VideoError<'a>> {
    let seconds = |arg: &'a str, zero_allowed: bool| match arg.parse::<f32>() {
        Ok(t) if t.is_finite() && (t > 0.0 || (zero_allowed && t == 0.0)) => Ok(t),
        Ok(_) | Err(_) => Err(VideoError::BadTime { arg }),
    };
    match *args {
        [scene, out] if out.ends_with(".mp4") => Ok((scene, Want::Frames(Frames::Video(out)))),
        [scene, out] if out.ends_with(".wav") => Ok((scene, Want::Audio(out))),
        [scene, out, at] if out.ends_with(".png") => Ok((scene, Want::Frames(Frames::Still(out, seconds(at, true)?)))),
        [scene, out, every] if out.ends_with('/') => Ok((scene, Want::Frames(Frames::Sheet(out, seconds(every, false)?)))),
        _ => Err(VideoError::Usage),
    }
}

/// RGBA8 as read back, over black (the video has no alpha).
#[cfg(target_os = "macos")]
fn opaque(px: &mut [u8]) {
    for alpha in px.iter_mut().skip(3).step_by(4) {
        *alpha = 255;
    }
}

/// Why a file named on the command line could not be written ([`place`], then the write).
#[cfg(target_os = "macos")]
enum WriteWhy {
    /// The path is empty or ends in `/`: it names no file.
    NoName,
    /// A file directly in `/`: bstd's `Fs` opens no second tree at the root itself.
    AtRoot,
    /// A part of the path bstd's `Path` refuses (`.`, `..`, an empty part).
    Path(PathError),
    /// The absolute directory could not be opened as a second tree.
    Home(HomeError),
    Stage(TempDirError),
    Fs(FsError),
}

#[cfg(target_os = "macos")]
impl Show for WriteWhy {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            WriteWhy::NoName => _ = out.str("names no file"),
            WriteWhy::AtRoot => _ = out.str("a file directly in / cannot be written (bstd's Fs opens no tree at the root)"),
            WriteWhy::Path(e) => _ = out.put_display(e),
            WriteWhy::Home(e) => _ = out.put_display(e),
            WriteWhy::Stage(e) => _ = out.show(e),
            WriteWhy::Fs(e) => _ = out.put_display(e),
        }
    }
}

/// Where a file named on the command line is: its directory through `main`'s `Fs` grant, and its name in it. An
/// absolute path's directory is a second tree (`Fs::home` over its parent); a relative one is beneath the directory the
/// command started in (`Fs::root`). A directory not there yet is made by the first file written in it.
#[cfg(target_os = "macos")]
struct Place {
    dir: Dir<ReadWrite>,
    leaf: bstd::path::Path,
}

#[cfg(target_os = "macos")]
fn place(cx: &Cx, fs: &Fs, raw: &str) -> Result<Place, WriteWhy> {
    let (folder, name) = raw.rsplit_once('/').unwrap_or(("", raw));
    if name.is_empty() {
        return Err(WriteWhy::NoName);
    }
    let leaf = bstd::path::Path::new(name).map_err(WriteWhy::Path)?;
    let dir = if raw.starts_with('/') {
        // `/a/b/out.png`: the tree over `/a`, folder `b`; `/a/out.png`: the tree over `/`, folder `a`.
        let (parent, base) = folder.rsplit_once('/').ok_or(WriteWhy::AtRoot)?;
        if base.is_empty() {
            return Err(WriteWhy::AtRoot);
        }
        let parent = if parent.is_empty() { "/" } else { parent };
        fs.home(cx, parent, &bstd::path::Path::new(base).map_err(WriteWhy::Path)?).map_err(WriteWhy::Home)?
    } else if folder.is_empty() {
        fs.root()
    } else {
        fs.open_dir(cx, &bstd::path::Path::new(folder).map_err(WriteWhy::Path)?).map_err(WriteWhy::Fs)?
    };
    Ok(Place { dir, leaf })
}

/// `bytes` as the whole file at `raw` (a path from the command line), unsynced, as a derived output: a crash may leave
/// the old file or a prefix, and the command is run again.
#[cfg(target_os = "macos")]
fn write_file(cx: &Cx, fs: &Fs, raw: &str, bytes: &[u8], alloc: Alloc<'static>) -> Result<(), VideoError<'static>> {
    let fail = |why| VideoError::Write { path: diagnostic(alloc, |o| o.str(raw)), why };
    let Place { dir, leaf } = place(cx, fs, raw).map_err(fail)?;
    dir.publish_unsynced(cx, &leaf, Content::bytes(bytes), Unsynced::No).map_err(|e| fail(WriteWhy::Fs(e)))?;
    Ok(())
}

/// AVAssetWriter needs an absent file. Keep its output in a fresh sibling directory until
/// the writer has closed it, then replace the destination in one rename on the same volume.
#[cfg(target_os = "macos")]
fn publish_movie<'a>(
    cx: &Cx,
    fs: &Fs,
    out: &'a str,
    alloc: Alloc<'static>,
    encode: impl FnOnce(&str) -> Result<f32, VideoError<'a>>,
) -> Result<f32, VideoError<'a>> {
    let fail = |why| VideoError::Write { path: diagnostic(alloc, |o| o.str(out)), why };
    let Place { dir, leaf } = place(cx, fs, out).map_err(fail)?;
    let prefix = out.strip_suffix(leaf.as_str()).ok_or_else(|| fail(WriteWhy::NoName))?;
    let temp = dir.temp_dir(cx, "harness-video", Unsynced::No).map_err(|e| fail(WriteWhy::Stage(e)))?;
    let staged = temp.path().join(&leaf);
    // Preserve the same absolute or working-directory-relative prefix that place opened.
    let host = diagnostic(alloc, |o| o.str(prefix).str(staged.as_str()));
    let result = encode(host.value.as_str()).and_then(|peak| {
        dir.rename_replacing_unsynced(cx, &staged, &leaf, Unsynced::No).map_err(|e| fail(WriteWhy::Fs(e)))?;
        Ok(peak)
    });
    let limits = WalkLimits { folders: 1, entries: 2, depth: 1 };
    match temp.finish(cx, RemoveAllOpts { limits, frame: cx.frame() }) {
        Ok(_) => result,
        Err(why) => {
            let failed = result.err().map(|e| diagnostic(alloc, |o| o.show(&e)));
            Err(VideoError::Cleanup { out, failed, why })
        }
    }
}

/// `px` (RGBA8, `w x h`) as a PNG at `path`, encoded by bstd in `alloc`.
#[cfg(target_os = "macos")]
fn write_png(cx: &Cx, fs: &Fs, path: Text, px: &[u8], (w, h): (u32, u32), alloc: Alloc<'static>) -> Result<(), VideoError<'static>> {
    // Image takes ownership of a stored-allocator vector.
    let mut pixels = blaze_own::Vec::new_in(alloc);
    if let Err(why) = pixels.try_extend_from_slice(px) {
        return Err(VideoError::Pixels { path, why });
    }
    let bytes = Image::new(w, h, Color::Rgba, Depth::Eight, pixels)
        .and_then(|image| bstd::image::encode(&image, alloc));
    let bytes = match bytes {
        Ok(bytes) => bytes,
        Err(why) => return Err(VideoError::Png { path, why }),
    };
    write_file(cx, fs, path.value.as_str(), bytes.as_slice(), alloc)
}

/// What stops the command before or after its own work: a capability its entry did not grant, or standard error refusing
/// the line that says why it failed.
#[cfg(target_os = "macos")]
enum Entry {
    Missing(Missing),
    Said(OutError),
}

#[cfg(target_os = "macos")]
impl Show for Entry {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Entry::Missing(m) => _ = out.str("harness-video: ").put_display(m),
            Entry::Said(e) => _ = out.str("harness-video: standard error: ").put_display(e),
        }
    }
}

/// The bridge bstd's entry needs (it writes a failure's `Display`): the text is `Show`'s.
#[cfg(target_os = "macos")]
impl core::fmt::Display for Entry {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

#[cfg(target_os = "macos")]
fn main() -> Exit {
    // Setup, final writer drain and NSError formatting also create autoreleased
    // objects, outside the inner per-frame pools.
    bstd::entry::run_with_heap(Os::process(), |cx, io, heap| objc2::rc::autoreleasepool(|_| run(cx, io, heap)))
}

/// The grants out of `io` (the arguments, standard error, the file tree and the clock) and the heap, then the command;
/// its failure said on standard error, `harness-video: ` first.
#[cfg(target_os = "macos")]
fn run(cx: &Cx, io: Io, heap: Heap) -> Result<Status, Entry> {
    let args = io.need_args().map_err(Entry::Missing)?;
    let err = io.need_err().map_err(Entry::Missing)?;
    let fs = io.need_fs().map_err(Entry::Missing)?;
    let clock = io.need_clock().map_err(Entry::Missing)?;
    // Nothing below holds the whole world.
    drop(io);
    let alloc = heap.alloc();
    let mut words = Scratch::new(alloc);
    for word in args.each().skip(1) {
        words.push(word);
    }
    match video(cx, words.values.as_slice(), Grants { err: &err, fs: &fs, clock }, alloc) {
        Ok(()) => Ok(Status::OK),
        Err(e) => {
            err.line(cx, show_with(|o| _ = o.str("harness-video: ").show(&e))).map_err(Entry::Said)?;
            Ok(Status::FAILED)
        }
    }
}

/// What [`video`] is granted by `main` beside its heap.
#[cfg(target_os = "macos")]
struct Grants<'g> {
    /// Progress and the closing line.
    err: &'g Out,
    /// The files it writes.
    fs: &'g Fs,
    /// The encoder's bounded waits.
    clock: HostClock,
}

/// The command: what `args` asks for, made from the scene; progress and the closing line on `err`.
#[cfg(target_os = "macos")]
fn video<'a>(cx: &Cx, args: &[&'a str], grants: Grants<'_>, alloc: Alloc<'static>) -> Result<(), VideoError<'a>> {
    let Grants { err, fs, clock } = grants;
    let say = |line: &dyn Fn(&mut dyn Put)| err.line(cx, show_with(line)).map_err(VideoError::Said);
    let (scene, want) = parse(args)?;
    let mut stage = Stage::load(scene, alloc)?;
    let v = stage.video;
    const SR: u32 = 48_000;
    let want = match want {
        Want::Frames(frames) => frames,
        Want::Audio(path) => {
            let sound = stage.sound(SR)?.ok_or(VideoError::NoSoundtrack { scene })?;
            let wav = with alloc = alloc { harness_native_blaze::sound::wav_in(SR, &sound) };
            let wav = LinearGuard::new(wav.map_err(VideoError::Wav)?, |v| v.drop_with(alloc));
            write_file(cx, fs, path, wav.as_slice(), alloc)?;
            say(&|o| _ = o.str("harness-video: wrote ").str(path).str(" (").float(v.seconds).str(" s at ").int(SR).str(" Hz)"))?;
            return Ok(());
        }
    };
    let total = frame_index(v.seconds, v.fps);
    let end = total.checked_sub(1).ok_or(VideoError::NoFrames)?;
    let (width, height) = stage.pixels;
    let (pw, ph) = (u32::from(width), u32::from(height));
    let mut renderer = Renderer::compiled(objc2_metal::MTLCreateSystemDefaultDevice().ok_or(VideoError::NoMetal)?, alloc)
        .map_err(VideoError::Renderer)?;
    let tex = renderer.offscreen(usize::from(width), usize::from(height));
    let (tw, th) = (tex.width(), tex.height());
    if (tw, th) != (usize::from(width), usize::from(height)) {
        return Err(VideoError::Hdr(hdr::HdrError::SourceSize {
            actual: (tw, th),
            w: usize::from(width),
            h: usize::from(height),
        }));
    }
    let dt = 1.0 / v.fps;
    // Which frames to write: every one, one, or one every so often. Every frame before the last wanted one is stepped,
    // so springs and transitions are where they would be in the video.
    let (first, step) = match want {
        Frames::Video(_) => (0, 1),
        Frames::Still(_, at) => (frame_index(at, v.fps).min(end), total),
        Frames::Sheet(_, every) => (0, frame_index(every, v.fps).max(1)),
    };
    let count = (end - first) / step + 1;
    let last = first + (count - 1) * step;
    let mut render = |destination: Option<(&'a str, &str, HostClock)>| -> Result<f32, VideoError<'a>> {
        let mut movie = match destination {
            Some((out, staged, clock)) => {
                let sound = stage.sound(SR)?.map(|s| (SR, s));
                let hdr = hdr::P010::new(renderer.device(), pw, ph).map_err(VideoError::Hdr)?;
                let encoder = encode::Encoder::new(renderer.device(), staged, (pw, ph), v.fps, sound, clock)
                    .map_err(|error| VideoError::Encode { out, error })?;
                Some((out, encoder, hdr))
            }
            None => None,
        };
        for i in 0..=last {
            // Drain temporary Metal and Foundation objects before advancing to the next frame.
            objc2::rc::autoreleasepool(|_| -> Result<(), VideoError<'a>> {
                let r = &renderer;
                let draw = stage.frame(i, if i == 0 { 0.0 } else { dt }, &mut |x, y, gw, gh, b| r.upload_atlas(x, y, gw, gh, b))?;
                if i < first || (i - first) % step != 0 {
                    return Ok(());
                }
                renderer.render(&draw, Dest::Texture(tex.clone())).map_err(VideoError::Renderer)?;
                if let Some((out, enc, hdr)) = movie.as_mut() {
                    let out = *out;
                    let encoding = |error| VideoError::Encode { out, error };
                    let target = enc.target().map_err(encoding)?;
                    hdr.convert(&tex, &target.luma, &target.chroma).map_err(VideoError::Hdr)?;
                    enc.encode(cx, target, i).map_err(encoding)?;
                    if i % 60 == 0 {
                        say(&|o| _ = o.str("harness-video: frame ").int(i).byte(b'/').int(total))?;
                    }
                    return Ok(());
                }
                let mut px = renderer.read(&tex);
                opaque(&mut px);
                match want {
                    Frames::Video(out) => return Err(VideoError::MissingEncoder { out }),
                    Frames::Still(path, _) => write_png(cx, fs, diagnostic(alloc, |o| o.str(path)), &px, (pw, ph), alloc)?,
                    Frames::Sheet(dir, _) => {
                        // Keep sub-millisecond samples distinct and avoid saturating long timelines.
                        let ms = f64::from(i) * 1000.0 / f64::from(v.fps);
                        let path = diagnostic(alloc, |o| {
                            o.str(dir);
                            if f64::from(step) * 1000.0 < f64::from(v.fps) {
                                let ns = rounded_count(ms * 1_000_000.0);
                                o.int_zeros(ns / 1_000_000, 5).byte(b'.').int_zeros(ns % 1_000_000, 6);
                            } else {
                                o.int_zeros(rounded_count(ms), 5);
                            }
                            o.str(".png")
                        });
                        write_png(cx, fs, path, &px, (pw, ph), alloc)?;
                    }
                }
                Ok(())
            })?;
        }
        if let Some((out, enc, hdr)) = movie {
            enc.finish(cx).map_err(|error| VideoError::Encode { out, error })?;
            let peak = hdr.peak_nits();
            peak.is_finite().then_some(peak).ok_or(VideoError::Hdr(hdr::HdrError::NoPeakBuffer))
        } else {
            Ok(0.0)
        }
    };
    let peak = match want {
        Frames::Video(out) => publish_movie(cx, fs, out, alloc, |staged| render(Some((out, staged, clock))))?,
        Frames::Still(_, _) | Frames::Sheet(_, _) => render(None)?,
    };
    say(&|o| {
        o.str("harness-video: wrote ");
        match want {
            Frames::Video(p) => {
                o.str(p).str(" (").int(total).str(" frames, ").int(pw).byte(b'x').int(ph).str(" at ").float(v.fps);
                o.str(" fps, HDR10, brightest pixel ").float_fixed(peak, 0).str(" nits)");
            }
            Frames::Still(p, _) => _ = o.str(p).str(" (at ").float(timeline_number(first) / v.fps).str(" s)"),
            Frames::Sheet(d, _) => _ = o.str(d).str(" (").int(count).str(" frames)"),
        }
    })?;
    Ok(())
}

#[cfg(all(test, target_os = "macos"))]
mod tests {
    use super::*;

    #[test]
    fn timeline_rounds_half_up_and_saturates() {
        assert_eq!(rounded_count(f64::NAN), 0);
        assert_eq!(rounded_count(-1.0), 0);
        assert_eq!(rounded_count(0.5), 1);
        assert_eq!(rounded_count(9_007_199_254_740_994.0), (1 << 53) + 2);
        assert_eq!(rounded_count(18_446_744_073_709_551_616.0), u64::MAX);
        assert_eq!(frame_index(f32::MAX, 60.0), u32::MAX);
        assert_eq!(frame_index(0.25, 10.0), 3);
        assert_eq!(timeline_number(65_537), 65_537.0);
        assert_eq!(timeline_number(u32::MAX), 4_294_967_296.0);
    }

    /// The test heap (blaze-own's `testing`), in place of the grant `main` is handed.
    fn heap() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    /// The shipped video loads into the app's scene: a token or prim it names that the app renamed fails here, not at
    /// render. `blaze test packages/harness/harness-video`.
    #[test]
    fn launch_loads() -> Result<(), Shown<VideoError<'static>>> {
        let stage = Stage::load("launch", heap()).map_err(Shown)?;
        assert!(stage.sound(8_000).map_err(Shown)?.is_some(), "the mark has a soundtrack");
        Ok(())
    }

    /// A video is made of what the app is: an app widget (`hn.*`) on the app's tokens, moved by a shared `cue.*`, with a
    /// shared `voice.*` sounding. The soundtrack is the video's own sound alone, none of the app's (`hn.sound`'s cues).
    #[test]
    fn app_parts_in_a_video() -> Result<(), Shown<VideoError<'static>>> {
        use harness_native_ui_look_api::Fill;
        use harness_native_ui_timeline_api::Onset;
        let load = |with_bell: bool| {
            Stage::load_with("parts", heap(), |world| {
                let w = world.world_ref();
                let clip = w
                    .entity_named("clip")
                    .add(flecs::OrderedChildren::ID)
                    .is_a(w.lookup("ui::ZStack"))
                    .set(Video { width: 64.0, height: 36.0, fps: 10.0, seconds: 1.0, scale: 2.0 })
                    .set(w.var::<Fill>("tone_ground"));
                let badge = clip.child("badge").is_a(w.lookup("hn::Badge"));
                harness_native_ui_prims::scene::cue::fade_in(badge, "show", 0.2, 0.5);
                if with_bell {
                    clip.child("ding")
                        .is_a(w.lookup("voice::Bell"))
                        .set(Onset { at: 0.1 });
                }
                Ok(())
            })
        };
        let silent = load(false).map_err(Shown)?;
        assert!(silent.sound(8_000).map_err(Shown)?.is_none(), "the app's own sounds are not the video's");
        let mut rings = load(true).map_err(Shown)?;
        let sound = rings.sound(8_000).map_err(Shown)?.ok_or(Shown(VideoError::NoSoundtrack { scene: "parts" }))?;
        assert!(sound.iter().any(|s| s[0] != 0.0 || s[1] != 0.0), "the bell is silent");
        // The cue moves the app's widget: faded out before it starts, there after it ends.
        let fade = |stage: &mut Stage, i: u32| -> Result<_, Shown<VideoError<'static>>> {
            stage.frame(i, 0.1, &mut |_, _, _, _, _| {}).map_err(Shown)?;
            let badge = stage.world.world_ref().lookup("clip::badge");
            Ok(badge.try_get::<&harness_native_ui_motion_api::Pose>(|p| p.fade))
        };
        assert_eq!(fade(&mut rings, 0)?, Some(1.0), "clip.badge Pose");
        assert_eq!(fade(&mut rings, 9)?, Some(0.0), "clip.badge Pose");
        rings.video.seconds = 3600.0;
        assert!(matches!(rings.sound(48_000), Err(VideoError::MixTooLong { .. })));
        Ok(())
    }

    #[test]
    fn dimension_and_framerate_guards_reject_malformed_inputs() {
        assert!(!hdr::valid_dimensions(0, 1080));
        assert!(!hdr::valid_dimensions(1920, 0));
        assert!(!hdr::valid_dimensions(1921, 1080));
        assert!(!hdr::valid_dimensions(1920, 1081));
        assert!(!hdr::valid_dimensions(16_386, 2));
        assert!(!hdr::valid_dimensions(16_384, 16_384));
        assert!(!hdr::valid_dimensions(usize::MAX, 2));
        assert!(hdr::valid_dimensions(8_192, 4_320));
        assert!(hdr::valid_dimensions(2, 2));

        assert!(!encode::valid_dimensions(0, 2));
        assert!(!encode::valid_dimensions(3, 2));
        assert!(!encode::valid_dimensions(2_000_000_000, 2_000_000_000));
        assert!(encode::valid_dimensions(1920, 1080));

        assert_eq!(encode::frame_timescale(0.0), None);
        assert_eq!(encode::frame_timescale(-60.0), None);
        assert_eq!(encode::frame_timescale(f32::NAN), None);
        assert_eq!(encode::frame_timescale(f32::INFINITY), None);
        assert_eq!(encode::frame_timescale(0.0001), None);
        assert_eq!(encode::frame_timescale(3_000_000.0), None);
        assert_eq!(encode::frame_timescale(60.0), Some(60_000));
        assert_eq!(encode::frame_timescale(29.97), Some(29_970));

        assert_eq!(frame_index(f32::NAN, 60.0), 0);
        assert_eq!(frame_index(-1.0, 60.0), 0);
        assert_eq!(frame_index(-1.0, -60.0), 0);
        assert_eq!(frame_index(1.0, 0.0), 0);
        assert_eq!(frame_index(1_000_000.0, 60.0), 60_000_000);

        assert!(!valid_mix_frames(1e-6, 8_000));
        assert!(!valid_mix_frames(f32::MAX, 48_000));
        assert!(valid_mix_frames(349.52533, 48_000));
        assert!(!valid_mix_frames(349.52536, 48_000));
        assert!(valid_mix_frames(5_592_405.5, 3));
        assert!(!valid_mix_frames(1.0, 0));
        assert!(!valid_mix_frames(1.0, 384_001));

        assert!(matches!(parse(&["launch", "out.png", "NaN"]), Err(VideoError::BadTime { .. })));
        assert!(matches!(parse(&["launch", "out.png", "-0.5"]), Err(VideoError::BadTime { .. })));
        assert!(matches!(parse(&["launch", "dir/", "0"]), Err(VideoError::BadTime { .. })));
        assert!(matches!(parse(&["launch", "dir/", "inf"]), Err(VideoError::BadTime { .. })));
    }

    #[test]
    fn stage_rejects_malformed_video_and_sound_bounds() -> Result<(), Shown<VideoError<'static>>> {
        use harness_native_ui_text_api::BlazeMark;
        let load_video = |v: Video| {
            Stage::load_with("bad", heap(), |world| {
                world.world_ref().entity_named("clip").set(v);
                Ok(())
            })
        };
        for bad in [
            Video { width: 0.0, height: 100.0, fps: 60.0, seconds: 1.0, scale: 2.0 },
            Video { width: 100.0, height: f32::NAN, fps: 60.0, seconds: 1.0, scale: 2.0 },
            Video { width: 100.0, height: 100.0, fps: 0.0, seconds: 1.0, scale: 2.0 },
            Video { width: 100.0, height: 100.0, fps: 60.0, seconds: f32::INFINITY, scale: 2.0 },
            Video { width: 100.0, height: 100.0, fps: 60.0, seconds: 1.0, scale: -1.0 },
        ] {
            assert!(matches!(load_video(bad), Err(VideoError::BadVideo { .. })));
        }
        for odd_or_huge in [
            Video { width: 3.0, height: 4.0, fps: 60.0, seconds: 1.0, scale: 1.0 },
            Video { width: 8_192.0, height: 8_192.0, fps: 60.0, seconds: 1.0, scale: 2.0 },
        ] {
            assert!(matches!(load_video(odd_or_huge), Err(VideoError::OddPixels { .. })));
        }

        let mut stage = Stage::load_with("sound-bounds", heap(), |world| {
            let w = world.world_ref();
            let clip = w
                .entity_named("clip")
                .set(Video { width: 64.0, height: 36.0, fps: 10.0, seconds: 1.0, scale: 2.0 });
            clip.child("mark").set(BlazeMark { start: 0.1, exit: 0.5, glow: 1.0 });
            Ok(())
        })
        .map_err(Shown)?;
        assert!(matches!(stage.sound(0), Err(VideoError::MixTooLong { .. })));
        assert!(matches!(stage.sound(500_000), Err(VideoError::MixTooLong { .. })));
        stage.video.seconds = f32::NAN;
        assert!(matches!(stage.sound(8_000), Err(VideoError::BadMark { .. })));
        stage.video.seconds = -1.0;
        assert!(matches!(stage.sound(8_000), Err(VideoError::MixTooLong { .. })));
        stage.video.seconds = 1e-6;
        assert!(matches!(stage.sound(8_000), Err(VideoError::MixTooLong { .. })));
        stage.video.seconds = f32::INFINITY;
        assert!(matches!(stage.sound(8_000), Err(VideoError::BadMark { .. })));
        Ok(())
    }
}
