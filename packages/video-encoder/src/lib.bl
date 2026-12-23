//! Video as sans-IO cores (packages/runtime/std.md, "Gpu, video and images"):
//! an [`Encoder`] takes [`Frame`]s and gives [`Packet`]s, and a [`Muxer`] takes packets and
//! gives the bytes of a container. Neither takes a capability or reads a clock: a frame's time
//! is data, in ticks of a timescale the caller picks. Writing the bytes is the caller's: they go
//! to a `File` it holds.
//!
//! **One concrete type, its provider inside.** [`Encoder`] is a struct whose provider is a
//! private field, chosen where it is made:
//!
//! | provider | made by | where |
//! |---|---|---|
//! | VideoToolbox's hardware HEVC encoder | [`Encoder::hardware`] from a [`Gpu`] | macOS |
//!
//! There is no software HEVC encoder yet. Where no provider exists, [`Encoder::hardware`]
//! returns [`VideoError::NoProvider`] naming what is missing; nothing falls back to another
//! encoder. The muxer ([`mp4`]) lives in `blaze_video` and runs everywhere.
//!
//! Frames are bytes in the caller's allocator (two planes, 4:2:0, biplanar); the
//! VideoToolbox provider copies each into a pixel buffer from its own pool. A zero-copy path
//! (the GPU writing straight into the encoder's buffers, as harness-video does) needs `Gpu` to
//! own render targets, which it does not yet.

#![cfg_attr(not(test), no_std)]
#![deny(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(
    allocator_ext,
    atomic_internals,
    auto_traits,
    coerce_unsized,
    const_cmp,
    const_trait_impl,
    contracts,
    core_intrinsics,
    custom_inner_attributes,
    default_field_values,
    fn_static,
    freeze,
    generic_atomic,
    intrinsics,
    macro_attr,
    marker_trait_attr,
    negative_impls,
    portable_simd,
    register_tool,
    rustc_attrs,
    specialization,
    thread_local,
    type_info,
    unsize
)]
#![allow(
    internal_features,
    reason = "`core_intrinsics` for the one reflection intrinsic `own::raw` asks directly \
              (`type_id_vtable`, of an unsized type); `atomic_internals` for the bound of \
              `Atomic<T>` (`AtomicPrimitive`), which `own`'s one `Owns` impl for every atomic \
              has to name; `rustc_attrs` for `#[rustc_comptime]` on `own`'s walk, which calls \
              reflection's compile-time-only functions and so is compile-time-only itself"
)]
#![allow(
    incomplete_features,
    reason = "`contracts`: nightly's `#[core::contracts::ensures]`, the one contract form both \
              builders read"
)]
#![register_tool(blaze)]

#[cfg(target_os = "macos")]
extern crate alloc;

pub use blaze_video::*;

#[cfg(target_os = "macos")]
#[expect(
    unsafe_code,
    reason = "VideoToolbox, CoreVideo and CoreMedia are C APIs: every call, each with its SAFETY"
)]
mod videotoolbox;

use core::alloc::Allocator;

use blaze_runtime::gpu::Gpu;

/// What an [`Encoder`] makes: HEVC (Main for [`PixelFormat::Nv12`], Main 10 for
/// [`PixelFormat::P010`]) of `width` x `height` frames, at constant `quality` (0 to 1), a key
/// frame at least every `keyframe_every` frames, at about `fps` frames a second.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct EncoderConfig {
    pub width: u32,
    pub height: u32,
    pub format: PixelFormat,
    pub timescale: u32,
    pub fps: f64,
    pub quality: f64,
    pub keyframe_every: u32,
    pub colour: Colour,
}

impl EncoderConfig {
    fn check(&self) -> Result<(), VideoError> {
        let refuse = |field, why| Err(VideoError::Config { field, why });
        if self.width < 2 || self.width % 2 != 0 || i32::try_from(self.width).is_err() {
            return refuse("width", "is not even and in 2..=2^31 - 1");
        }
        if self.height < 2 || self.height % 2 != 0 || i32::try_from(self.height).is_err() {
            return refuse("height", "is not even and in 2..=2^31 - 1");
        }
        if self.timescale == 0 || i32::try_from(self.timescale).is_err() {
            return refuse("timescale", "is not in 1..=2^31 - 1");
        }
        if !(self.fps.is_finite() && self.fps > 0.0) {
            return refuse("fps", "is not a positive number");
        }
        if !(0.0..=1.0).contains(&self.quality) {
            return refuse("quality", "is not in 0..=1");
        }
        if self.keyframe_every == 0 || i32::try_from(self.keyframe_every).is_err() {
            return refuse("keyframe_every", "is not in 1..=2^31 - 1");
        }
        Ok(())
    }
}

/// The provider inside an [`Encoder`]: a target with none has no variant, and no `Encoder` can
/// be made there.
enum Provider {
    #[cfg(target_os = "macos")]
    VideoToolbox(videotoolbox::Session),
}

/// Frames in, packets out: one concrete type whatever does the work (module docs).
pub struct Encoder {
    provider: Provider,
}

#[cfg(target_os = "macos")]
fn hardware(gpu: &Gpu, config: &EncoderConfig) -> Result<Provider, VideoError> {
    Ok(Provider::VideoToolbox(videotoolbox::Session::new(gpu, config)?))
}

/// The system this is compiled for, as a refusal names it.
#[cfg(not(target_os = "macos"))]
const TARGET_OS: &str = if cfg!(target_os = "linux") {
    "linux"
} else if cfg!(target_os = "windows") {
    "windows"
} else if cfg!(target_os = "ios") {
    "ios"
} else {
    "this system"
};

#[cfg(not(target_os = "macos"))]
fn hardware(_gpu: &Gpu, _config: &EncoderConfig) -> Result<Provider, VideoError> {
    Err(VideoError::NoProvider { what: "a hardware HEVC encoder", target: TARGET_OS })
}

impl Encoder {
    /// The platform's hardware HEVC encoder on `gpu`'s machine: VideoToolbox on macOS (the media
    /// engine; a software encoder is never taken in its place). Elsewhere
    /// [`VideoError::NoProvider`].
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn hardware(gpu: &Gpu, config: &EncoderConfig) -> Result<Encoder, VideoError> {
        config.check()?;
        Ok(Encoder { provider: hardware(gpu, config)? })
    }

    /// Hand `frame` to the encoder. Frames go in presentation order with rising times, each the
    /// size and format the encoder was made for. At most a bounded number are held inside: past
    /// it, this waits for the encoder to finish the oldest (the provider's own completion, which
    /// reads no clock).
    #[cfg_attr(not(target_os = "macos"), expect(unused_variables, reason = "no provider here: no Encoder exists"))]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn send<A: Allocator>(&mut self, frame: &Frame<A>) -> Result<(), VideoError> {
        match self.provider {
            #[cfg(target_os = "macos")]
            Provider::VideoToolbox(ref mut session) => session.send(frame),
        }
    }

    /// The next packet the encoder has finished, in decode order, made in `alloc`; `None` when
    /// none is ready yet. Never waits.
    #[cfg_attr(not(target_os = "macos"), expect(unused_variables, reason = "no provider here: no Encoder exists"))]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn receive<A: Allocator>(&mut self, alloc: A) -> Result<Option<Packet<A>>, VideoError> {
        match self.provider {
            #[cfg(target_os = "macos")]
            Provider::VideoToolbox(ref mut session) => session.receive(alloc),
        }
    }

    /// Every frame sent is finished: after this, [`Encoder::receive`] gives the rest of the
    /// packets and then `None`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn finish(&mut self) -> Result<(), VideoError> {
        match self.provider {
            #[cfg(target_os = "macos")]
            Provider::VideoToolbox(ref mut session) => session.finish(),
        }
    }

    /// The stream's decoder configuration, an `HEVCDecoderConfigurationRecord` (`hvcC`'s
    /// payload, which a [`Track`] takes): known once the first packet has been received.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn hvcc(&self) -> Option<&[u8]> {
        match self.provider {
            #[cfg(target_os = "macos")]
            Provider::VideoToolbox(ref session) => session.hvcc(),
        }
    }
}
