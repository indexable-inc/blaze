//! Videos: an AVPlayer per element over an AVPlayerItem (an AVURLAsset of a file or an http(s) URL) whose frames an
//! AVPlayerItemVideoOutput hands over as RGBA half-float pixel buffers, mapped into Metal by CoreVideo's texture cache with
//! no copy.
//!
//! Everything is polled from `prepare` (no KVO, no notifications): the item's status, its time and duration, the end (looped
//! by seeking to zero). A frame is pulled only for a player something visible shows; a hidden one keeps its clock (AVPlayer
//! runs on its own) and costs no copies.
//!
//! The frames are RGBA16Float holding the video's own signal, unconverted: an SDR video's Rec. 709 values (its transfer
//! is close to sRGB's, the encoding every other colour the UI draws uses, so it composites like a photo, as before), an
//! HDR video's PQ or HLG code values. AVFoundation's own conversion to linear light clips at 1.0 (measured: a PQ clip's
//! 1000-nit patch came back as 1.0), so it cannot carry HDR; the raw signal can (203 nits reads 0.580, PQ's code for
//! it). Each frame keeps how it is encoded ([`Frame::hdr`], from the pixel buffer's attachments) and the surface pass
//! decodes it (crate::hdr's PQ and HLG, BT.2020 to BT.709) and tone-maps it to the display's headroom.
//!
//! AVPlayer and AVPlayerItem are main-thread-only (objc2 marks them `MainThreadOnly`): players are made only when
//! `prepare` runs on the main thread, and a video asked for elsewhere fails naming why. AVFoundation posts status changes
//! through the main queue, so without a running main run loop (the offscreen shot) the item never becomes ready unless the
//! caller pumps it ([`super::Media::pump`]).
use std::collections::{HashMap, HashSet, VecDeque};
use core::ptr::NonNull;
use std::rc::Rc;
use std::time::Instant;

use objc2::rc::Retained;
use objc2::runtime::{AnyObject, ProtocolObject};
use objc2::{AnyThread, MainThreadMarker};
use objc2_av_foundation::{
    AVPlayer, AVPlayerActionAtItemEnd, AVPlayerItem, AVPlayerItemStatus, AVPlayerItemVideoOutput, AVPlayerStatus,
    AVPlayerTimeControlStatus, AVURLAsset,
};
use objc2_core_foundation::{CFData, CFRetained, CFString};
use objc2_core_media::{CMTime, CMTimeFlags};
use objc2_core_video::{
    CVMetalTexture, CVMetalTextureCache, CVMetalTextureGetTexture, CVPixelBuffer, CVPixelBufferGetHeight, CVPixelBufferGetWidth,
    CVPixelBufferGetBytesPerRow, CVPixelBufferGetDataSize, CVPixelBufferGetPixelFormatType, CVPixelBufferIsPlanar,
    kCVImageBufferColorPrimariesKey, kCVImageBufferColorPrimaries_ITU_R_2020, kCVImageBufferContentLightLevelInfoKey,
    kCVImageBufferMasteringDisplayColorVolumeKey, kCVImageBufferTransferFunctionKey, kCVImageBufferTransferFunction_ITU_R_2100_HLG,
    kCVImageBufferTransferFunction_SMPTE_ST_2084_PQ, kCVPixelBufferMetalCompatibilityKey, kCVPixelBufferPixelFormatTypeKey,
    kCVPixelFormatType_64RGBAHalf, kCVReturnSuccess,
};
use objc2_foundation::{NSDictionary, NSNumber, NSString, NSURL};
use objc2_metal::{MTLCommandBuffer, MTLPixelFormat, MTLTexture};

use super::{FORGET_SECS, VideoSpec, VideoState};
use crate::gpu::{Dev, Tex};
use crate::hdr::{Transfer, WHITE_NITS};
use crate::numeric::{to_f32, to_f64, to_u32};

/// Recent mappings kept by a live player. Window and shader commands independently
/// retain the CoreVideo resources they sample until GPU completion.
pub const KEEP_FRAMES: usize = 4;
/// How close to the end (seconds) counts as the end: the last frame's time is a frame short of the duration.
const END_SLACK: f64 = 0.05;
/// The timescale a seek asks in (CMTime's units a second): finer than any frame rate.
const SEEK_TIMESCALE: i32 = 600;

/// One video frame mapped into Metal for binding during command encoding.
pub(crate) struct Frame {
    pub(crate) tex: Tex,
    /// How its texels encode light, as `SurfaceInst::hdr`: x the transfer (`Transfer`), y the peak in SDR-white units
    /// from its light-level metadata (0: unknown), z 1 for BT.2020 primaries.
    pub(crate) hdr: [f32; 4],
    /// The window frame that last drew it (Media's serial).
    sampled: core::cell::Cell<u64>,
    /// The CoreVideo texture and its pixel buffer: while these live, AVFoundation does not recycle the buffer `tex` reads.
    _cv: CFRetained<CVMetalTexture>,
    _buf: Retained<CVPixelBuffer>,
}

impl Frame {
    /// The command retains Metal textures, but CoreVideo also needs its wrapper and backing
    /// buffer held until completion, even when Media or an entire player goes away first.
    pub(crate) fn retain_samples<'a>(
        cmd: &ProtocolObject<dyn MTLCommandBuffer>,
        frames: impl Iterator<Item = &'a Frame>,
    ) {
        let pins: Vec<_> = frames.map(|f| (f._cv.clone(), f._buf.clone())).collect();
        if pins.is_empty() {
            return;
        }
        let hold = block2::RcBlock::new(move |_: NonNull<ProtocolObject<dyn MTLCommandBuffer>>| {
            // Capture only the owned handles. Metal releases the block after it runs.
            let _ = &pins;
        });
        // SAFETY: the uncommitted command copies this block. CoreVideo retain/release
        // is thread-safe. The block neither accesses pixel data nor captures Rc or AVPlayer.
        unsafe { cmd.addCompletedHandler(block2::RcBlock::as_ptr(&hold)) };
    }
}

struct Player {
    src: String,
    player: Retained<AVPlayer>,
    item: Retained<AVPlayerItem>,
    output: Retained<AVPlayerItemVideoOutput>,
    /// Newest last.
    frames: VecDeque<Rc<Frame>>,
    /// Frames pulled so far: a shader that samples it renders again when this moves.
    version: u64,
    /// What was last applied of the spec's play and muted (None: nothing yet), so a change applies once.
    play: Option<bool>,
    muted: Option<bool>,
    looped: bool,
    ended: bool,
    /// A paused video with no frame yet was sought to its start once, so its output has a first frame to hand over.
    prerolled: bool,
    /// Pulls frames this prepare (visible, or sampled by a visible shader).
    pulling: bool,
    error: Option<String>,
}

/// A player, or why there is none (the error names the src).
enum Entry {
    Live(Box<Player>),
    Broken { src: String, error: String },
}

struct Slot {
    entry: Entry,
    seen: Instant,
}

pub(crate) struct Videos {
    dev: Dev,
    /// Made on first use: CoreVideo's Metal texture cache on the Renderer's device (or why it could not be made).
    cache: Option<Result<CFRetained<CVMetalTextureCache>, String>>,
    slots: HashMap<u64, Slot>,
}

/// Seconds of a CMTime, when it is a number (not invalid, indefinite or infinite).
fn secs(t: CMTime) -> Option<f64> {
    // A copy: CMTime is packed(4).
    let flags = { t.flags };
    if !flags.contains(CMTimeFlags::Valid) || flags.intersects(CMTimeFlags::ImpliedValueFlagsMask) {
        return None;
    }
    (t.timescale > 0).then(|| to_f64(t.value) / f64::from(t.timescale))
}

const ZERO: CMTime = CMTime { value: 0, timescale: 1, flags: CMTimeFlags::Valid, epoch: 0 };

/// An NSError's words.
fn words(e: Option<Retained<objc2_foundation::NSError>>) -> String {
    e.map_or_else(|| "AVFoundation gave no reason".to_owned(), |e| e.localizedDescription().to_string())
}

impl Player {
    /// Open `src` (an absolute path or an http(s) URL), paused at its start.
    fn open(src: &str, mtm: MainThreadMarker) -> Result<Self, String> {
        let url = if src.starts_with("http://") || src.starts_with("https://") {
            NSURL::URLWithString(&NSString::from_str(src)).ok_or_else(|| format!("{src}: not a URL AVFoundation can read"))?
        } else {
            let meta = std::fs::metadata(src).map_err(|e| format!("{src}: {e}"))?;
            if !meta.is_file() {
                return Err(format!("{src}: not a file"));
            }
            NSURL::fileURLWithPath(&NSString::from_str(src))
        };
        // The output's buffers: RGBA half floats of the unconverted signal (module doc), IOSurface-backed so CoreVideo can
        // map them into Metal.
        // SAFETY: two CoreVideo string constants, alive for the process.
        let (format_key, metal_key) = unsafe { (kCVPixelBufferPixelFormatTypeKey, kCVPixelBufferMetalCompatibilityKey) };
        let format = NSNumber::numberWithUnsignedInt(kCVPixelFormatType_64RGBAHalf);
        let metal = NSNumber::numberWithBool(true);
        let (format, metal): (&AnyObject, &AnyObject) = (&format, &metal);
        let attrs = NSDictionary::<NSString, AnyObject>::from_slices::<NSString>(&[format_key.as_ref(), metal_key.as_ref()], &[format, metal]);
        // SAFETY: AVFoundation's documented constructors and setters with live arguments; the attributes dictionary holds
        // CoreVideo keys with NSNumber values, the types those keys take. The item, output and player are retained here and
        // released (output first taken off the item) by Drop.
        unsafe {
            let asset = AVURLAsset::URLAssetWithURL_options(&url, None);
            let item = AVPlayerItem::playerItemWithAsset(&asset, mtm);
            let output = AVPlayerItemVideoOutput::initWithPixelBufferAttributes(AVPlayerItemVideoOutput::alloc(), Some(&attrs));
            item.addOutput(&output);
            let player = AVPlayer::playerWithPlayerItem(Some(&item), mtm);
            // The end is handled here (loop or stop), polled.
            player.setActionAtItemEnd(AVPlayerActionAtItemEnd::Pause);
            Ok(Self {
                src: src.to_owned(),
                player,
                item,
                output,
                frames: VecDeque::new(),
                version: 0,
                play: None,
                muted: None,
                looped: false,
                ended: false,
                prerolled: false,
                pulling: false,
                error: None,
            })
        }
    }

    fn set_playing(&self, play: bool) {
        // SAFETY: Player retains the AVPlayer and cannot leave its creating main thread.
        unsafe {
            if play {
                self.player.play();
            } else {
                self.player.pause();
            }
        }
    }

    // A terminal error suppresses future steps, including any later pause request.
    fn fail(&mut self, why: String) {
        self.set_playing(false);
        self.error = Some(why);
    }

    fn seek(&self, to: CMTime) {
        // SAFETY: AVPlayer's documented seek, exact (zero tolerance both ways), with valid CMTimes.
        unsafe { self.player.seekToTime_toleranceBefore_toleranceAfter(to, ZERO, ZERO) };
    }

    fn ready(&self) -> bool {
        // SAFETY: main-thread getter on the retained item.
        (unsafe { self.item.status() }) == AVPlayerItemStatus::ReadyToPlay
    }

    /// Why it cannot play, once AVFoundation says.
    fn failure(&self) -> Option<String> {
        // SAFETY: both objects are retained on their main thread. Errors are optional.
        unsafe {
            if self.item.status() == AVPlayerItemStatus::Failed {
                return Some(format!("{}: {}", self.src, words(self.item.error())));
            }
            if self.player.status() == AVPlayerStatus::Failed {
                return Some(format!("{}: {}", self.src, words(self.player.error())));
            }
        }
        None
    }

    fn time(&self) -> f64 {
        // SAFETY: the retained item returns its time by value on its main thread.
        secs(unsafe { self.item.currentTime() }).unwrap_or(0.0)
    }

    fn duration(&self) -> Option<f64> {
        // SAFETY: main-thread getter on the retained item. secs rejects indefinite durations.
        secs(unsafe { self.item.duration() }).filter(|d| *d > 0.0)
    }

    /// One prepare: apply the spec's changes, note an error, loop or stop at the end, pull a frame when `pull`.
    fn step(&mut self, spec: &VideoSpec, pull: bool, cache: Result<&CVMetalTextureCache, &str>, done: u64) {
        self.pulling = pull;
        if self.error.is_some() {
            return;
        }
        if let Some(why) = self.failure() {
            self.fail(why);
            return;
        }
        self.looped = spec.looped;
        if self.muted != Some(spec.muted) {
            // SAFETY: the retained player is main-thread confined and takes a bool.
            unsafe { self.player.setMuted(spec.muted) };
            self.muted = Some(spec.muted);
        }
        if let Some(s) = spec.seek {
            // SAFETY: CMTimeMakeWithSeconds only receives finite seconds.
            let target = s.is_finite().then(|| unsafe { CMTime::with_seconds(s.max(0.0), SEEK_TIMESCALE) });
            let Some(target) = target.filter(|t| secs(*t).is_some()) else {
                self.fail(format!("{}: seek time {s} is out of range", self.src));
                return;
            };
            self.seek(target);
            self.ended = false;
        }
        if self.play != Some(spec.play) {
            if spec.play && self.ended {
                self.seek(ZERO);
                self.ended = false;
            }
            self.set_playing(spec.play);
            self.play = Some(spec.play);
        }
        if spec.play
            && !self.ended
            && self.duration().is_some_and(|end| self.time() >= end - END_SLACK)
        {
            if self.looped {
                self.seek(ZERO);
                self.set_playing(true);
            } else {
                self.set_playing(false);
                self.ended = true;
            }
        }
        // A paused video shows its first frame: an exact seek to the start makes the output hand one over.
        if !spec.play && self.frames.is_empty() && !self.prerolled && self.ready() {
            self.seek(ZERO);
            self.prerolled = true;
        }
        // Do not grow the mapping queue while a window command still owns its
        // oldest entry. AVPlayer supplies the current frame when we resume.
        if pull && (self.frames.len() < KEEP_FRAMES || self.frames.front().is_some_and(|f| f.sampled.get() <= done)) {
            match cache {
                Ok(cache) => self.pull(cache),
                Err(why) => self.fail(format!("{}: {why}", self.src)),
            }
        }
        // Trim older mappings after the window passes that sampled them complete.
        // Shader commands have their own CoreVideo retains and need no Rc here.
        while self.frames.len() > KEEP_FRAMES
            && self.frames.front().is_some_and(|f| f.sampled.get() <= done)
        {
            self.frames.pop_front();
        }
    }

    /// The frame for now, when the output has one newer than the last taken.
    fn pull(&mut self, cache: &CVMetalTextureCache) {
        let host = objc2_quartz_core::CACurrentMediaTime();
        // SAFETY: the video output's documented calls with a valid item time; the copied buffer is ours (Retained releases
        // it), and the out pointer for the display time may be null.
        let buf = unsafe {
            let at = self.output.itemTimeForHostTime(host);
            if secs(at).is_none() || !self.output.hasNewPixelBufferForItemTime(at) {
                return;
            }
            self.output.copyPixelBufferForItemTime_itemTimeForDisplay(at, core::ptr::null_mut())
        };
        // A null buffer means nothing is to be shown for that time: keep the last frame.
        let Some(buf) = buf else { return };
        let (w, h) = (CVPixelBufferGetWidth(&buf), CVPixelBufferGetHeight(&buf));
        // The output attributes request this layout, but validate the actual buffer.
        // GPU-only mapping does not lock or dereference the CPU base address.
        let stride = CVPixelBufferGetBytesPerRow(&buf);
        if w == 0 || h == 0 || CVPixelBufferIsPlanar(&buf)
            || w.checked_mul(h).map_or(true, |n| n > crate::gpu::MAX_FRAME_PIXELS)
            || CVPixelBufferGetPixelFormatType(&buf) != kCVPixelFormatType_64RGBAHalf
            || stride % 8 != 0 || w > stride / 8
            || stride.checked_mul(h).map_or(true, |size| isize::try_from(size).is_err() || size > CVPixelBufferGetDataSize(&buf))
        {
            self.fail(format!("{}: invalid RGBA16Float frame ({w}x{h}, stride {stride})", self.src));
            return;
        }
        let mut out: *mut CVMetalTexture = core::ptr::null_mut();
        // SAFETY: live cache and checked packed RGBA half-float buffer mapped whole as
        // plane 0. The cache checks Metal compatibility. The result slot is writable.
        let r = unsafe {
            CVMetalTextureCache::create_texture_from_image(
                None,
                cache,
                &buf,
                None,
                MTLPixelFormat::RGBA16Float,
                w,
                h,
                0,
                NonNull::from(&mut out),
            )
        };
        let mapped = NonNull::new(out).map(|cv| {
            // SAFETY: a non-null Create output carries one retain, adopted before testing status.
            unsafe { CFRetained::from_raw(cv) }
        });
        let Some(cv) = mapped.filter(|_| r == kCVReturnSuccess) else {
            self.fail(format!("{}: CoreVideo could not map a {w}x{h} frame into Metal (CVReturn {r})", self.src));
            return;
        };
        let Some(tex) = CVMetalTextureGetTexture(&cv) else {
            self.fail(format!("{}: CoreVideo gave a frame with no Metal texture", self.src));
            return;
        };
        let hdr = encoding(&buf);
        self.frames.push_back(Rc::new(Frame { tex, hdr, sampled: core::cell::Cell::new(0), _cv: cv, _buf: buf }));
        self.version += 1;
    }

    fn state(&self) -> VideoState {
        // SAFETY: both main-thread objects are retained and return values by copy.
        let (control, size) = unsafe { (self.player.timeControlStatus(), self.item.presentationSize()) };
        let natural = (size.width.is_finite() && size.height.is_finite() && size.width >= 1.0 && size.height >= 1.0)
            .then(|| (to_u32(size.width.round()), to_u32(size.height.round())));
        let mapped = self.frames.back().and_then(|f| {
            Some((u32::try_from(f.tex.width()).ok()?, u32::try_from(f.tex.height()).ok()?))
        });
        VideoState {
            ready: self.ready(),
            time: self.time(),
            duration: self.duration().unwrap_or(0.0),
            playing: !self.ended && self.error.is_none() && control != AVPlayerTimeControlStatus::Paused,
            ended: self.ended,
            size: natural.or(mapped),
            error: self.error.clone(),
        }
    }

    /// Visible and changing: playing, or still waiting for its first frame.
    fn moving(&self) -> bool {
        if !self.pulling || self.error.is_some() {
            return false;
        }
        // SAFETY: main-thread status read on the retained player.
        let control = unsafe { self.player.timeControlStatus() };
        self.frames.is_empty() || (!self.ended && control != AVPlayerTimeControlStatus::Paused)
    }
}

impl Drop for Player {
    fn drop(&mut self) {
        // SAFETY: all three main-thread objects remain retained. open attached this output exactly once.
        unsafe {
            self.player.pause();
            self.item.removeOutput(&self.output);
        }
    }
}

impl Videos {
    pub(crate) fn new(dev: &Dev) -> Self {
        Self { dev: dev.clone(), cache: None, slots: HashMap::new() }
    }

    /// CoreVideo's Metal texture cache, made once.
    fn cache(&mut self) -> Result<&CVMetalTextureCache, &str> {
        let dev = &self.dev;
        let made = self.cache.get_or_insert_with(|| {
            let mut out: *mut CVMetalTextureCache = core::ptr::null_mut();
            // SAFETY: a live device, no attributes, and a valid place for the result (+1, Create rule).
            let r = unsafe { CVMetalTextureCache::create(None, None, dev, None, NonNull::from(&mut out)) };
            let cache = NonNull::new(out).map(|c| {
                // SAFETY: adopt the Create retain immediately, including on a status error.
                unsafe { CFRetained::from_raw(c) }
            });
            match cache.filter(|_| r == kCVReturnSuccess) {
                Some(c) => Ok(c),
                None => Err(format!("CoreVideo made no Metal texture cache (CVReturn {r})")),
            }
        });
        match made {
            Ok(c) => Ok(&**c),
            Err(why) => Err(why.as_str()),
        }
    }

    /// Step every player `specs` names (making new ones), pulling frames for the visible and for those in `sampled`; drop
    /// those unasked for [`FORGET_SECS`].
    pub(crate) fn prepare(&mut self, specs: &[&VideoSpec], sampled: &HashSet<u64>, now: Instant, done: u64) {
        let mtm = MainThreadMarker::new();
        if self.cache.is_none() && !specs.is_empty() {
            let _ = self.cache();
        }
        if let Some(Ok(c)) = &self.cache {
            // CoreVideo asks for this periodically: it recycles textures no one holds.
            c.flush(0);
        }
        for spec in specs {
            let stale = self.slots.get(&spec.key).map_or(true, |s| match &s.entry {
                Entry::Live(p) => p.src != spec.src,
                Entry::Broken { src, .. } => *src != spec.src,
            });
            if stale {
                let entry = match mtm {
                    None => Entry::Broken {
                        src: spec.src.clone(),
                        error: format!(
                            "{}: videos play only on the main thread (AVPlayer is main-thread only), and Media::prepare ran on another",
                            spec.src
                        ),
                    },
                    Some(mtm) => match Player::open(&spec.src, mtm) {
                        Ok(p) => Entry::Live(Box::new(p)),
                        Err(error) => Entry::Broken { src: spec.src.clone(), error },
                    },
                };
                self.slots.insert(spec.key, Slot { entry, seen: now });
            }
            let pull = spec.visible || sampled.contains(&spec.key);
            // The cache is borrowed apart from the slot (two fields).
            let cache = match &self.cache {
                Some(Ok(c)) => Ok(&**c),
                Some(Err(why)) => Err(why.as_str()),
                None => Err("CoreVideo's Metal texture cache was not made"),
            };
            let Some(slot) = self.slots.get_mut(&spec.key) else { continue };
            slot.seen = now;
            if let Entry::Live(p) = &mut slot.entry {
                p.step(spec, pull, cache, done);
            }
        }
        // Submitted commands hold their own CoreVideo references.
        self.slots.retain(|_, s| now.duration_since(s.seen).as_secs_f64() < FORGET_SECS);
    }

    pub(crate) fn retain_samples(&self, cmd: &ProtocolObject<dyn MTLCommandBuffer>, serial: u64) {
        let frames = self.slots.values().filter_map(|slot| {
            let Entry::Live(p) = &slot.entry else { return None };
            let frame = p.frames.back()?;
            (frame.sampled.get() == serial).then_some(frame.as_ref())
        });
        Frame::retain_samples(cmd, frames);
    }

    /// The newest frame of `key`'s video, marked drawn by window frame `serial`.
    pub(crate) fn front(&self, key: u64, serial: u64) -> Option<&Tex> {
        let Entry::Live(p) = &self.slots.get(&key)?.entry else { return None };
        let f = p.frames.back()?;
        f.sampled.set(serial);
        Some(&f.tex)
    }

    /// How the newest frame of `key`'s video encodes light (`Frame::hdr`); None when it has no frame.
    pub(crate) fn encoding(&self, key: u64) -> Option<[f32; 4]> {
        let Entry::Live(p) = &self.slots.get(&key)?.entry else { return None };
        p.frames.back().map(|f| f.hdr)
    }

    /// The newest frame and version. The shader holds the Rc while encoding,
    /// then its command holds the CoreVideo resources until completion.
    pub(crate) fn frame(&self, key: u64) -> Option<(Rc<Frame>, u64)> {
        let Entry::Live(p) = &self.slots.get(&key)?.entry else { return None };
        p.frames.back().map(|f| (f.clone(), p.version))
    }

    /// Whether `key` names a video (live or broken).
    pub(crate) fn has(&self, key: u64) -> bool {
        self.slots.contains_key(&key)
    }

    pub(crate) fn state(&self, key: u64) -> Option<VideoState> {
        match &self.slots.get(&key)?.entry {
            Entry::Live(p) => Some(p.state()),
            Entry::Broken { error, .. } => Some(VideoState { error: Some(error.clone()), ..VideoState::default() }),
        }
    }

    pub(crate) fn moving(&self) -> bool {
        self.slots.values().any(|s| matches!(&s.entry, Entry::Live(p) if p.moving()))
    }

    /// Every pulled video has its first frame or an error.
    pub(crate) fn settled(&self) -> bool {
        self.slots.values().all(|s| match &s.entry {
            Entry::Live(p) => !p.pulling || p.error.is_some() || !p.frames.is_empty(),
            Entry::Broken { .. } => true,
        })
    }
}

/// How a pixel buffer's texels encode light (`Frame::hdr`), from the attachments the decoder puts on it: the transfer
/// function and primaries, and the peak from the content light level (MaxCLL) or else the mastering display's maximum
/// luminance. A buffer with neither PQ nor HLG is SDR (x 0), drawn as it is.
fn encoding(buf: &CVPixelBuffer) -> [f32; 4] {
    // SAFETY: CoreVideo's attachment keys and values, static for the process; `attachment` takes a live buffer and a
    // null mode pointer (the mode is not wanted) and returns a +1 reference or None.
    let (transfer, primaries, cll, mastering) = unsafe {
        let get = |key: &CFString| buf.attachment(key, core::ptr::null_mut());
        (
            get(kCVImageBufferTransferFunctionKey),
            get(kCVImageBufferColorPrimariesKey),
            get(kCVImageBufferContentLightLevelInfoKey),
            get(kCVImageBufferMasteringDisplayColorVolumeKey),
        )
    };
    let is = |v: &Option<CFRetained<objc2_core_foundation::CFType>>, want: &CFString| {
        v.as_ref().and_then(|v| v.downcast_ref::<CFString>()).is_some_and(|s| s == want)
    };
    // SAFETY: CoreVideo's static string constants.
    let (pq, hlg, bt2020) = unsafe {
        (kCVImageBufferTransferFunction_SMPTE_ST_2084_PQ, kCVImageBufferTransferFunction_ITU_R_2100_HLG, kCVImageBufferColorPrimaries_ITU_R_2020)
    };
    let transfer = if is(&transfer, pq) {
        Transfer::Pq
    } else if is(&transfer, hlg) {
        Transfer::Hlg
    } else {
        return [0.0; 4];
    };
    let bytes = |v: Option<CFRetained<objc2_core_foundation::CFType>>| v.and_then(|v| v.downcast_ref::<CFData>().map(CFData::to_vec));
    // MaxCLL: two big-endian u16, MaxCLL then MaxFALL, in cd/m² (CTA-861.3). Mastering display colour volume: six u16
    // primaries, two u16 white point, then max and min luminance as big-endian u32 in 0.0001 cd/m² (SMPTE ST 2086).
    let max_cll = bytes(cll).and_then(|b| {
        let [hi, lo, ..] = b.as_slice() else { return None };
        Some(f32::from(u16::from_be_bytes([*hi, *lo])))
    });
    let mastering_max = bytes(mastering).and_then(|b| {
        let [a, b, c, d, ..] = b.get(16..)? else { return None };
        Some(to_f32(u32::from_be_bytes([*a, *b, *c, *d])) * 0.0001)
    });
    let nits = max_cll.filter(|n| *n > 0.0).or(mastering_max.filter(|n| *n > 0.0));
    let peak = nits.map_or(0.0, |n| n / WHITE_NITS);
    let signal = match transfer {
        Transfer::Srgb => 0.0,
        Transfer::Pq => 1.0,
        Transfer::Hlg => 2.0,
    };
    [signal, peak, if is(&primaries, bt2020) { 1.0 } else { 0.0 }, 0.0]
}
