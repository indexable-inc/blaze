//! The mp4, natively and with no copy of a frame: each frame is a pixel buffer from the VideoToolbox session's own pool
//! (`x420`: 10-bit 4:2:0 biplanar, limited range, IOSurface-backed), whose two planes CoreVideo maps into Metal so the
//! HDR10 pass (`hdr.rs`) writes them directly; VideoToolbox encodes it as HEVC Main 10 on the media engine (hardware
//! required: no software encoder is ever taken), and AVAssetWriter writes the compressed samples into the mp4 as they are
//! (passthrough), with the soundtrack beside them as Apple Lossless (ALAC), 24-bit stereo at 48 kHz.
//!
//! The stream is tagged HDR10 (BT.2020 primaries and matrix, the PQ transfer, chroma sited left) on every buffer and on
//! the session, with the mastering display (P3-D65, 1000 nits peak) as SEI. The encoder calls back on its own threads; each
//! compressed sample is sent to the caller's thread, which appends it to the writer, interleaved with the audio by time.
//!
//! A driver over VideoToolbox, CoreVideo, CoreMedia and AVFoundation. Errors are [`EncodeError`], naming the call and
//! its status; the file's path is said by the caller, who chose it. Left on std, each for a piece bstd lacks (listed in
//! the lane's report): the channel from the encoder's own threads (`std::sync::mpsc`: bstd's `Chan::send` takes a `Cx`,
//! which a VideoToolbox callback thread has none of, and carries only `Flat` values, which a retained CMSampleBuffer is
//! not) and the bounded waits on it (`recv_timeout`), each callback's `Sender`, the pending samples' `VecDeque` and
//! the soundtrack's `Vec` (harness-native-blaze's `soundtrack` gives a std `Vec`; the encoder takes no allocator yet: the
//! next step is `EncoderOpts { alloc, .. }` from `main`'s heap). The writer's stall is timed and waited out on `main`'s
//! `Clock` grant. The caller publishes the staged file through its `Fs` grant after the writer finishes.
use core::num::TryFromIntError;
use core::ptr::NonNull;
use core::time::Duration;
use std::collections::VecDeque;
use std::sync::mpsc::{Receiver, RecvTimeoutError, Sender};

use blaze_text::{Put, PutDisplay, Show, Writes};
use bstd::Cx;
use bstd::clock::{Clock, SleepError};

use block2::RcBlock;
use harness_native_render::gpu::{Dev, Tex};
use objc2::rc::Retained;
use objc2::runtime::AnyObject;
use objc2_av_foundation::{
    AVAssetWriter, AVAssetWriterInput, AVAssetWriterStatus, AVFileTypeMPEG4, AVMediaTypeAudio, AVMediaTypeVideo,
};
use objc2_avf_audio::{AVEncoderBitDepthHintKey, AVFormatIDKey, AVNumberOfChannelsKey, AVSampleRateKey};
use objc2_core_audio_types::{
    AudioStreamBasicDescription, kAudioFormatFlagIsFloat, kAudioFormatFlagIsPacked, kAudioFormatLinearPCM,
    kAudioFormatAppleLossless,
};
use objc2_core_foundation::{CFBoolean, CFData, CFDictionary, CFNumber, CFRetained, CFString, CFType};
use objc2_core_media::{
    CMAudioFormatDescriptionCreate, CMAudioSampleBufferCreateReadyWithPacketDescriptions, CMBlockBuffer,
    CMFormatDescription, CMSampleBuffer, CMTime, kCMBlockBufferAssureMemoryNowFlag, kCMTimeInvalid,
    kCMVideoCodecType_HEVC,
};
use objc2_core_video::{
    CVAttachmentMode, CVMetalTexture, CVMetalTextureCache, CVMetalTextureGetTexture, CVPixelBuffer, CVPixelBufferPool,
    kCVImageBufferChromaLocationBottomFieldKey, kCVImageBufferChromaLocationTopFieldKey, kCVImageBufferChromaLocation_Left,
    kCVImageBufferColorPrimariesKey, kCVImageBufferColorPrimaries_ITU_R_2020, kCVImageBufferTransferFunctionKey,
    kCVImageBufferTransferFunction_SMPTE_ST_2084_PQ, kCVImageBufferYCbCrMatrixKey, kCVImageBufferYCbCrMatrix_ITU_R_2020,
    kCVMetalTextureUsage, kCVPixelBufferHeightKey, kCVPixelBufferIOSurfacePropertiesKey, kCVPixelBufferMetalCompatibilityKey,
    kCVPixelBufferPixelFormatTypeKey, kCVPixelBufferWidthKey, kCVPixelFormatType_420YpCbCr10BiPlanarVideoRange,
    CVPixelBufferGetBytesPerRowOfPlane, CVPixelBufferGetHeightOfPlane, CVPixelBufferGetWidthOfPlane,
    CVPixelBufferGetPlaneCount, CVPixelBufferGetPixelFormatType, kCVReturnSuccess,
};
use objc2_foundation::{NSDictionary, NSError, NSNumber, NSString, NSURL};
use objc2_metal::{MTLPixelFormat, MTLTextureUsage};
use objc2_video_toolbox::{
    VTCompressionSession, VTEncodeInfoFlags, VTSessionSetProperty, kVTCompressionPropertyKey_AllowFrameReordering,
    kVTCompressionPropertyKey_ColorPrimaries, kVTCompressionPropertyKey_ExpectedFrameRate,
    kVTCompressionPropertyKey_HDRMetadataInsertionMode, kVTCompressionPropertyKey_MasteringDisplayColorVolume,
    kVTCompressionPropertyKey_MaxKeyFrameInterval, kVTCompressionPropertyKey_MaxKeyFrameIntervalDuration,
    kVTCompressionPropertyKey_PrioritizeEncodingSpeedOverQuality, kVTCompressionPropertyKey_ProfileLevel,
    kVTCompressionPropertyKey_Quality, kVTCompressionPropertyKey_RealTime, kVTCompressionPropertyKey_SpatialAdaptiveQPLevel,
    kVTCompressionPropertyKey_TransferFunction, kVTCompressionPropertyKey_YCbCrMatrix, kVTHDRMetadataInsertionMode_Auto,
    kVTProfileLevel_HEVC_Main10_AutoLevel, kVTQPModulationLevel_Default,
    kVTVideoEncoderSpecification_RequireHardwareAcceleratedVideoEncoder,
};

use crate::hdr::PEAK_NITS;

/// Constant quality, 0 to 1 (VideoToolbox's scale; ffmpeg's `-q:v 85`).
const QUALITY: f64 = 0.85;
/// The soundtrack's bits a sample, lossless: YouTube re-encodes whatever it is given, so the master's audio is ALAC, not
/// a lossy AAC (whose Apple encoder also stops at 320 kb/s for 48 kHz stereo, short of YouTube's recommended 384).
const AUDIO_BITS: i32 = 24;
/// Audio frames a sample buffer of the soundtrack holds.
const AUDIO_CHUNK: usize = 4096;
/// How far (seconds) the audio is fed ahead of the video appended so far: AVAssetWriter interleaves the two and holds back
/// whichever input runs too far ahead.
const AUDIO_LEAD: f64 = 1.0;
/// Frames handed to the encoder and not yet back: past this, the caller waits for one (each holds a pool buffer, 100 MB
/// at 8K).
const IN_FLIGHT: u16 = 32;
/// The longest any one wait (the encoder, the writer's readiness, the finish) may take before it is an error.
const WAIT: Duration = Duration::from_secs(120);

/// One compressed frame from the encoder, or why there is none.
type Encoded = Result<Sample, Lost>;

/// Why the encoder gave a frame no sample: what its callback can say (plain data, so it crosses from the encoder's thread).
#[derive(Clone, Copy)]
pub enum Lost {
    Failed { frame: usize, status: i32 },
    Dropped { frame: usize },
    NoSampleBuffer { frame: usize },
}

/// A call that returned a status other than success.
#[derive(Clone, Copy)]
pub enum Call {
    /// `VTSessionSetProperty` of one of [`Property`].
    Set(Property),
    PrepareToEncode,
    EncodeFrame { frame: u32 },
    CompleteFrames,
    AudioFormat { rate: u32 },
    BlockBufferCreate,
    BlockBufferReplace,
    AudioSampleBuffer { at: usize },
}

/// A compression property the encoder sets, with the value it sets it to.
#[derive(Clone, Copy)]
pub enum Property {
    ProfileLevel,
    Quality,
    RealTime,
    PrioritizeSpeed,
    AllowFrameReordering,
    MaxKeyFrameInterval { gop: i32 },
    MaxKeyFrameIntervalDuration,
    ExpectedFrameRate { fps: f32 },
    SpatialAdaptiveQp,
    ColorPrimaries,
    TransferFunction,
    YCbCrMatrix,
    MasteringDisplay,
    HdrMetadataInsertion,
}

/// Rejected inputs, missing resources and failures returned by the frameworks.
pub enum EncodeError {
    InvalidDimensions { w: u32, h: u32 },
    InvalidFrameRate { fps: f32 },
    InvalidAudioRate { rate: u32 },
    EmptyAudioChunk { at: usize },
    FrameOrder { frame: u32, last: u32 },
    FrameLimit { frame: u32, sent: u32 },
    TargetSize { frame: u32, actual: (usize, usize), expected: (usize, usize) },
    InvalidPixelBuffer { format: u32, planes: usize },
    IntegerRange { field: &'static str, why: TryFromIntError },
    InvalidPlane { plane: usize, w: usize, h: usize, stride: usize, expected: (usize, usize) },
    /// A frame the encoder's callback said nothing usable of.
    Lost(Lost),
    /// A call returned a status other than 0.
    Status { call: Call, status: i32 },
    NoHardwareEncoder { w: u32, h: u32, status: i32 },
    NoTextureCache { cv: i32 },
    NoPool,
    /// The wait for the writer's readiness was cut short (the task's deadline or cancellation, or the clock's driver).
    Sleep(SleepError),
    NoMp4Type,
    Writer(Retained<NSError>),
    NoPixelBuffer { frame: u32, cv: i32 },
    MapPlane { plane: usize, w: usize, h: usize, format: MTLPixelFormat, cv: i32 },
    NoPlaneTexture { plane: usize },
    EncoderSilent { frame: u32, in_flight: u32 },
    ChannelClosed,
    NoFormatHint,
    InvalidTimestamp,
    NoVideoType,
    NoAudioType,
    NoAudioKey { name: &'static str },
    CannotAddVideo,
    AlacRefused { rate: u32 },
    CannotAddAudio,
    StartWriting(Option<Retained<NSError>>),
    NoFrames,
    NoVideoInput,
    NoAudioInput,
    VideoAppend(Option<Retained<NSError>>),
    AudioAppend { at_s: f64, why: Option<Retained<NSError>> },
    WriterStalled { pending: usize, audio_left: bool, why: Option<Retained<NSError>> },
    CountMismatch { sent: u32, received: u64 },
    FinishWait(RecvTimeoutError),
    FinishFailed { status: isize, why: Option<Retained<NSError>> },
    NoAudioFormat,
    NoBlockBuffer,
    NoAudioSample,
}

impl Show for Property {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            Property::ProfileLevel => _ = out.str("ProfileLevel = HEVC_Main10_AutoLevel"),
            Property::Quality => _ = out.str("Quality = ").float(QUALITY),
            Property::RealTime => _ = out.str("RealTime = false"),
            Property::PrioritizeSpeed => _ = out.str("PrioritizeEncodingSpeedOverQuality = false"),
            Property::AllowFrameReordering => _ = out.str("AllowFrameReordering = true"),
            Property::MaxKeyFrameInterval { gop } => _ = out.str("MaxKeyFrameInterval = ").int(gop),
            Property::MaxKeyFrameIntervalDuration => _ = out.str("MaxKeyFrameIntervalDuration = 0.5"),
            Property::ExpectedFrameRate { fps } => _ = out.str("ExpectedFrameRate = ").float(fps),
            Property::SpatialAdaptiveQp => _ = out.str("SpatialAdaptiveQPLevel = Default"),
            Property::ColorPrimaries => _ = out.str("ColorPrimaries = ITU_R_2020"),
            Property::TransferFunction => _ = out.str("TransferFunction = SMPTE_ST_2084_PQ"),
            Property::YCbCrMatrix => _ = out.str("YCbCrMatrix = ITU_R_2020"),
            Property::MasteringDisplay => _ = out.str("MasteringDisplayColorVolume"),
            Property::HdrMetadataInsertion => _ = out.str("HDRMetadataInsertionMode = Auto"),
        }
    }
}

impl Show for Call {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            Call::Set(p) => _ = out.str("VideoToolbox refused ").show(&p),
            Call::PrepareToEncode => _ = out.str("VTCompressionSessionPrepareToEncodeFrames"),
            Call::EncodeFrame { frame } => _ = out.str("VTCompressionSessionEncodeFrame refused frame ").int(frame),
            Call::CompleteFrames => _ = out.str("VTCompressionSessionCompleteFrames"),
            Call::AudioFormat { rate } => _ = out.str("CMAudioFormatDescriptionCreate for ").int(rate).str(" Hz stereo float"),
            Call::BlockBufferCreate => _ = out.str("CMBlockBufferCreateWithMemoryBlock"),
            Call::BlockBufferReplace => _ = out.str("CMBlockBufferReplaceDataBytes"),
            Call::AudioSampleBuffer { at } => _ = out.str("CMAudioSampleBufferCreateReadyWithPacketDescriptions at frame ").int(at),
        }
    }
}

/// An NSError's words, or that AVFoundation gave none.
struct Words<'e>(&'e Option<Retained<NSError>>);

impl Show for Words<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self.0 {
            Some(e) => _ = out.put_display(&*e.localizedDescription()),
            None => _ = out.str("AVFoundation gave no reason"),
        }
    }
}

impl Show for EncodeError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("encode: ");
        let wait = WAIT.as_secs();
        match self {
            EncodeError::InvalidDimensions { w, h } => {
                out.str("invalid frame size ").int(*w).byte(b'x').int(*h).str(" (expected positive even i32 dimensions)");
            }
            EncodeError::InvalidFrameRate { fps } => {
                out.str("invalid frame rate ").float(*fps).str(" fps (rounded fps × 1000 must fit a positive i32)");
            }
            EncodeError::InvalidAudioRate { rate } => {
                out.str("invalid audio sample rate ").int(*rate).str(" Hz (expected a positive i32)");
            }
            EncodeError::EmptyAudioChunk { at } => _ = out.str("empty audio chunk at sample ").int(*at),
            EncodeError::FrameOrder { frame, last } => {
                out.str("invalid frame index ").int(*frame).str(" (must exceed ").int(*last).byte(b')');
            }
            EncodeError::FrameLimit { frame, sent } => {
                out.str("cannot submit frame ").int(*frame).str(" after reaching the frame limit of ").int(*sent);
            }
            EncodeError::TargetSize { frame, actual, expected } => {
                out.str("frame ").int(*frame).str(" has target size ").int(actual.0).byte(b'x').int(actual.1);
                out.str(", expected ").int(expected.0).byte(b'x').int(expected.1);
            }
            EncodeError::IntegerRange { field, why } => _ = out.str(field).str(": ").put_display(why),
            EncodeError::InvalidPixelBuffer { format, planes } => {
                out.str("invalid pixel buffer format ").int(*format).str(" with ").int(*planes).str(" planes (expected two-plane x420)");
            }
            EncodeError::InvalidPlane { plane, w, h, stride, expected } => {
                out.str("invalid x420 plane ").int(*plane).str(" layout ").int(*w).byte(b'x').int(*h);
                out.str(" with byte stride ").int(*stride).str(" (expected ").int(expected.0).byte(b'x').int(expected.1);
                out.str(" with whole texels and sufficient row storage)");
            }
            EncodeError::Lost(Lost::Failed { frame, status }) => {
                out.str("VideoToolbox failed frame ").int(*frame).str(" (OSStatus ").int(*status).byte(b')');
            }
            EncodeError::Lost(Lost::Dropped { frame }) => _ = out.str("VideoToolbox dropped frame ").int(*frame),
            EncodeError::Lost(Lost::NoSampleBuffer { frame }) => {
                out.str("VideoToolbox gave frame ").int(*frame).str(" no sample buffer");
            }
            EncodeError::Status { call, status } => _ = out.show(call).str(" (OSStatus ").int(*status).byte(b')'),
            EncodeError::NoHardwareEncoder { w, h, status } => {
                out.str("no hardware HEVC encoder for ").int(*w).byte(b'x').int(*h);
                out.str(" (VTCompressionSessionCreate with RequireHardwareAcceleratedVideoEncoder, OSStatus ").int(*status);
                out.str("); a software encoder is never used");
            }
            EncodeError::NoTextureCache { cv } => _ = out.str("CoreVideo made no Metal texture cache (CVReturn ").int(*cv).byte(b')'),
            EncodeError::NoPool => _ = out.str("the VideoToolbox session has no pixel buffer pool"),
            EncodeError::Sleep(e) => _ = out.str("waiting for the writer: ").put_display(e),
            EncodeError::NoMp4Type => _ = out.str("AVFoundation has no AVFileTypeMPEG4"),
            EncodeError::Writer(e) => _ = out.str("AVAssetWriter: ").put_display(&*e.localizedDescription()),
            EncodeError::NoPixelBuffer { frame, cv } => {
                out.str("frame ").int(*frame).str(": the encoder's pool gave no pixel buffer (CVReturn ").int(*cv).byte(b')');
            }
            EncodeError::MapPlane { plane, w, h, format, cv } => {
                out.str("CoreVideo could not map plane ").int(*plane).str(" (").int(*w).byte(b'x').int(*h).str(", ");
                out.debug(format).str(") into Metal (CVReturn ").int(*cv).byte(b')');
            }
            EncodeError::NoPlaneTexture { plane } => _ = out.str("plane ").int(*plane).str(" mapped to no Metal texture"),
            EncodeError::EncoderSilent { frame, in_flight } => {
                out.str("frame ").int(*frame).str(": the encoder returned nothing for ").int(wait).str(" s with ");
                out.int(*in_flight).str(" frames in it");
            }
            EncodeError::ChannelClosed => _ = out.str("the encoder's channel closed"),
            EncodeError::NoFormatHint => _ = out.str("the first compressed frame has no format description"),
            EncodeError::InvalidTimestamp => _ = out.str("compressed frame has no finite nonnegative presentation time"),
            EncodeError::NoVideoType => _ = out.str("AVFoundation has no AVMediaTypeVideo"),
            EncodeError::NoAudioType => _ = out.str("AVFoundation has no AVMediaTypeAudio"),
            EncodeError::NoAudioKey { name } => _ = out.str("AVFAudio has no ").str(name),
            EncodeError::CannotAddVideo => _ = out.str("AVAssetWriter cannot take the HEVC track"),
            EncodeError::AlacRefused { rate } => {
                out.str("AVAssetWriter refuses ALAC at ").int(*rate).str(" Hz, 2 channels, ").int(AUDIO_BITS).str(" bits");
            }
            EncodeError::CannotAddAudio => _ = out.str("AVAssetWriter cannot take the ALAC track"),
            EncodeError::StartWriting(why) => _ = out.str("AVAssetWriter startWriting: ").show(&Words(why)),
            EncodeError::NoFrames => _ = out.str("the encoder gave no frames"),
            EncodeError::NoVideoInput => _ = out.str("no video input"),
            EncodeError::NoAudioInput => _ = out.str("no audio input"),
            EncodeError::VideoAppend(why) => _ = out.str("AVAssetWriter took no video sample (").show(&Words(why)).byte(b')'),
            EncodeError::AudioAppend { at_s, why } => {
                out.str("AVAssetWriter took no audio at ").float(*at_s).str(" s (").show(&Words(why)).byte(b')');
            }
            EncodeError::WriterStalled { pending, audio_left, why } => {
                out.str("AVAssetWriter took nothing for ").int(wait).str(" s (").int(*pending).str(" video samples waiting, audio ");
                out.str(if *audio_left { "unfinished" } else { "done" }).str("); its status: ").show(&Words(why));
            }
            EncodeError::CountMismatch { sent, received } => {
                out.str("sent ").int(*sent).str(" frames, the encoder gave back ").int(*received);
            }
            EncodeError::FinishWait(RecvTimeoutError::Timeout) => _ = out.str("AVAssetWriter did not finish within ").int(wait).str(" s"),
            EncodeError::FinishWait(RecvTimeoutError::Disconnected) => _ = out.str("AVAssetWriter completion channel disconnected"),
            EncodeError::FinishFailed { status, why } => {
                out.str("finishing failed (status ").int(*status).str("): ").show(&Words(why));
            }
            EncodeError::NoAudioFormat => _ = out.str("CMAudioFormatDescriptionCreate gave nothing"),
            EncodeError::NoBlockBuffer => _ = out.str("CMBlockBufferCreateWithMemoryBlock gave nothing"),
            EncodeError::NoAudioSample => _ = out.str("no audio sample buffer"),
        }
    }
}

/// A compressed sample buffer, moved from the encoder's thread to the writer's.
struct Sample(CFRetained<CMSampleBuffer>);

// SAFETY: only completed VT output is wrapped. Retain/release are thread-safe, and the
// callback transfers its retained sample once without sharing mutable sample state.
unsafe impl Send for Sample {}

// The workspace enables block2 for AVFoundation only. Match VideoToolbox's
// VTCompressionSession.h block entry point so each in-flight frame owns its sender.
// SAFETY: C ABI, CoreMedia's by-value CMTime and the SDK's nullable properties/flags
// and non-null escaping block. The linked objc2-video-toolbox crate supplies the framework.
unsafe extern "C-unwind" {
    fn VTCompressionSessionEncodeFrameWithOutputHandler(
        session: &VTCompressionSession,
        image: &CVPixelBuffer,
        pts: CMTime,
        duration: CMTime,
        properties: Option<&CFDictionary>,
        flags: *mut VTEncodeInfoFlags,
        handler: *mut block2::Block<dyn Fn(i32, VTEncodeInfoFlags, *mut CMSampleBuffer)>,
    ) -> i32;
}

fn callback(body: impl FnOnce()) {
    if let Err(payload) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(body)) {
        // Release the payload, containing a second panic before it reaches the block trampoline.
        if let Err(second) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drop(payload))) {
            let _secondary = core::mem::ManuallyDrop::new(second);
        }
    }
}

struct Session(CFRetained<VTCompressionSession>);

impl Drop for Session {
    fn drop(&mut self) {
        // SAFETY: this unique owner invalidates once before releasing its +1, even on setup failure.
        unsafe { self.0.invalidate() };
    }
}

/// A frame's target: a pixel buffer from the encoder's pool and its two planes mapped into Metal.
pub struct Target {
    /// The `R16Unorm` luma plane, `w x h`.
    pub luma: Tex,
    /// The `RG16Unorm` CbCr plane, `w/2 x h/2`.
    pub chroma: Tex,
    /// While these live, CoreVideo keeps the planes' textures bound to `buf`'s IOSurface.
    _cv: [CFRetained<CVMetalTexture>; 2],
    buf: CFRetained<CVPixelBuffer>,
}

/// The soundtrack: interleaved stereo frames at `rate` Hz, fed as LPCM and encoded to ALAC by the writer.
struct Audio {
    rate: u32,
    frames: Vec<[f32; 2]>,
    /// Frames appended so far.
    at: usize,
    format: CFRetained<CMFormatDescription>,
    input: Option<Retained<AVAssetWriterInput>>,
}

pub struct Encoder {
    session: Session,
    pool: CFRetained<CVPixelBufferPool>,
    cache: CFRetained<CVMetalTextureCache>,
    tx: Sender<Encoded>,
    last_frame: Option<u32>,
    rx: Receiver<Encoded>,
    writer: Retained<AVAssetWriter>,
    /// Made on the first compressed sample: its format description is the passthrough input's format hint.
    video: Option<Retained<AVAssetWriterInput>>,
    audio: Option<Audio>,
    /// Compressed samples received and not yet appended.
    pending: VecDeque<Sample>,
    w: usize,
    h: usize,
    /// A frame is `tick` units of a `timescale`-a-second clock.
    tick: i32,
    timescale: i32,
    sent: u32,
    received: u32,
    /// Where the video appended so far ends, seconds.
    video_end: f64,
    /// `main`'s clock: the writer's stalls are timed and waited out on it.
    clock: Clock,
}

fn status(call: Call, r: i32) -> Result<(), EncodeError> {
    if r == 0 { Ok(()) } else { Err(EncodeError::Status { call, status: r }) }
}

/// The mastering display colour volume (SMPTE ST 2086) as VideoToolbox takes it: 24 bytes, big-endian, the primaries in
/// G, B, R order then the white point, in 0.00002 units, then the max and min luminance in 0.0001 nits. P3-D65 at 1000
/// nits, 0.0001 nits black.
fn mastering_display() -> [u8; 24] {
    let xy: [u16; 8] = [13250, 34500, 7500, 3000, 34000, 16000, 15635, 16450];
    let mut out = [0u8; 24];
    let peak = u32::try_from(crate::rounded_count(f64::from(PEAK_NITS) * 10_000.0)).unwrap_or(u32::MAX);
    let bytes = xy.into_iter().flat_map(u16::to_be_bytes).chain(peak.to_be_bytes()).chain(1u32.to_be_bytes());
    for (slot, byte) in out.iter_mut().zip(bytes) {
        *slot = byte;
    }
    out
}

/// Whether `(w, h)` is a valid 4:2:0 HEVC frame size within edge and pixel caps.
pub(crate) fn valid_dimensions(w: u32, h: u32) -> bool {
    usize::try_from(w)
        .ok()
        .zip(usize::try_from(h).ok())
        .is_some_and(|(wu, hu)| crate::hdr::valid_dimensions(wu, hu))
}

/// The integer CoreMedia timescale (`round(fps * 1000)`) for a finite positive frame rate.
pub(crate) fn frame_timescale(fps: f32) -> Option<i32> {
    if !fps.is_finite() || fps <= 0.0 {
        return None;
    }
    let scale = i32::try_from(crate::rounded_count(f64::from(fps) * 1000.0)).ok()?;
    (scale > 0).then_some(scale)
}

impl Encoder {
    /// A hardware HEVC Main 10 session for `w x h` frames at `fps`, writing the host path `path` (nothing may be there:
    /// the caller supplies a fresh staging directory), with `sound` (interleaved stereo at its rate) as the ALAC track, or no audio
    /// track. `clock` times and waits out the writer's stalls.
    pub fn new(
        dev: &Dev,
        path: &str,
        (w, h): (u32, u32),
        fps: f32,
        sound: Option<(u32, Vec<[f32; 2]>)>,
        clock: Clock,
    ) -> Result<Self, EncodeError> {
        if !valid_dimensions(w, h) {
            return Err(EncodeError::InvalidDimensions { w, h });
        }
        let scale = frame_timescale(fps).ok_or(EncodeError::InvalidFrameRate { fps })?;
        let width = i32::try_from(w).map_err(|why| EncodeError::IntegerRange { field: "encoder width", why })?;
        let height = i32::try_from(h).map_err(|why| EncodeError::IntegerRange { field: "encoder height", why })?;
        let audio = match sound {
            None => None,
            Some((rate, frames)) => Some(Audio { rate, frames, at: 0, format: lpcm(rate)?, input: None }),
        };
        // SAFETY: CoreVideo and VideoToolbox string constants, alive for the process.
        let session = unsafe {
            let spec = CFDictionary::<CFString, CFType>::from_slices(
                &[kVTVideoEncoderSpecification_RequireHardwareAcceleratedVideoEncoder],
                &[CFBoolean::new(true)],
            );
            let (fmt, cw, ch) = (
                CFNumber::new_i32(i32::from_ne_bytes(kCVPixelFormatType_420YpCbCr10BiPlanarVideoRange.to_ne_bytes())),
                CFNumber::new_i32(width),
                CFNumber::new_i32(height),
            );
            let surface = CFDictionary::<CFString, CFType>::empty();
            let attrs = CFDictionary::<CFString, CFType>::from_slices(
                &[
                    kCVPixelBufferPixelFormatTypeKey,
                    kCVPixelBufferWidthKey,
                    kCVPixelBufferHeightKey,
                    kCVPixelBufferIOSurfacePropertiesKey,
                    kCVPixelBufferMetalCompatibilityKey,
                ],
                &[&fmt, &cw, &ch, &surface, CFBoolean::new(true)],
            );
            (spec, attrs)
        };
        let (tx, rx) = std::sync::mpsc::channel::<Encoded>();
        let mut out: *mut VTCompressionSession = core::ptr::null_mut();
        // SAFETY: the dictionaries hold the key types VideoToolbox documents (CFBoolean, CFNumber, CFDictionary).
        // No session callback or context is installed because encode uses per-frame blocks. The dimensions fit
        // signed 32-bit fields and the out pointer receives a nullable Create result.
        let r = unsafe {
            VTCompressionSession::create(
                None,
                width,
                height,
                kCMVideoCodecType_HEVC,
                Some(session.0.as_opaque()),
                Some(session.1.as_opaque()),
                None,
                None,
                core::ptr::null_mut(),
                NonNull::from(&mut out),
            )
        };
        let session = NonNull::new(out).map(|s| {
            // SAFETY: adopt VTCompressionSessionCreate's non-null +1 for invalidation and release.
            Session(unsafe { CFRetained::from_raw(s) })
        });
        let session = session.filter(|_| r == 0).ok_or(EncodeError::NoHardwareEncoder { w, h, status: r })?;
        let mut cache_out: *mut CVMetalTextureCache = core::ptr::null_mut();
        // SAFETY: a live device, no attributes, and a valid place for the result (+1, Create rule).
        let r = unsafe { CVMetalTextureCache::create(None, None, dev, None, NonNull::from(&mut cache_out)) };
        let cache = NonNull::new(cache_out).map(|c| {
            // SAFETY: adopt CVMetalTextureCacheCreate's non-null +1 before handling status.
            unsafe { CFRetained::from_raw(c) }
        });
        let cache = cache.filter(|_| r == kCVReturnSuccess).ok_or(EncodeError::NoTextureCache { cv: r })?;
        Self::configure(&session.0, fps)?;
        // SAFETY: the session is live and configured.
        status(Call::PrepareToEncode, unsafe { session.0.prepare_to_encode_frames() })?;
        // SAFETY: the session is live; the pool it gives is retained (Get rule, the binding retains).
        let pool = unsafe { session.0.pixel_buffer_pool() }.ok_or(EncodeError::NoPool)?;
        let url = NSURL::fileURLWithPath(&NSString::from_str(path));
        // SAFETY: AVFoundation's constant for the mp4 file type (present on every macOS it supports), and its
        // documented constructor with a file URL.
        let writer = unsafe {
            let mp4 = AVFileTypeMPEG4.ok_or(EncodeError::NoMp4Type)?;
            let writer = AVAssetWriter::assetWriterWithURL_fileType_error(&url, mp4).map_err(EncodeError::Writer)?;
            // The moov atom first (ffmpeg's +faststart): playable while it downloads.
            writer.setShouldOptimizeForNetworkUse(true);
            writer
        };
        Ok(Self {
            session,
            pool,
            cache,
            tx,
            rx,
            writer,
            video: None,
            audio,
            pending: VecDeque::new(),
            w: usize::try_from(w).map_err(|why| EncodeError::IntegerRange { field: "texture width", why })?,
            h: usize::try_from(h).map_err(|why| EncodeError::IntegerRange { field: "texture height", why })?,
            tick: 1000,
            timescale: scale,
            last_frame: None,
            sent: 0,
            received: 0,
            video_end: 0.0,
            clock,
        })
    }

    /// Every property, each checked: one VideoToolbox refuses is an error naming it.
    fn configure(s: &VTCompressionSession, fps: f32) -> Result<(), EncodeError> {
        let set = |property: Property, key: &CFString, value: &CFType| {
            // SAFETY: a live session, and each value is the CF type its key documents.
            let r = unsafe { VTSessionSetProperty(s, key, Some(value)) };
            status(Call::Set(property), r)
        };
        let gop = i32::try_from(crate::rounded_count(f64::from(fps) / 2.0).max(1))
            .map_err(|why| EncodeError::IntegerRange { field: "key frame interval", why })?;
        let mastering = CFData::from_bytes(&mastering_display());
        // SAFETY: VideoToolbox and CoreVideo string constants, alive for the process.
        unsafe {
            set(Property::ProfileLevel, kVTCompressionPropertyKey_ProfileLevel, kVTProfileLevel_HEVC_Main10_AutoLevel)?;
            set(Property::Quality, kVTCompressionPropertyKey_Quality, &CFNumber::new_f64(QUALITY))?;
            set(Property::RealTime, kVTCompressionPropertyKey_RealTime, CFBoolean::new(false))?;
            set(Property::PrioritizeSpeed, kVTCompressionPropertyKey_PrioritizeEncodingSpeedOverQuality, CFBoolean::new(false))?;
            set(Property::AllowFrameReordering, kVTCompressionPropertyKey_AllowFrameReordering, CFBoolean::new(true))?;
            set(Property::MaxKeyFrameInterval { gop }, kVTCompressionPropertyKey_MaxKeyFrameInterval, &CFNumber::new_i32(gop))?;
            set(Property::MaxKeyFrameIntervalDuration, kVTCompressionPropertyKey_MaxKeyFrameIntervalDuration, &CFNumber::new_f64(0.5))?;
            set(
                Property::ExpectedFrameRate { fps },
                kVTCompressionPropertyKey_ExpectedFrameRate,
                &CFNumber::new_f64(f64::from(fps)),
            )?;
            set(
                Property::SpatialAdaptiveQp,
                kVTCompressionPropertyKey_SpatialAdaptiveQPLevel,
                &CFNumber::new_i32(kVTQPModulationLevel_Default),
            )?;
            set(Property::ColorPrimaries, kVTCompressionPropertyKey_ColorPrimaries, kCVImageBufferColorPrimaries_ITU_R_2020)?;
            set(
                Property::TransferFunction,
                kVTCompressionPropertyKey_TransferFunction,
                kCVImageBufferTransferFunction_SMPTE_ST_2084_PQ,
            )?;
            set(Property::YCbCrMatrix, kVTCompressionPropertyKey_YCbCrMatrix, kCVImageBufferYCbCrMatrix_ITU_R_2020)?;
            set(Property::MasteringDisplay, kVTCompressionPropertyKey_MasteringDisplayColorVolume, &mastering)?;
            set(Property::HdrMetadataInsertion, kVTCompressionPropertyKey_HDRMetadataInsertionMode, kVTHDRMetadataInsertionMode_Auto)?;
        }
        Ok(())
    }

    /// The next frame's pixel buffer, tagged HDR10, with its planes mapped into Metal for the HDR pass to write.
    pub fn target(&mut self) -> Result<Target, EncodeError> {
        // CoreVideo asks for this periodically: it recycles textures no one holds.
        self.cache.flush(0);
        let mut out: *mut CVPixelBuffer = core::ptr::null_mut();
        // SAFETY: a live pool and a valid place for the buffer (+1, Create rule).
        let r = unsafe { CVPixelBufferPool::create_pixel_buffer(None, &self.pool, NonNull::from(&mut out)) };
        let buf = NonNull::new(out).map(|p| {
            // SAFETY: adopt CVPixelBufferPoolCreatePixelBuffer's non-null +1 before handling status.
            unsafe { CFRetained::from_raw(p) }
        });
        let buf = buf.filter(|_| r == kCVReturnSuccess)
            .ok_or(EncodeError::NoPixelBuffer { frame: self.sent, cv: r })?;
        // SAFETY: CoreVideo's documented attachment keys with their documented CFString values, on a live buffer.
        unsafe {
            for (key, value) in [
                (kCVImageBufferColorPrimariesKey, kCVImageBufferColorPrimaries_ITU_R_2020),
                (kCVImageBufferTransferFunctionKey, kCVImageBufferTransferFunction_SMPTE_ST_2084_PQ),
                (kCVImageBufferYCbCrMatrixKey, kCVImageBufferYCbCrMatrix_ITU_R_2020),
                (kCVImageBufferChromaLocationTopFieldKey, kCVImageBufferChromaLocation_Left),
                (kCVImageBufferChromaLocationBottomFieldKey, kCVImageBufferChromaLocation_Left),
            ] {
                buf.set_attachment(key, value, CVAttachmentMode::ShouldPropagate);
            }
        }
        let flags = (MTLTextureUsage::ShaderRead | MTLTextureUsage::ShaderWrite).bits();
        let usage = i64::try_from(flags).map_err(|why| EncodeError::IntegerRange { field: "Metal texture usage", why })?;
        let usage = CFNumber::new_i64(usage);
        // SAFETY: a CoreVideo string constant, alive for the process.
        let attrs = CFDictionary::<CFString, CFType>::from_slices(&[unsafe { kCVMetalTextureUsage }], &[&usage]);
        let (w, h) = (self.w, self.h);
        let format = CVPixelBufferGetPixelFormatType(&buf);
        let planes = CVPixelBufferGetPlaneCount(&buf);
        if format != kCVPixelFormatType_420YpCbCr10BiPlanarVideoRange || planes != 2 {
            return Err(EncodeError::InvalidPixelBuffer { format, planes });
        }
        let map = |plane: usize, format: MTLPixelFormat, pw: usize, ph: usize| -> Result<(CFRetained<CVMetalTexture>, Tex), EncodeError> {
            let mut out: *mut CVMetalTexture = core::ptr::null_mut();
            // GPU-only access needs no CPU base-address lock. Check the actual pool layout
            // before requesting a view, including the byte extent of the padded rows.
            let w = CVPixelBufferGetWidthOfPlane(&buf, plane);
            let h = CVPixelBufferGetHeightOfPlane(&buf, plane);
            let stride = CVPixelBufferGetBytesPerRowOfPlane(&buf, plane);
            let texel = if plane == 0 { 2 } else { 4 };
            if (w, h) != (pw, ph) || stride % texel != 0 || stride / texel < pw
                || stride.checked_mul(ph).map_or(true, |n| isize::try_from(n).is_err())
            {
                return Err(EncodeError::InvalidPlane { plane, w, h, stride, expected: (pw, ph) });
            }
            // SAFETY: a live cache and checked x420 plane (16-bit luma or 2x16-bit CbCr); the
            // attributes hold kCVMetalTextureUsage as a CFNumber; `out` is a valid place for the +1 result.
            let r = unsafe {
                CVMetalTextureCache::create_texture_from_image(
                    None,
                    &self.cache,
                    &buf,
                    Some(attrs.as_opaque()),
                    format,
                    pw,
                    ph,
                    plane,
                    NonNull::from(&mut out),
                )
            };
            let cv = NonNull::new(out).map(|p| {
                // SAFETY: adopt CVMetalTextureCacheCreateTextureFromImage's non-null +1 before handling status.
                unsafe { CFRetained::from_raw(p) }
            });
            let cv = cv.filter(|_| r == kCVReturnSuccess)
                .ok_or(EncodeError::MapPlane { plane, w: pw, h: ph, format, cv: r })?;
            let tex = CVMetalTextureGetTexture(&cv).ok_or(EncodeError::NoPlaneTexture { plane })?;
            Ok((cv, tex))
        };
        let (cv_luma, luma) = map(0, MTLPixelFormat::R16Unorm, w, h)?;
        let (cv_chroma, chroma) = map(1, MTLPixelFormat::RG16Unorm, w / 2, h / 2)?;
        Ok(Target { buf, luma, chroma, _cv: [cv_luma, cv_chroma] })
    }

    /// Hand frame `i` (its planes written, the GPU done with them) to the encoder, and append what has come back.
    pub fn encode(&mut self, cx: &Cx, target: Target, i: u32) -> Result<(), EncodeError> {
        let Target { buf, luma, chroma, _cv } = target;
        // The Metal views go first: only the pixel buffer travels on.
        drop((luma, chroma, _cv));
        if let Some(last) = self.last_frame.filter(|&last| i <= last) {
            return Err(EncodeError::FrameOrder { frame: i, last });
        }
        if self.sent == u32::MAX {
            return Err(EncodeError::FrameLimit { frame: i, sent: self.sent });
        }
        let actual = (objc2_core_video::CVPixelBufferGetWidth(&buf), objc2_core_video::CVPixelBufferGetHeight(&buf));
        let expected = (self.w, self.h);
        if actual != expected {
            return Err(EncodeError::TargetSize { frame: i, actual, expected });
        }
        let tick = i64::from(self.tick);
        // SAFETY: new checks the positive timescale and fixes tick at 1000, so even
        // the last u32 frame timestamp fits i64.
        let (pts, dur) = unsafe { (CMTime::new(i64::from(i) * tick, self.timescale), CMTime::new(tick, self.timescale)) };
        let tx = self.tx.clone();
        let frame = usize::try_from(i).map_err(|why| EncodeError::IntegerRange { field: "frame index", why })?;
        let handler = RcBlock::new(move |status: i32, flags: VTEncodeInfoFlags, sample: *mut CMSampleBuffer| {
            callback(|| {
                let msg = if status != 0 {
                    Err(Lost::Failed { frame, status })
                } else if flags.contains(VTEncodeInfoFlags::FrameDropped) {
                    Err(Lost::Dropped { frame })
                } else {
                    match NonNull::new(sample) {
                        // SAFETY: VT lends the completed non-null sample for this invocation.
                        // Retain before sending so the writer owns an independent +1.
                        Some(s) => Ok(Sample(unsafe { CFRetained::retain(s) })),
                        None => Err(Lost::NoSampleBuffer { frame }),
                    }
                };
                // If teardown closed the receiver the unsent sample drops here.
                let _ = tx.send(msg);
            });
        });
        // SAFETY: callback-free session, matching retained x420 buffer, positive duration
        // and increasing PTS. VT copies the escaping block for asynchronous work. Its
        // Sender and frame number are owned, with no pointers into the Encoder.
        let r = unsafe {
            VTCompressionSessionEncodeFrameWithOutputHandler(
                &self.session.0, &buf, pts, dur, None, core::ptr::null_mut(), RcBlock::as_ptr(&handler),
            )
        };
        status(Call::EncodeFrame { frame: i }, r)?;
        self.last_frame = Some(i);
        self.sent += 1;
        // A bound on the pool buffers held: wait for the encoder once too many frames are in it.
        while self.sent - self.received > u32::from(IN_FLIGHT) {
            match self.rx.recv_timeout(WAIT) {
                Ok(m) => self.take(m)?,
                Err(RecvTimeoutError::Timeout) => {
                    return Err(EncodeError::EncoderSilent { frame: i, in_flight: self.sent - self.received });
                }
                Err(RecvTimeoutError::Disconnected) => return Err(EncodeError::ChannelClosed),
            }
        }
        self.pump(cx, false)
    }

    fn take(&mut self, m: Encoded) -> Result<(), EncodeError> {
        let sample = m.map_err(EncodeError::Lost)?;
        // Keep received <= sent even if VT delivers an extra callback. Both
        // the increment here and the in-flight subtraction rely on this bound.
        if self.received >= self.sent {
            return Err(EncodeError::CountMismatch { sent: self.sent, received: u64::from(self.received) + 1 });
        }
        self.pending.push_back(sample);
        self.received += 1;
        Ok(())
    }

    /// The inputs and the writer, made on the first compressed sample (its format description is the passthrough hint).
    fn start(&mut self) -> Result<(), EncodeError> {
        let Some(first) = self.pending.front() else { return Ok(()) };
        // SAFETY: a live sample buffer; the format description it gives is retained.
        let hint = unsafe { first.0.format_description() }.ok_or(EncodeError::NoFormatHint)?;
        // SAFETY: AVFoundation's media type constants (present on every macOS it supports); its documented constructors
        // and setters with live arguments; every input is checked with canAddInput (adding one it refuses throws) and the
        // audio settings with canApplyOutputSettings (the same).
        unsafe {
            let video_type = AVMediaTypeVideo.ok_or(EncodeError::NoVideoType)?;
            let video = AVAssetWriterInput::assetWriterInputWithMediaType_outputSettings_sourceFormatHint(video_type, None, Some(&hint));
            video.setExpectsMediaDataInRealTime(false);
            if !self.writer.canAddInput(&video) {
                return Err(EncodeError::CannotAddVideo);
            }
            self.writer.addInput(&video);
            self.video = Some(video);
            if let Some(a) = &mut self.audio {
                let audio_type = AVMediaTypeAudio.ok_or(EncodeError::NoAudioType)?;
                let key = |k: Option<&'static NSString>, name: &'static str| k.ok_or(EncodeError::NoAudioKey { name });
                let keys = [
                    key(AVFormatIDKey, "AVFormatIDKey")?,
                    key(AVSampleRateKey, "AVSampleRateKey")?,
                    key(AVNumberOfChannelsKey, "AVNumberOfChannelsKey")?,
                    key(AVEncoderBitDepthHintKey, "AVEncoderBitDepthHintKey")?,
                ];
                let [codec, rate, channels, bits] = [
                    NSNumber::numberWithUnsignedInt(kAudioFormatAppleLossless),
                    NSNumber::numberWithDouble(f64::from(a.rate)),
                    NSNumber::numberWithInt(2),
                    NSNumber::numberWithInt(AUDIO_BITS),
                ];
                let values: [&AnyObject; 4] = [&codec, &rate, &channels, &bits];
                let settings = NSDictionary::<NSString, AnyObject>::from_slices(&keys, &values);
                if !self.writer.canApplyOutputSettings_forMediaType(Some(&settings), audio_type) {
                    return Err(EncodeError::AlacRefused { rate: a.rate });
                }
                let input = AVAssetWriterInput::assetWriterInputWithMediaType_outputSettings(audio_type, Some(&settings));
                input.setExpectsMediaDataInRealTime(false);
                if !self.writer.canAddInput(&input) {
                    return Err(EncodeError::CannotAddAudio);
                }
                self.writer.addInput(&input);
                a.input = Some(input);
            }
            if !self.writer.startWriting() {
                return Err(EncodeError::StartWriting(self.writer.error()));
            }
            self.writer.startSessionAtSourceTime(CMTime::new(0, self.timescale));
        }
        Ok(())
    }

    /// Append what can be: compressed frames as they come, audio up to [`AUDIO_LEAD`] past them (all of it once the
    /// video is done). Apply backpressure at [`IN_FLIGHT`] queued samples even before the final drain. Otherwise
    /// a stalled writer can retain the entire movie while the encoder keeps returning frames.
    fn pump(&mut self, cx: &Cx, final_drain: bool) -> Result<(), EncodeError> {
        while let Ok(m) = self.rx.try_recv() {
            self.take(m)?;
        }
        if self.video.is_none() {
            if self.pending.is_empty() {
                return if final_drain { Err(EncodeError::NoFrames) } else { Ok(()) };
            }
            self.start()?;
        }
        let mut stalled = self.clock.now();
        loop {
            let mut moved = false;
            while !self.pending.is_empty() {
                let video = self.video.as_ref().ok_or(EncodeError::NoVideoInput)?;
                // SAFETY: the input belongs to the writer started above.
                if !unsafe { video.isReadyForMoreMediaData() } {
                    break;
                }
                let Some(s) = self.pending.pop_front() else { break };
                // SAFETY: a live sample buffer in decode order.
                let pts = unsafe { s.0.presentation_time_stamp() };
                // SAFETY: CMTimeGetSeconds accepts the by-value CMSampleBuffer timestamp,
                // returning NaN or infinity for nonnumeric times. Reject those before append.
                let seconds = unsafe { pts.seconds() };
                if !seconds.is_finite() || seconds < 0.0 {
                    return Err(EncodeError::InvalidTimestamp);
                }
                // SAFETY: the input is ready and the sample is retained through the append.
                if !unsafe { video.appendSampleBuffer(&s.0) } {
                    // SAFETY: AVAssetWriter's error getter.
                    return Err(EncodeError::VideoAppend(unsafe { self.writer.error() }));
                }
                let end = seconds + f64::from(self.tick) / f64::from(self.timescale);
                self.video_end = self.video_end.max(end);
                moved = true;
            }
            // Finish each input independently. AVAssetWriter can withhold readiness
            // on one track while waiting for the other track's next sample.
            let video_done = final_drain && self.pending.is_empty();
            if video_done {
                if let Some(video) = self.video.take() {
                    // SAFETY: the writer started, all callbacks returned and every sample was appended.
                    unsafe { video.markAsFinished() };
                    moved = true;
                }
            }
            if let Some(a) = &mut self.audio {
                let input = a.input.as_ref().ok_or(EncodeError::NoAudioInput)?;
                let limit = if video_done { f64::INFINITY } else { self.video_end + AUDIO_LEAD };
                while a.at < a.frames.len() {
                    let at = i64::try_from(a.at).map_err(|why| EncodeError::IntegerRange { field: "audio offset", why })?;
                    let rate = i32::try_from(a.rate).map_err(|why| EncodeError::IntegerRange { field: "audio rate", why })?;
                    // SAFETY: lpcm verified a positive rate and the offset fits CMTimeValue.
                    let pts = unsafe { CMTime::new(at, rate) };
                    // SAFETY: a numeric CMTime and a live writer input.
                    let at_s = unsafe { pts.seconds() };
                    if at_s >= limit || !unsafe { input.isReadyForMoreMediaData() } {
                        break;
                    }
                    let end = a.at.saturating_add(AUDIO_CHUNK).min(a.frames.len());
                    let frames = a.frames.get(a.at..end).ok_or(EncodeError::EmptyAudioChunk { at: a.at })?;
                    let s = chunk(&a.format, pts, a.at, frames)?;
                    // SAFETY: a live LPCM sample buffer in the format the input's settings encode from.
                    if !unsafe { input.appendSampleBuffer(&s) } {
                        // SAFETY: AVAssetWriter's error getter.
                        return Err(EncodeError::AudioAppend { at_s, why: unsafe { self.writer.error() } });
                    }
                    a.at = end;
                    moved = true;
                }
                if a.at == a.frames.len() {
                    // SAFETY: the writer started and there are no more samples for this input.
                    unsafe { input.markAsFinished() };
                    self.audio = None;
                    moved = true;
                }
            }
            let audio_left = self.audio.is_some();
            if !final_drain && self.pending.len() < usize::from(IN_FLIGHT) {
                return Ok(());
            }
            if video_done && !audio_left {
                return Ok(());
            }
            if moved {
                stalled = self.clock.now();
            } else if self.clock.elapsed(stalled).is_some_and(|d| d > WAIT) {
                // SAFETY: AVAssetWriter's error getter.
                let why = unsafe { self.writer.error() };
                return Err(EncodeError::WriterStalled { pending: self.pending.len(), audio_left, why });
            } else {
                // The writer flips readiness from its own queue: look again shortly.
                self.clock.sleep(cx, Duration::from_millis(1)).map_err(EncodeError::Sleep)?;
            }
        }
    }

    /// Complete every frame, append the rest, and finish the file.
    pub fn finish(mut self, cx: &Cx) -> Result<(), EncodeError> {
        // SAFETY: a live session; kCMTimeInvalid (a constant) completes every pending frame before returning.
        status(Call::CompleteFrames, unsafe { self.session.0.complete_frames(kCMTimeInvalid) })?;
        while let Ok(m) = self.rx.try_recv() {
            self.take(m)?;
        }
        if self.received != self.sent {
            return Err(EncodeError::CountMismatch { sent: self.sent, received: u64::from(self.received) });
        }
        self.pump(cx, true)?;
        let (tx, rx) = std::sync::mpsc::channel::<()>();
        let handler = RcBlock::new(move || callback(|| {
            let _ = tx.send(());
        }));
        // SAFETY: the final drain finished both inputs. The completion handler owns a Sender and can run on any queue.
        unsafe {
            self.writer.finishWritingWithCompletionHandler(&handler);
        }
        // Release our sender so dropping the writer's copy without calling it disconnects the channel.
        drop(handler);
        rx.recv_timeout(WAIT).map_err(EncodeError::FinishWait)?;
        // SAFETY: AVAssetWriter's status and error getters.
        let (st, err) = unsafe { (self.writer.status(), self.writer.error()) };
        if st != AVAssetWriterStatus::Completed {
            return Err(EncodeError::FinishFailed { status: st.0, why: err });
        }
        Ok(())
    }
}

impl Drop for Encoder {
    fn drop(&mut self) {
        // SAFETY: only this owner appends, and cancellation is confined to a live writing session.
        unsafe {
            if self.writer.status() == AVAssetWriterStatus::Writing {
                self.writer.cancelWriting();
            }
        }
    }
}

/// An LPCM format: interleaved stereo float32 at `rate`.
fn lpcm(rate: u32) -> Result<CFRetained<CMFormatDescription>, EncodeError> {
    if rate == 0 || i32::try_from(rate).is_err() {
        return Err(EncodeError::InvalidAudioRate { rate });
    }
    let asbd = AudioStreamBasicDescription {
        mSampleRate: f64::from(rate),
        mFormatID: kAudioFormatLinearPCM,
        mFormatFlags: kAudioFormatFlagIsFloat | kAudioFormatFlagIsPacked,
        mBytesPerPacket: 8,
        mFramesPerPacket: 1,
        mBytesPerFrame: 8,
        mChannelsPerFrame: 2,
        mBitsPerChannel: 32,
        mReserved: 0,
    };
    let mut out: *const CMFormatDescription = core::ptr::null();
    // SAFETY: a valid ASBD (copied by the call), no channel layout, magic cookie or extensions, and a valid place for the
    // +1 result.
    let r = unsafe {
        CMAudioFormatDescriptionCreate(None, NonNull::from(&asbd), 0, core::ptr::null(), 0, core::ptr::null(), None, NonNull::from(&mut out))
    };
    let d = NonNull::new(out.cast_mut()).map(|p| {
        // SAFETY: the nullable CoreMedia Create output transfers one retain when present.
        unsafe { CFRetained::from_raw(p) }
    });
    status(Call::AudioFormat { rate }, r)?;
    d.ok_or(EncodeError::NoAudioFormat)
}

/// One sample buffer of the soundtrack: `frames` from frame `at`, copied into a block buffer.
fn chunk(format: &CMFormatDescription, pts: CMTime, at: usize, frames: &[[f32; 2]]) -> Result<CFRetained<CMSampleBuffer>, EncodeError> {
    if frames.is_empty() {
        return Err(EncodeError::EmptyAudioChunk { at });
    }
    let count = isize::try_from(frames.len()).map_err(|why| EncodeError::IntegerRange { field: "audio sample count", why })?;
    let bytes = core::mem::size_of_val(frames);
    let mut block: *mut CMBlockBuffer = core::ptr::null_mut();
    // SAFETY: a block buffer CoreMedia allocates now (null memory block, the default allocator), `bytes` long; `block`
    // is a valid place for the +1 result.
    let r = unsafe {
        CMBlockBuffer::create_with_memory_block(
            None,
            core::ptr::null_mut(),
            bytes,
            None,
            core::ptr::null(),
            0,
            bytes,
            kCMBlockBufferAssureMemoryNowFlag,
            NonNull::from(&mut block),
        )
    };
    let block = NonNull::new(block).map(|p| {
        // SAFETY: the nullable CoreMedia Create output transfers one retain when present.
        unsafe { CFRetained::from_raw(p) }
    });
    status(Call::BlockBufferCreate, r)?;
    let block = block.ok_or(EncodeError::NoBlockBuffer)?;
    // SAFETY: `frames` is `bytes` long and the block holds `bytes` from offset 0.
    status(Call::BlockBufferReplace, unsafe { CMBlockBuffer::replace_data_bytes(NonNull::from(frames).cast(), &block, 0, bytes) })?;
    let mut out: *mut CMSampleBuffer = core::ptr::null_mut();
    // SAFETY: pump takes at most AUDIO_CHUNK stereo frames from one Vec, so the packet
    // count fits isize and its starting index fits i64. lpcm checked rate fits a positive
    // i32. The copied block contains only fixed-size packets and out receives the +1.
    let r = unsafe {
        CMAudioSampleBufferCreateReadyWithPacketDescriptions(
            None,
            &block,
            format,
            count,
            pts,
            core::ptr::null(),
            NonNull::from(&mut out),
        )
    };
    let s = NonNull::new(out).map(|p| {
        // SAFETY: the nullable CoreMedia Create output transfers one retain when present.
        unsafe { CFRetained::from_raw(p) }
    });
    status(Call::AudioSampleBuffer { at }, r)?;
    s.ok_or(EncodeError::NoAudioSample)
}
