//! The app's sound: a short cue when work ends, with optional music and rain, mixed live to the default output.
//!
//! - **Cues** are the scene's (scene/widgets/sound.flecs, `hn.sound.cue`): each a few `Sound`s in the voices
//!   harness-native-blaze synthesises, rendered once on a thread of their own through its room.
//! - **Music** is the band's ([`crate::music`]): composed and synthesised live in the callback, in the mood the scene
//!   names (`hn.sound.mood`: calm, flow, drive, battle). [`scene`], called each frame, picks the mood from what the
//!   agents are doing and how many are at it; the band glides there.
//! - **Rain** ([`music::Rain`]) is opt-in, and plays quieter under the optional music.
//! - [`start`] opens the output (an AudioQueue: AudioToolbox's, linked here, no crate). With nothing sounding for a few
//!   seconds the queue pauses, and the output device rests.
//!
//! Nothing here runs unless [`start`] did: an offscreen shot and the tests make no sound.
use crate::music::{self, Band, Rain};
use harness_native_blaze::sound::{Note, soundtrack};
use harness_native_flecs::prelude::*;
use core::ffi::c_void;
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicPtr, AtomicU8, AtomicU64, AtomicUsize, Ordering};
use std::collections::HashMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, Mutex, OnceLock, TryLockError};

mod completion;
pub use completion::Tracker as CompletionTracker;

/// The numbers in `s`, a list in words (`"0 2 4 7 9"`), as `what` of `at`.
fn numbers<T: core::str::FromStr>(s: &ScriptString, what: &str, at: &str) -> Result<Vec<T>, String>
where
    T::Err: core::fmt::Display,
{
    s.as_str().split_whitespace().map(str::parse::<T>).collect::<Result<Vec<_>, _>>().map_err(|e| format!("{at}: {what} {:?}: {e}", s.as_str()))
}

/// An instrument of `hn.sound.inst`, as the scene writes it ([`music::Instrument`]): `partials` is pairs in words, each
/// a ratio to the note's pitch and a level (`"1 1  2 0.4  3 0.2"`).
#[derive(Component, Clone, Debug, Default, PartialEq)]
pub struct Instrument {
    pub partials: ScriptString,
    pub attack: f32,
    pub decay: f32,
    pub hold: bool,
    pub damp: f32,
    pub fm: f32,
    pub fm_ratio: f32,
    pub fm_decay: f32,
    pub drop: f32,
    pub drop_rate: f32,
    pub noise: f32,
    pub noise_decay: f32,
    pub room: f32,
}

impl Instrument {
    /// # Errors
    /// Partials that are not pairs of numbers, or no decay: named as `at`'s.
    pub fn read(&self, at: &str) -> Result<music::Instrument, String> {
        let flat: Vec<f32> = numbers(&self.partials, "Instrument partials", at)?;
        if flat.len() % 2 != 0 || self.decay <= 0.0 {
            return Err(format!("{at}: an Instrument needs partials as pairs (a ratio and a level each) and a decay over 0"));
        }
        Ok(music::Instrument {
            partials: flat.iter().step_by(2).zip(flat.iter().skip(1).step_by(2)).map(|(&ratio, &level)| (ratio, level)).collect(),
            attack: self.attack,
            decay: self.decay,
            hold: self.hold,
            damp: self.damp,
            fm: self.fm,
            fm_ratio: self.fm_ratio,
            fm_decay: self.fm_decay,
            drop: self.drop,
            drop_rate: self.drop_rate,
            noise: self.noise,
            noise_decay: self.noise_decay,
            room: self.room,
        })
    }
}

/// A place the rain falls (`hn.sound.ambient.*`), as the scene writes it ([`music::RainSource`]); its level is its
/// `Gain`.
#[derive(Component, Clone, Copy, Debug, Default, PartialEq)]
pub struct RainOn {
    pub azimuth: f32,
    pub elevation: f32,
    pub distance: f32,
    pub hiss: f32,
    pub rate: f32,
    pub low: f32,
    pub high: f32,
    pub ring: f32,
    pub bend: f32,
}

/// A part of `hn.sound.part`, as the scene writes it ([`music::Part`]): `role` is chord, root, arp, motif, sparkle or
/// hit; `steps` the steps of the bar it plays on, in words (`"0 8"`). Its instrument is the `Instrument` on the same
/// entity (a part prefab inherits an instrument prefab) and its level its `Gain`.
#[derive(Component, Clone, Debug, Default, PartialEq)]
pub struct Part {
    pub role: ScriptString,
    pub steps: ScriptString,
    pub octave: i32,
    pub pan: f32,
    pub chance: f32,
    pub beats: f32,
    pub hz: f32,
}

impl Part {
    /// The part named `name`, playing `instrument` at `level`.
    ///
    /// # Errors
    /// A role that is none of them, steps that are not 0 to 15: named as `at`'s.
    pub fn read(&self, name: String, instrument: music::Instrument, level: f32, at: &str) -> Result<music::Part, String> {
        let role = music::Role::named(self.role.as_str()).ok_or_else(|| format!("{at}: Part role {:?} is not chord, root, arp, motif, sparkle or hit", self.role.as_str()))?;
        let steps: Vec<u8> = numbers(&self.steps, "Part steps", at)?;
        if steps.iter().any(|s| *s > 15) {
            return Err(format!("{at}: Part steps {:?}: a bar's steps are 0 to 15", self.steps.as_str()));
        }
        Ok(music::Part { name, instrument: Arc::new(instrument), role, steps, octave: self.octave, level, pan: self.pan, chance: self.chance, beats: self.beats, hz: self.hz })
    }
}

/// A song of `hn.sound.song`, as the scene writes it ([`music::Song`]): `key` is semitones from `hn.sound.key`,
/// `tempo` its pace against the mood's (1: the mood's own), `bars` how long it plays; `scale`, `night`, `chords` and
/// `bridge` are lists in words. Its own parts are its children.
#[derive(Component, Clone, Debug, Default, PartialEq)]
pub struct Song {
    pub key: i32,
    pub tempo: f32,
    pub bars: i32,
    pub scale: ScriptString,
    pub night: ScriptString,
    pub chords: ScriptString,
    pub bridge: ScriptString,
}

impl Song {
    /// The song named `name` as the band plays it, with its own `parts`.
    ///
    /// # Errors
    /// A list that is not numbers, an empty scale or no chords, a tempo or bars not over 0: named as `at`'s.
    pub fn read(&self, name: String, parts: Vec<music::Part>, at: &str) -> Result<music::Song, String> {
        let (scale, night, chords, bridge) = (numbers(&self.scale, "Song scale", at)?, numbers(&self.night, "Song night", at)?, numbers(&self.chords, "Song chords", at)?, numbers(&self.bridge, "Song bridge", at)?);
        if scale.is_empty() || chords.is_empty() || self.tempo <= 0.0 || self.bars <= 0 {
            return Err(format!("{at}: a Song needs a tempo and bars over 0, a scale and chords"));
        }
        let bars = u32::try_from(self.bars).map_err(|e| format!("{at}: Song bars: {e}"))?;
        Ok(music::Song { name, transpose: self.key, tempo: self.tempo, bars, scale, night, chords, bridge, parts })
    }
}

/// A mood of `hn.sound.mood`, as the scene writes it ([`music::Mood`]): `scale`, `night` and `chords` are lists in
/// words, all empty for a mood that plays in the song's. Its parts are its children.
#[derive(Component, Clone, Debug, Default, PartialEq)]
pub struct Mood {
    pub tempo: f32,
    pub scale: ScriptString,
    pub night: ScriptString,
    pub chords: ScriptString,
}

impl Mood {
    /// The mood as the band plays it, with `parts`.
    ///
    /// # Errors
    /// A list that is not numbers, a scale without chords or chords without a scale, a tempo not over 0: named as
    /// `at`'s.
    pub fn read(&self, parts: Vec<music::Part>, at: &str) -> Result<music::Mood, String> {
        let (scale, night, chords) = (numbers(&self.scale, "Mood scale", at)?, numbers(&self.night, "Mood night", at)?, numbers(&self.chords, "Mood chords", at)?);
        if scale.is_empty() != chords.is_empty() || self.tempo <= 0.0 {
            return Err(format!("{at}: a Mood needs a tempo over 0, and a scale and chords together or neither (the song's)"));
        }
        Ok(music::Mood { tempo: self.tempo, scale, night, chords, parts })
    }
}

/// Frames a buffer of the queue holds (about 21 ms).
const FRAMES: usize = 1024;
type QueueFrames = [[f32; 2]; FRAMES];
const BUFFER_BYTES: usize = core::mem::size_of::<QueueFrames>();
/// Seconds of nothing sounding before the queue pauses.
const REST: u64 = 3;
/// Seconds the music plays on without [`scene`] saying so again (the window stopped drawing).
const HOLD: u64 = 20;
/// How much of the rain stays under the music.
const UNDER: f32 = 0.15;
/// The moods, calmest first: [`scene`] climbs them as more is going on.
const LADDER: [&str; 4] = ["calm", "flow", "drive", "battle"];
/// Maximum simultaneous overlapping cues in the RT mixer (fixed inline array: zero RT allocs).
const MAX_PLAYING: usize = 16;
/// Lock-free cue command ring capacity (power of two).
const CUE_RING_CAP: usize = 64;

type Buf = Arc<[[f32; 2]]>;

struct Playing {
    buf: Buf,
    at: usize,
}

#[inline]
fn cue_index(name: &str) -> Option<usize> {
    match name {
        "done" => Some(0),
        "fail" => Some(1),
        "emotion_negative" => Some(2),
        _ => None,
    }
}

/// Lock-free multi-producer / single-RT-consumer cue ring (`0` = empty, `1..=3` = `cue_index + 1`).
struct CueRing {
    slots: [AtomicU8; CUE_RING_CAP],
    write: AtomicUsize,
    read: AtomicUsize,
}

impl CueRing {
    const fn new() -> Self {
        Self {
            slots: [const { AtomicU8::new(0) }; CUE_RING_CAP],
            write: AtomicUsize::new(0),
            read: AtomicUsize::new(0),
        }
    }

    #[inline]
    fn push(&self, cue_idx: usize) {
        let Ok(tag) = u8::try_from(cue_idx.saturating_add(1)) else {
            return;
        };
        let pos = self.write.fetch_add(1, Ordering::AcqRel);
        if let Some(slot) = self.slots.get(pos & (CUE_RING_CAP - 1)) {
            slot.store(tag, Ordering::Release);
        }
    }

    /// Drains queued cues on the single RT audio thread (0 locks, 0 allocations, bounded `<= 64`).
    #[inline]
    fn drain_rt(&self, mut on_cue: impl FnMut(usize)) {
        let mut r = self.read.load(Ordering::Relaxed);
        let w = self.write.load(Ordering::Acquire);
        if w.wrapping_sub(r) > CUE_RING_CAP {
            r = w.wrapping_sub(CUE_RING_CAP);
        }
        while r != w {
            let Some(slot) = self.slots.get(r & (CUE_RING_CAP - 1)) else {
                break;
            };
            let tag = slot.swap(0, Ordering::AcqRel);
            if tag == 0 {
                // Producer reserved `r` and has not stored the tag yet; retry on next callback.
                break;
            }
            on_cue(usize::from(tag - 1));
            r = r.wrapping_add(1);
        }
        self.read.store(r, Ordering::Release);
    }
}

struct Mixer {
    level: f32,
    /// The music's level under the master.
    music: f32,
    /// Rain's level under the master when nothing else plays (0: none); under the music it is [`UNDER`] of it.
    ambient: f32,
    rain: Rain,
    /// Fixed inline active-cue slots so the RT callback executes zero heap allocations.
    playing: [Option<Playing>; MAX_PLAYING],
    band: Band,
    /// Whether it is night (mirrored from `SCENE_STATE`).
    night: bool,
    /// Last `SCENE_STATE` sequence number applied by the RT thread.
    last_scene_seq: u64,
    /// The frame the music goes back to `rest` at unless a mood is asked for again.
    until: u64,
    clock: u64,
    idle: u64,
}

impl Mixer {
    fn push_playing(&mut self, buf: Buf) {
        if let Some(slot) = self.playing.iter_mut().find(|s| s.is_none()) {
            *slot = Some(Playing { buf, at: 0 });
        } else {
            // All 16 cue slots active: replace the oldest (furthest advanced) cue without allocating.
            if let Some(oldest) = self.playing.iter_mut().max_by_key(|s| s.as_ref().map_or(0, |p| p.at)) {
                *oldest = Some(Playing { buf, at: 0 });
            }
        }
    }

    fn apply_rt_commands(&mut self) {
        CUE_RING.drain_rt(|idx| {
            if let Some(buf) = CUE_BUFS.get(idx).and_then(OnceLock::get) {
                self.push_playing(Arc::clone(buf));
            }
        });
        let packed = SCENE_STATE.load(Ordering::Acquire);
        let seq = packed >> 16;
        if seq != self.last_scene_seq {
            self.last_scene_seq = seq;
            if self.music > 0.0 {
                let [mood_tag, ..] = packed.to_le_bytes();
                let night = ((packed >> 8) & 1) != 0;
                self.night = night;
                let mood = if usize::from(mood_tag) < LADDER.len() {
                    MOOD_SLOTS.get().and_then(|s| s.get(usize::from(mood_tag))).and_then(Option::as_ref)
                } else {
                    None
                };
                match mood {
                    Some(mood) => {
                        self.band.set(Some(mood), night);
                        self.until = self.clock.saturating_add(HOLD * crate::whole(f64::from(music::SR)));
                    }
                    None => self.until = 0,
                }
            }
        }
    }

    fn render(&mut self, out: &mut QueueFrames) {
        if self.clock >= self.until {
            let rest = if self.music > 0.0 {
                MOOD_SLOTS.get().and_then(|s| s.get(LADDER.len())).and_then(Option::as_ref)
            } else {
                None
            };
            self.band.set(rest, self.night);
        }
        let mut band = [[0.0f32; 2]; FRAMES];
        self.band.render(&mut band);
        self.rain.set(self.ambient * self.level * if self.band.playing() { UNDER } else { 1.0 });
        self.rain.render(out);
        for ([left, right], [l, r]) in out.iter_mut().zip(&band) {
            *left += *l * self.music * self.level;
            *right += *r * self.music * self.level;
        }
        let mut any_playing = false;
        for slot in &mut self.playing {
            let finished = if let Some(p) = slot.as_mut() {
                if let Some(rem) = p.buf.get(p.at..) {
                    for ([left, right], [l, r]) in out.iter_mut().zip(rem) {
                        *left += *l * self.level;
                        *right += *r * self.level;
                    }
                }
                p.at += out.len();
                p.at >= p.buf.len()
            } else {
                false
            };
            if finished {
                // `CUE_BUFS` retains a process-lifetime `Arc` clone for every cue, so dropping
                // this `Playing` only decrements refcount (>= 2 -> >= 1) with zero deallocation.
                *slot = None;
            } else if slot.is_some() {
                any_playing = true;
            }
        }
        for o in out.iter_mut() {
            // A malformed scene must never send NaNs to the device.
            *o = o.map(|sample| if sample.is_finite() { sample.tanh() } else { 0.0 });
        }
        let frames_u64 = match u64::try_from(out.len()) {
            Ok(v) => v,
            Err(_) => u64::MAX,
        };
        self.idle = if !any_playing && !self.band.playing() && !self.rain.playing() {
            self.idle.saturating_add(frames_u64)
        } else {
            0
        };
        self.clock = self.clock.saturating_add(frames_u64);
    }
}

/// Only priming and output callbacks take this, always without waiting. Even a
/// concurrent or reentrant callback cannot obtain a second mutable reference.
static MIXER: OnceLock<Mutex<Mixer>> = OnceLock::new();
static OUTPUT_STATUS: AtomicI32 = AtomicI32::new(0);
// Keep independent failures visible even if pause and enqueue both fail in one callback.
static PAUSE_STATUS: AtomicI32 = AtomicI32::new(0);
static RESTART_STATUS: AtomicI32 = AtomicI32::new(0);
static CUE_BUFS: [OnceLock<Buf>; 3] = [OnceLock::new(), OnceLock::new(), OnceLock::new()];
static CUE_RING: CueRing = CueRing::new();
/// Immutable post-`start` mood table: `0..4` = `LADDER` (`calm`/`flow`/`drive`/`battle`), `4` = `rest`.
static MOOD_SLOTS: OnceLock<[Option<music::Mood>; 5]> = OnceLock::new();
static QUEUE: AtomicPtr<c_void> = AtomicPtr::new(core::ptr::null_mut());
static HAS_MUSIC: AtomicBool = AtomicBool::new(false);
static PAUSED: AtomicBool = AtomicBool::new(false);
static WAKE_SEQ: AtomicU64 = AtomicU64::new(0);
/// Packed scene state `(seq << 16) | (night << 8) | mood_tag` written by UI, read lock-free by RT.
static SCENE_STATE: AtomicU64 = AtomicU64::new(0);
static SCENE_SEQ: AtomicU64 = AtomicU64::new(0);
/// Current step tier (`0` = calm, `1` = flow, `2` = drive) — replaces `Mutex<String>`.
static STEP_TIER: AtomicU8 = AtomicU8::new(0);
/// Lock-free telemetry updated by RT callback for diagnostics/tests.
static RT_CLOCK: AtomicU64 = AtomicU64::new(0);
static RT_BAND_PLAYING: AtomicBool = AtomicBool::new(false);

#[repr(C)]
struct Format {
    sample_rate: f64,
    format_id: u32,
    format_flags: u32,
    bytes_per_packet: u32,
    frames_per_packet: u32,
    bytes_per_frame: u32,
    channels_per_frame: u32,
    bits_per_channel: u32,
    reserved: u32,
}

#[repr(C)]
struct QueueBuffer {
    capacity: u32,
    data: *mut c_void,
    byte_size: u32,
    user: *mut c_void,
    packet_capacity: u32,
    packets: *mut c_void,
    packet_count: u32,
}

// SAFETY: AudioQueueOutputCallback supplies its context, queue and completed buffer in order.
type Callback = unsafe extern "C" fn(*mut c_void, *mut c_void, *mut QueueBuffer);

#[link(name = "AudioToolbox", kind = "framework")]
// SAFETY: AudioQueue.h uses opaque queue pointers, UInt32 sizes, Boolean (u8),
// OSStatus (i32) and a void output callback. Format and QueueBuffer mirror its C layout.
unsafe extern "C" {
    fn AudioQueueNewOutput(format: *const Format, callback: Callback, user: *mut c_void, run_loop: *const c_void, mode: *const c_void, flags: u32, out: *mut *mut c_void) -> i32;
    fn AudioQueueAllocateBuffer(queue: *mut c_void, bytes: u32, out: *mut *mut QueueBuffer) -> i32;
    fn AudioQueueEnqueueBuffer(queue: *mut c_void, buffer: *mut QueueBuffer, packets: u32, descriptions: *const c_void) -> i32;
    fn AudioQueueStart(queue: *mut c_void, at: *const c_void) -> i32;
    fn AudioQueuePause(queue: *mut c_void) -> i32;
    fn AudioQueueDispose(queue: *mut c_void, immediate: u8) -> i32;
}

/// Owns the queue and its buffers until the last fallible startup operation.
struct PendingQueue(*mut c_void);

impl Drop for PendingQueue {
    fn drop(&mut self) {
        // SAFETY: the unpublished queue has one owner. Synchronous disposal on
        // the setup thread stops callbacks and frees all allocated buffers.
        let status = unsafe { AudioQueueDispose(self.0, 1) };
        if status != 0 {
            OUTPUT_STATUS.store(status, Ordering::Release);
        }
    }
}

/// # Safety
/// The context is null. The mixer and all shared state live for the process.
// SAFETY: AudioQueue must supply its own live queue and exclusive completed buffer.
unsafe extern "C" fn fill(_user: *mut c_void, queue: *mut c_void, buffer: *mut QueueBuffer) {
    // AudioQueueOutputCallback returns void. Record failures without re-enqueuing
    // partially rendered audio. The UI drains failures in scene().
    let status = match catch_unwind(AssertUnwindSafe(|| {
        // SAFETY: AudioQueue has finished reading this buffer and returned it to us.
        unsafe { refill(queue, buffer) }
    })) {
        Ok(status) => status,
        Err(payload) => {
            // A second panic must not unwind across the callback ABI.
            if let Err(_second_panic) = catch_unwind(AssertUnwindSafe(|| drop(payload))) {
                std::process::abort();
            }
            -1
        }
    };
    if status != 0 {
        OUTPUT_STATUS.store(status, Ordering::Release);
    }
}

/// # Safety
/// Use only freshly allocated or completed buffers from this queue.
// SAFETY: The queue grants exclusive access to this buffer and its storage until enqueue.
unsafe fn refill(queue: *mut c_void, buffer: *mut QueueBuffer) -> i32 {
    if queue.is_null() || buffer.is_null() || !buffer.is_aligned() {
        return -50; // paramErr
    }
    // SAFETY: read only initialized fields. Allocation sets byte_size to zero,
    // and subsequent calls receive the size written when enqueuing.
    let (capacity, size, frames) = unsafe {
        ((*buffer).capacity, (*buffer).byte_size, (*buffer).data.cast::<QueueFrames>())
    };
    let Ok(bytes) = u32::try_from(BUFFER_BYTES) else { return -50 };
    if capacity < bytes || (size != 0 && size != bytes) || frames.is_null() || !frames.is_aligned() {
        return -50;
    }
    // SAFETY: one exclusive, aligned stereo array fits in the validated capacity.
    // Zeroing initializes even a fresh allocation before any float borrow.
    let out = unsafe {
        frames.write_bytes(0, 1);
        &mut *frames
    };
    let mut pause_at = None;
    let Some(cell) = MIXER.get() else {
        return -1;
    };
    match cell.try_lock() {
        // Keep the zeroed buffer in circulation without touching the busy mixer.
        Err(TryLockError::WouldBlock) => {}
        Err(TryLockError::Poisoned(_)) => return -1,
        Ok(mut m) => {
            // Snapshot before draining. Another callback cannot erase a wake
            // that arrives while this callback is pausing the device.
            let wake = WAKE_SEQ.load(Ordering::SeqCst);
            m.apply_rt_commands();
            m.render(out);
            RT_CLOCK.store(m.clock, Ordering::Relaxed);
            RT_BAND_PLAYING.store(m.band.playing(), Ordering::Relaxed);
            if m.idle > REST * crate::whole(f64::from(music::SR)) && !PAUSED.load(Ordering::Relaxed) {
                m.idle = 0;
                pause_at = Some(wake);
            }
        }
    }
    if let Some(wake) = pause_at {
        // SAFETY: the callback's queue stays live until this callback returns.
        let status = unsafe { AudioQueuePause(queue) };
        if status != 0 {
            PAUSE_STATUS.store(status, Ordering::Release);
        } else {
            // Publish only once paused. Otherwise a racing Start could complete
            // before Pause and leave the queue asleep with PAUSED cleared.
            PAUSED.store(true, Ordering::SeqCst);
            if WAKE_SEQ.load(Ordering::SeqCst) != wake {
                wake_queue();
            }
        }
    }
    // SAFETY: the buffer is this queue's, filled above.
    unsafe {
        (*buffer).byte_size = bytes;
        AudioQueueEnqueueBuffer(queue, buffer, 0, core::ptr::null())
    }
}

/// One sound of the scene with the room tail included in its validated length.
fn render(rate: u32, notes: &[Note], gain: f32, seconds: f32, seed: u64) -> Buf {
    soundtrack(rate, seconds, None, &[], notes, seed).into_iter().map(|f| f.map(|s| s * gain)).collect()
}

/// A cue of the scene: its name, its level and its notes.
pub struct Cue(pub String, pub f32, pub Vec<Note>);

/// Drain on the control thread only. Each operation retains its latest failure.
fn output_errors() -> impl Iterator<Item = String> {
    [("output or disposal", &OUTPUT_STATUS), ("pause", &PAUSE_STATUS), ("restart", &RESTART_STATUS)]
        .into_iter()
        .filter_map(|(operation, pending)| {
            if pending.load(Ordering::Acquire) == 0 {
                return None;
            }
            let status = pending.swap(0, Ordering::AcqRel);
            (status != 0).then(|| format!("AudioQueue {operation}: status {status}"))
        })
}

/// Open the output at `level` (the scene's master) with the music at `music` under it (0: none), render `cues` on a
/// thread of their own, and keep `moods` for [`scene`]; the band plays `songs` one after another, starting on a
/// different one each launch. `ambient`: the rain's level (0: none) and `rain` the
/// places it falls; with rain the output never rests.
///
/// # Errors
/// Reports failed initialization or a previously recorded output failure.
pub fn start(level: f32, music: f32, ambient: f32, rain: &[music::RainSource], cues: Vec<Cue>, moods: HashMap<String, music::Mood>, songs: Vec<music::Song>) -> Result<(), String> {
    static START: OnceLock<Result<(), String>> = OnceLock::new();
    let mut result = START.get_or_init(|| open_output(level, music, ambient, rain, cues, moods, songs)).clone();
    for error in output_errors() {
        result = match result {
            Err(previous) => Err(format!("{previous}; {error}")),
            Ok(()) => Err(error),
        };
    }
    result
}

fn open_output(level: f32, music: f32, ambient: f32, rain: &[music::RainSource], cues: Vec<Cue>, mut moods: HashMap<String, music::Mood>, songs: Vec<music::Song>) -> Result<(), String> {
    // Limit each cached stereo cue to 8 MiB including its reverb tail. The
    // soundtrack renderer allocates from seconds and Fire also allocates from
    // duration, so reject negative offsets and invalid lengths before either.
    const MAX_SECONDS: f32 = 1_048_576.0 / music::SR; // 8 MiB / 8 bytes per stereo frame
    let rate = u32::try_from(crate::whole(f64::from(music::SR))).map_err(|e| format!("audio sample rate: {e}"))?;
    let bytes = u32::try_from(BUFFER_BYTES).map_err(|e| format!("audio queue buffer size: {e}"))?;
    let mut pending_cues = [const { None }; 3];
    for (index, Cue(name, gain, notes)) in cues.into_iter().enumerate() {
        if let Some(slot) = cue_index(&name).and_then(|idx| pending_cues.get_mut(idx)) {
            let mut end = 0.0f32;
            for n in &notes {
                if !n.at.is_finite() || !n.dur.is_finite() || n.at < 0.0 || n.dur < 0.0 {
                    return Err(format!("audio cue {name}: invalid onset or duration"));
                }
                end = end.max(n.at + n.dur.max(0.1));
            }
            let seconds = end + 1.6;
            if seconds > MAX_SECONDS {
                return Err(format!("audio cue {name}: rendered audio exceeds 8 MiB"));
            }
            if slot.is_none() {
                let index = u64::try_from(index).map_err(|e| format!("audio cue {name}: index: {e}"))?;
                *slot = Some((notes, gain, seconds, 7_u64.wrapping_add(index)));
            }
        }
    }
    let has_rest_mood = music > 0.0 && moods.contains_key("rest");
    let [calm, flow, drive, battle] = LADDER.map(|name| moods.remove(name));
    let slots = [
        calm,
        flow,
        drive,
        battle,
        if music > 0.0 { moods.remove("rest") } else { None },
    ];
    HAS_MUSIC.store(music > 0.0, Ordering::Release);
    // The first song differs by launch: the band's seed is the time.
    let seed = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(1, |d| {
        d.as_secs().wrapping_mul(1_000_000_000).wrapping_add(u64::from(d.subsec_nanos()))
    });
    let mut band = Band::new(seed);
    band.set_songs(songs);
    if MIXER
        .set(Mutex::new(Mixer {
            level,
            music,
            ambient,
            rain: Rain::new(rain),
            playing: [const { None }; MAX_PLAYING],
            band,
            night: false,
            last_scene_seq: 0,
            until: 0,
            clock: 0,
            idle: 0,
        }))
        .is_err()
    {
        return Err(String::from("audio mixer already initialized"));
    }
    // 32-bit float, interleaved stereo ('lpcm'; float | packed).
    let format = Format { sample_rate: f64::from(rate), format_id: 0x6C70_636D, format_flags: 1 | 8, bytes_per_packet: 8, frames_per_packet: 1, bytes_per_frame: 8, channels_per_frame: 2, bits_per_channel: 32, reserved: 0 };
    let mut queue = core::ptr::null_mut();
    // SAFETY: a valid format and callback; a null run loop has the queue call back on its own thread.
    let status = unsafe { AudioQueueNewOutput(&format, fill, core::ptr::null_mut(), core::ptr::null(), core::ptr::null(), 0, &mut queue) };
    if status != 0 || queue.is_null() {
        return Err(format!("AudioQueueNewOutput: status {status}"));
    }
    let pending = PendingQueue(queue);
    for _ in 0..3 {
        let mut b = core::ptr::null_mut();
        // SAFETY: the pending queue is live and b is writable for the returned pointer.
        let status = unsafe { AudioQueueAllocateBuffer(queue, bytes, &mut b) };
        if status != 0 || b.is_null() {
            return Err(format!("AudioQueueAllocateBuffer: status {status}"));
        }
        // SAFETY: newly allocated, exclusively owned buffer of the pending queue.
        let status = unsafe { refill(queue, b) };
        if status != 0 {
            return Err(format!("AudioQueue priming: status {status}"));
        }
    }
    if MOOD_SLOTS.set(slots).is_err() {
        return Err(String::from("audio mood slots already initialized"));
    }
    // Paused until something plays; with rain or a rest mood, something always does.
    if (ambient > 0.0 && !rain.is_empty()) || has_rest_mood {
        PAUSED.store(false, Ordering::Release);
        // SAFETY: the pending queue has three primed buffers and static callback state.
        let status = unsafe { AudioQueueStart(queue, core::ptr::null()) };
        if status != 0 {
            return Err(format!("AudioQueueStart: status {status}"));
        }
    } else {
        PAUSED.store(true, Ordering::Release);
    }
    std::thread::Builder::new()
        .name("harness-sound".to_owned())
        .spawn(move || {
            for (slot, cue) in CUE_BUFS.iter().zip(pending_cues) {
                if let Some((notes, gain, seconds, seed)) = cue {
                    slot.get_or_init(|| render(rate, &notes, gain, seconds, seed));
                }
            }
        })
        .map_err(|e| format!("the sound thread: {e}"))?;
    if OUTPUT_STATUS.load(Ordering::Acquire) != 0 {
        return Err(String::from("audio callback failed during startup"));
    }
    // Transfer to process-lifetime ownership only after startup succeeds.
    core::mem::forget(pending);
    QUEUE.store(queue, Ordering::Release);
    Ok(())
}

/// Wakes the `AudioQueue` lock-free if the RT thread had paused it.
#[inline]
fn wake_queue() {
    let queue = QUEUE.load(Ordering::Acquire);
    if queue.is_null() {
        return;
    }
    WAKE_SEQ.fetch_add(1, Ordering::SeqCst);
    if PAUSED.swap(false, Ordering::SeqCst) {
        // SAFETY: the queue start made, never disposed.
        let status = unsafe { AudioQueueStart(queue, core::ptr::null()) };
        if status != 0 {
            PAUSED.store(true, Ordering::Release);
            RESTART_STATUS.store(status, Ordering::Release);
        }
    }
}

/// Play a completion or explicit negative-mood cue (nothing before [`start`], or while it is still being rendered).
/// Routine steps, navigation and startup are silent, including calls from other views.
pub fn cue(name: &str) {
    let Some(idx) = cue_index(name) else {
        return;
    };
    if MIXER.get().is_none() || CUE_BUFS.get(idx).and_then(OnceLock::get).is_none() {
        return;
    }
    CUE_RING.push(idx);
    wake_queue();
}

#[inline]
fn step_tier(item: &str) -> u8 {
    match item {
        "edit" | "search" | "sql" | "net" => 1,
        "exec" | "build" | "spawn" => 2,
        _ => 0,
    }
}

/// The running turn is on a step of kind `kind` (steps.rs's, as its block shows it), for the optional music's mood.
pub fn step(kind: &str) {
    if MIXER.get().is_none() {
        return;
    }
    let item = harness_native_render::block::item(kind);
    STEP_TIER.store(step_tier(item), Ordering::Relaxed);
}

#[inline]
fn rung_of(tier: u8, agents: usize) -> usize {
    (usize::from(tier) + usize::from(agents >= 3) + usize::from(agents >= 6)).min(LADDER.len() - 1)
}

/// How far up the [`LADDER`] the music goes: by the step the chat in front is on (thinking, reading and waiting are
/// calm; editing, searching, querying and fetching flow; a command, a build or a new agent drives), a rung more with
/// three agents at work at once and another with six.
fn rung(item: &str, agents: usize) -> usize {
    rung_of(step_tier(item), agents)
}

/// Each frame: how many agents are at work and whether it is night. Optional music follows the work's mood; with no
/// work it returns to its rest mood. Completion cues are driven separately by [`CompletionTracker`].
pub fn scene(agents: usize, night: bool) {
    if QUEUE.load(Ordering::Acquire).is_null() {
        return;
    }
    // Poll even with music muted. Only the UI formats and writes diagnostics.
    for error in output_errors() {
        eprintln!("harness-native: {error}");
    }
    let tier = if agents == 0 {
        STEP_TIER.swap(0, Ordering::Relaxed)
    } else {
        STEP_TIER.load(Ordering::Relaxed)
    };
    // Muted music must never activate a silent band that keeps the output queue awake.
    if !HAS_MUSIC.load(Ordering::Relaxed) {
        return;
    }
    let mood_tag = if agents > 0 {
        match u8::try_from(rung_of(tier, agents)) {
            Ok(v) => v,
            Err(_) => u8::MAX,
        }
    } else {
        u8::MAX
    };
    let seq = SCENE_SEQ.fetch_add(1, Ordering::Relaxed).wrapping_add(1) & 0x0000_FFFF_FFFF_FFFF;
    let packed = (seq << 16) | (u64::from(night) << 8) | u64::from(mood_tag);
    SCENE_STATE.store(packed, Ordering::Release);
    let has_mood = if usize::from(mood_tag) < LADDER.len() {
        MOOD_SLOTS.get().and_then(|s| s.get(usize::from(mood_tag))).is_some_and(Option::is_some)
    } else {
        MOOD_SLOTS.get().and_then(|s| s.get(LADDER.len())).is_some_and(Option::is_some)
    };
    if has_mood {
        wake_queue();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// More going on is a higher rung, never past the top.
    #[test]
    fn the_mood_climbs_with_the_work() {
        assert_eq!([rung("think", 1), rung("edit", 1), rung("exec", 1), rung("exec", 3), rung("exec", 9)], [0, 1, 2, 3, 3]);
        assert_eq!(rung("", 4), 1);
    }

    /// Lock-free cue ring delivers queued cues in FIFO order across wraparound with zero locks.
    #[test]
    fn cue_ring_delivers_lock_free_across_wraparound() {
        let ring = CueRing::new();
        for round in 0..4usize {
            for i in 0..20usize {
                ring.push((round + i) % 3);
            }
            let mut got = Vec::new();
            ring.drain_rt(|idx| got.push(idx));
            assert_eq!(got.len(), 20);
            for (i, &idx) in got.iter().enumerate() {
                assert_eq!(idx, (round + i) % 3);
            }
        }
    }
}

#[cfg(test)]
mod live {
    use super::*;
    use harness_native_blaze::sound::Voice;
    /// By hand (`--ignored`): opens the real output, plays one cue, then the band for a few seconds.
    #[test]
    #[ignore]
    fn plays_out_loud() {
        let n = |at: f32, hz: f32| Note { voice: Voice::Mallet, at, dur: 1.0, freq: hz, amp: 0.05, pan: 0.0, sweep: 0.0 };
        let inst = |hold: bool| Arc::new(music::Instrument { partials: vec![(1.0, 1.0), (2.0, 0.4)], attack: if hold { 1.0 } else { 0.003 }, decay: if hold { 1.4 } else { 3.0 }, hold, damp: 1.2, room: 0.3, ..music::Instrument::default() });
        let part = |name: &str, role, steps: &[u8], level, hold| music::Part { name: name.to_owned(), instrument: inst(hold), role, steps: steps.to_vec(), octave: 1, level, pan: 0.0, chance: 1.0, beats: 4.0, hz: 60.0 };
        let flow = music::Mood { tempo: 84.0, scale: vec![0, 2, 4, 7, 9], night: vec![], chords: vec![0, 3, 2, 4], parts: vec![part("pad", music::Role::Chord, &[0], 0.08, true), part("lead", music::Role::Motif, &[], 0.15, false)] };
        start(1.0, 0.6, 0.08, &[], vec![Cue("done".into(), 0.3, vec![n(0.0, 440.0), n(0.15, 554.37), n(0.3, 659.25)])], HashMap::from([("flow".to_owned(), flow)]), Vec::new()).unwrap();
        std::thread::sleep(core::time::Duration::from_millis(1500));
        cue("done");
        for _ in 0..80 {
            scene(1, false);
            step("edit");
            std::thread::sleep(core::time::Duration::from_millis(100));
        }
        println!("clock {} paused {} band {}", RT_CLOCK.load(Ordering::Relaxed), PAUSED.load(Ordering::Relaxed), RT_BAND_PLAYING.load(Ordering::Relaxed));
    }
}
