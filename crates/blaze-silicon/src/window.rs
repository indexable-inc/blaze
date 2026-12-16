//! Live 120 Hz ProMotion macOS window + `CAMetalLayer` hardware-raytracing presenter.
//!
//! Strictly `#![no_std]` with zero external windowing crates: dynamically loads `AppKit` and
//! `QuartzCore` via `dlopen`, creates a Retina `NSWindow` backed by a triple-buffered
//! `CAMetalLayer` (`framebufferOnly = NO` so compute shaders write directly to the swapchain
//! drawable with zero blit pass), pumps non-blocking mouse/scroll/keyboard events, and
//! dispatches hardware TLAS rebuild + hardware RT compute kernels in one pipelined command buffer.

#[cfg(target_os = "macos")]
use core::ffi::{CStr, c_char, c_void};

use crate::error::{ErrorMsg, SiliconError};
use crate::metal::{MetalBuffer, MetalDevice, MetalKernel, MetalTexture2d};
#[cfg(target_os = "macos")]
use crate::metal::{METAL_COMPUTE_BUFFER_SLOTS, MetalInFlightCmd, commit_command, validate_dispatch};
use crate::rt::MetalAccelStruct;
#[cfg(target_os = "macos")]
use crate::objc::{
    self, AutoreleasePool, Id, MtlSize, RTLD_NOW_GLOBAL, cls, msg0, msg1, msg2, msg3, msg4,
    ns_string_from_str, release, retain, sel,
};

/// Triple-buffered command-buffer ring depth matching `CAMetalLayer.maximumDrawableCount = 3`.
pub const FRAME_RING_LEN: usize = 3;

#[cfg(target_os = "macos")]
const APPKIT_PATH: &CStr = c"/System/Library/Frameworks/AppKit.framework/AppKit";

#[cfg(target_os = "macos")]
const QUARTZCORE_PATH: &CStr = c"/System/Library/Frameworks/QuartzCore.framework/QuartzCore";

#[cfg(target_os = "macos")]
const COREGRAPHICS_PATH: &CStr =
    c"/System/Library/Frameworks/CoreGraphics.framework/CoreGraphics";

#[cfg(target_os = "macos")]
unsafe extern "C" {
    fn pthread_main_np() -> core::ffi::c_int;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
}

/// Swapchain color format & Extended Dynamic Range (EDR/XDR) presentation mode for [`LiveMetalWindow`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WindowColorMode {
    /// Standard 8-bit SDR swapchain (`MTLPixelFormatBGRA8Unorm = 80`).
    SdrBgra8,
    /// 16-bit linear floating-point XDR/EDR swapchain (`MTLPixelFormatRGBA16Float = 115`) with
    /// `wantsExtendedDynamicRangeContent = YES` and extended linear Display P3 colorspace.
    HdrRgba16FloatEdr,
}

impl WindowColorMode {
    /// Returns the exact macOS `MTLPixelFormat` (`NSUInteger`) for this window color mode.
    #[inline]
    pub const fn raw_pixel_format(self) -> usize {
        match self {
            Self::SdrBgra8 => 80,
            Self::HdrRgba16FloatEdr => 115,
        }
    }
}

/// One compute pass inside a multi-pass pipelined [`LiveMetalWindow::present_rt_passes`] frame.
///
/// Each pass receives its own `MTLComputeCommandEncoder` inside the single per-frame
/// `MTLCommandBuffer`, ensuring Metal's automatic hazard tracking inserts exact GPU memory and
/// texture barriers between passes (e.g. RT primary/bounce -> SVGF denoise -> XDR output) with
/// zero CPU round-trips.
#[derive(Clone, Copy)]
pub struct RtComputePass<'a> {
    pub kernel: &'a MetalKernel,
    pub buffers: &'a [(usize, &'a MetalBuffer)],
    pub read_textures: &'a [(usize, &'a MetalTexture2d)],
    pub write_textures: &'a [(usize, &'a MetalTexture2d)],
    pub bind_drawable_slot: Option<usize>,
    pub tlas: Option<(usize, &'a MetalAccelStruct)>,
    pub threadgroups: [usize; 3],
    pub threads_per_tg: [usize; 3],
}

#[cfg(any(test, target_os = "macos"))]
fn validate_slots<const N: usize>(
    slots: impl Iterator<Item = usize>,
    kind: &str,
) -> Result<(), SiliconError> {
    let mut occupied = [false; N];
    for slot in slots {
        if slot >= N || occupied[slot] {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                "Metal {kind} slot {slot} is duplicated or outside 0..{N}"
            ))));
        }
        occupied[slot] = true;
    }
    Ok(())
}

#[cfg(target_os = "macos")]
impl RtComputePass<'_> {
    fn validate(&self) -> Result<(), SiliconError> {
        validate_dispatch(
            self.threadgroups,
            self.threads_per_tg,
            self.kernel.max_total_threads_per_threadgroup(),
        )?;
        // A TLAS shares the buffer table. Read, write and drawable textures
        // share a single argument table, regardless of shader access mode.
        validate_slots::<METAL_COMPUTE_BUFFER_SLOTS>(
            self.buffers.iter().map(|b| b.0).chain(self.tlas.map(|t| t.0)),
            "buffer",
        )?;
        validate_slots::<128>(
            self.read_textures.iter().chain(self.write_textures).map(|t| t.0)
                .chain(self.bind_drawable_slot),
            "texture",
        )
    }
}

#[test]
fn rt_bindings_reject_overwritten_and_out_of_range_slots() {
    assert!(validate_slots::<31>([0, 30].into_iter(), "buffer").is_ok());
    assert!(validate_slots::<31>([31].into_iter(), "buffer").is_err());
    assert!(validate_slots::<128>([0, 127, 0].into_iter(), "texture").is_err());
    assert!(validate_slots::<128>([usize::MAX].into_iter(), "texture").is_err());
}

/// Single-pass ray-tracing presentation descriptor passed to [`LiveMetalWindow::present_rt_frame`].
#[derive(Clone, Copy)]
pub struct RtFrameDesc<'a> {
    pub kernel: &'a MetalKernel,
    pub buffers: &'a [(usize, &'a MetalBuffer)],
    pub tlas_slot: usize,
    pub tlas: &'a MetalAccelStruct,
    pub blases: &'a [&'a MetalAccelStruct],
    pub out_tex_slot: usize,
    pub tlas_rebuild: Option<(&'a MetalBuffer, usize, &'a MetalBuffer)>,
    pub threadgroups: [usize; 3],
    pub threads_per_tg: [usize; 3],
}

/// `MTLResourceUsageRead` (`1`).
#[cfg(target_os = "macos")]
const MTL_RESOURCE_USAGE_READ: usize = 1;

/// `NSWindowStyleMaskTitled | Closable | Miniaturizable | Resizable` (`1 | 2 | 4 | 8 = 15`).
#[cfg(target_os = "macos")]
const NS_WINDOW_STYLE_MASK_DEFAULT: usize = 1 | 2 | 4 | 8;

/// `NSBackingStoreBuffered` (`2`).
#[cfg(target_os = "macos")]
const NS_BACKING_STORE_BUFFERED: usize = 2;

/// `NSEventMaskAny` (`u64::MAX`).
#[cfg(target_os = "macos")]
const NS_EVENT_MASK_ANY: u64 = u64::MAX;

/// Relevant `NSEventType` and `NSEventModifierFlags` values from `<AppKit/NSEvent.h>`.
#[cfg(target_os = "macos")]
const NS_EVENT_LEFT_MOUSE_DOWN: usize = 1;
#[cfg(target_os = "macos")]
const NS_EVENT_LEFT_MOUSE_UP: usize = 2;
#[cfg(target_os = "macos")]
const NS_EVENT_MOUSE_MOVED: usize = 5;
#[cfg(target_os = "macos")]
const NS_EVENT_LEFT_MOUSE_DRAGGED: usize = 6;
#[cfg(target_os = "macos")]
const NS_EVENT_KEY_DOWN: usize = 10;
#[cfg(target_os = "macos")]
const NS_EVENT_KEY_UP: usize = 11;
#[cfg(target_os = "macos")]
const NS_EVENT_FLAGS_CHANGED: usize = 12;
#[cfg(target_os = "macos")]
const NS_EVENT_SCROLL_WHEEL: usize = 22;
#[cfg(target_os = "macos")]
const NS_EVENT_MODIFIER_FLAG_SHIFT: usize = 1usize << 17;

/// macOS virtual key codes from `<HIToolbox/Events.h>`.
#[cfg(target_os = "macos")]
const VK_A: u16 = 0;
#[cfg(target_os = "macos")]
const VK_S: u16 = 1;
#[cfg(target_os = "macos")]
const VK_D: u16 = 2;
#[cfg(target_os = "macos")]
const VK_H: u16 = 4;
#[cfg(target_os = "macos")]
const VK_G: u16 = 5;
#[cfg(target_os = "macos")]
const VK_X: u16 = 7;
#[cfg(target_os = "macos")]
const VK_C: u16 = 8;
#[cfg(target_os = "macos")]
const VK_V: u16 = 9;
#[cfg(target_os = "macos")]
const VK_Q: u16 = 12;
#[cfg(target_os = "macos")]
const VK_W: u16 = 13;
#[cfg(target_os = "macos")]
const VK_E: u16 = 14;
#[cfg(target_os = "macos")]
const VK_R: u16 = 15;
#[cfg(target_os = "macos")]
const VK_T: u16 = 17;
#[cfg(target_os = "macos")]
const VK_1: u16 = 18;
#[cfg(target_os = "macos")]
const VK_2: u16 = 19;
#[cfg(target_os = "macos")]
const VK_4: u16 = 21;
#[cfg(target_os = "macos")]
const VK_O: u16 = 31;
#[cfg(target_os = "macos")]
const VK_L: u16 = 37;
#[cfg(target_os = "macos")]
const VK_TAB: u16 = 48;
#[cfg(target_os = "macos")]
const VK_SPACE: u16 = 49;
#[cfg(target_os = "macos")]
const VK_ESCAPE: u16 = 53;
#[cfg(target_os = "macos")]
const VK_LEFT: u16 = 123;
#[cfg(target_os = "macos")]
const VK_RIGHT: u16 = 124;
#[cfg(target_os = "macos")]
const VK_DOWN: u16 = 125;
#[cfg(target_os = "macos")]
const VK_UP: u16 = 126;

/// Physical held-key bitmask flags tracked across frames in [`LiveMetalWindow`].
#[cfg(target_os = "macos")]
const HELD_KEY_W: u32 = 1 << 0;
#[cfg(target_os = "macos")]
const HELD_KEY_S: u32 = 1 << 1;
#[cfg(target_os = "macos")]
const HELD_KEY_A: u32 = 1 << 2;
#[cfg(target_os = "macos")]
const HELD_KEY_D: u32 = 1 << 3;
#[cfg(target_os = "macos")]
const HELD_KEY_E: u32 = 1 << 4;
#[cfg(target_os = "macos")]
const HELD_KEY_C: u32 = 1 << 5;
#[cfg(target_os = "macos")]
const HELD_KEY_SPACE: u32 = 1 << 6;
#[cfg(target_os = "macos")]
const HELD_KEY_UP: u32 = 1 << 7;
#[cfg(target_os = "macos")]
const HELD_KEY_DOWN: u32 = 1 << 8;
#[cfg(target_os = "macos")]
const HELD_KEY_LEFT: u32 = 1 << 9;
#[cfg(target_os = "macos")]
const HELD_KEY_RIGHT: u32 = 1 << 10;

/// Maps a macOS virtual key code to its `LiveMetalWindow::held_keys` bit (or `0` if untracked).
#[cfg(target_os = "macos")]
#[inline]
const fn held_key_bit(kc: u16) -> u32 {
    match kc {
        VK_W => HELD_KEY_W,
        VK_S => HELD_KEY_S,
        VK_A => HELD_KEY_A,
        VK_D => HELD_KEY_D,
        VK_E => HELD_KEY_E,
        VK_C => HELD_KEY_C,
        VK_SPACE => HELD_KEY_SPACE,
        VK_UP => HELD_KEY_UP,
        VK_DOWN => HELD_KEY_DOWN,
        VK_LEFT => HELD_KEY_LEFT,
        VK_RIGHT => HELD_KEY_RIGHT,
        _ => 0,
    }
}

// CGRect is passed in floating-point registers on arm64 and on the stack
// on x86_64. Let the platform ABI classify the complete aggregate.
#[cfg(target_os = "macos")]
#[repr(C)]
struct CGPoint {
    x: f64,
    y: f64,
}

#[cfg(target_os = "macos")]
#[repr(C)]
struct CGSize {
    width: f64,
    height: f64,
}

#[cfg(target_os = "macos")]
#[repr(C)]
struct CGRect {
    origin: CGPoint,
    size: CGSize,
}

#[cfg(all(test, target_os = "macos"))]
#[test]
fn foundation_rect_round_trip_uses_native_aggregate_abi() {
    let _pool = AutoreleasePool::new();
    let class = cls(c"NSValue");
    assert!(!class.is_null());
    let rect = CGRect {
        origin: CGPoint { x: 1.5, y: -2.5 },
        size: CGSize { width: 640.0, height: 480.0 },
    };
    // SAFETY: NSValue boxes an NSRect (CGRect on 64-bit macOS) by value.
    let value: Id = unsafe { msg1(class, sel(c"valueWithRect:"), rect) };
    assert!(!value.is_null());
    // SAFETY: The boxed rect is live in this pool and returns an NSRect by value.
    let result: CGRect = unsafe { msg0(value, sel(c"rectValue")) };
    assert_eq!((result.origin.x, result.origin.y), (1.5, -2.5));
    assert_eq!((result.size.width, result.size.height), (640.0, 480.0));
}

#[cfg(all(test, target_os = "macos"))]
#[test]
fn off_main_window_open_is_rejected_before_appkit() {
    // SAFETY: libSystem exposes this thread query without preconditions.
    if unsafe { pthread_main_np() } == 1 {
        return;
    }
    let Ok(metal) = MetalDevice::system_default() else {
        // Metal discovery can be blocked by the test sandbox.
        return;
    };
    assert!(matches!(
        LiveMetalWindow::open(&metal, "off-main", 64, 64),
        Err(SiliconError::InvalidArgument(_))
    ));
}

/// Non-blocking input snapshot returned by [`LiveMetalWindow::poll_events`].
#[derive(Clone, Copy, Default)]
pub struct WindowInputState {
    /// True when the user closed the window or pressed Escape (while unlocked) / Q.
    pub should_close: bool,
    /// Mouse drag delta in points while left mouse button is held.
    pub drag_dx: f32,
    pub drag_dy: f32,
    /// Mouse-look delta in points accumulated from both mouse movement (`NSEventTypeMouseMoved`)
    /// when the window is key/locked and left-mouse drags (`NSEventTypeLeftMouseDragged`).
    pub look_dx: f32,
    pub look_dy: f32,
    /// True while the mouse cursor is hidden and disassociated for infinite-360° FPS mouse-look.
    pub cursor_locked: bool,
    /// Vertical scroll delta in points (positive = zoom in).
    pub scroll_dy: f32,
    /// True if Space was pressed this frame (toggle pause).
    pub toggle_pause: bool,
    /// True if R was pressed this frame (reset camera).
    pub reset_camera: bool,
    /// True if D (`keyCode == 2`) was pressed this frame (toggle diff/diagnostic mode).
    pub toggle_diff_mode: bool,
    /// True if V (`keyCode == 9`) was pressed this frame (toggle SVGF denoiser).
    pub toggle_denoise: bool,
    /// True if H (`keyCode == 4`) was pressed this frame (toggle XDR HDR headroom boost).
    pub toggle_hdr_boost: bool,
    /// True if O (`keyCode == 31`) was pressed this frame (toggle optimization pass).
    pub toggle_optimize: bool,
    /// Non-zero if `1`, `2`, or `4` was pressed to change samples-per-pixel live.
    pub requested_spp: u32,
    /// Current drawable pixel width (updated automatically on live window resize).
    pub drawable_width: u32,
    /// Current drawable pixel height (updated automatically on live window resize).
    pub drawable_height: u32,
    /// True while `W` or `Up` arrow is held (smooth 120 Hz forward movement).
    pub move_fwd: bool,
    /// True while `S` or `Down` arrow is held (smooth 120 Hz backward movement).
    pub move_back: bool,
    /// True while `A` or `Left` arrow is held (smooth 120 Hz strafe left).
    pub move_left: bool,
    /// True while `D` or `Right` arrow is held (smooth 120 Hz strafe right).
    pub move_right: bool,
    /// True while `Space` or `E` is held (smooth 120 Hz vertical ascend).
    pub move_up: bool,
    /// True while `C` is held (smooth 120 Hz vertical descend).
    pub move_down: bool,
    /// True while `Shift` modifier is held (movement speed boost).
    pub boost_held: bool,
    /// True on initial non-repeat `Space` key-down (edge-triggered jump).
    pub jump_pressed: bool,
    /// True on initial non-repeat `G` (`keyCode == 5`) key-down (toggle ground/fly mode).
    pub toggle_ground_mode: bool,
    /// True on initial non-repeat `L` (`keyCode == 37`) key-down (toggle lens/FOV).
    pub toggle_lens: bool,
    /// True on initial non-repeat `T` (`keyCode == 17`) key-down (cycle time of day).
    pub cycle_time_of_day: bool,
    /// True on initial non-repeat `X` (`keyCode == 7`) key-down (toggle X-ray view).
    pub toggle_xray: bool,
    /// True on left-mouse button press when cursor is locked (or when FPS capture is disabled).
    pub left_click_pressed: bool,
    /// True on initial non-repeat `E` (`keyCode == 14`) key-down (interact / board / overboard).
    pub interact_pressed: bool,
}

/// GPU timing reported for the previously completed swapchain frame (pipelined, zero CPU stall).
#[derive(Clone, Copy, Default)]
pub struct FramePresentTiming {
    /// Hardware `GPUEndTime - GPUStartTime` in nanoseconds from the completed frame `N - 3` (`0` during warmup).
    pub last_gpu_elapsed_ns: u64,
    /// True if a drawable was acquired and submitted; false if minimized/occluded.
    pub presented: bool,
}

/// Owning handle to a live macOS `NSWindow` + triple-buffered 120 Hz `CAMetalLayer`.
pub struct LiveMetalWindow {
    #[cfg(target_os = "macos")]
    app: Id,
    #[cfg(target_os = "macos")]
    window: Id,
    #[cfg(target_os = "macos")]
    layer: Id,
    #[cfg(target_os = "macos")]
    in_flight: [Option<MetalInFlightCmd>; FRAME_RING_LEN],
    ring_cursor: usize,
    #[cfg(target_os = "macos")]
    left_down: bool,
    #[cfg(target_os = "macos")]
    held_keys: u32,
    #[cfg(target_os = "macos")]
    shift_held: bool,
    #[cfg(target_os = "macos")]
    cursor_locked: bool,
    #[cfg(target_os = "macos")]
    fps_capture_enabled: bool,
    color_mode: WindowColorMode,
    width_px: u32,
    height_px: u32,
}

// Return the slot only after its previous submission stops reading shared
// memory. Keep the command in the ring until presentation collects its result.
#[cfg(any(test, target_os = "macos"))]
fn acquire_slot<T>(
    ring: &[Option<T>; FRAME_RING_LEN],
    cursor: usize,
    wait: impl FnOnce(&T),
) -> usize {
    if let Some(command) = &ring[cursor] {
        wait(command);
    }
    cursor
}

#[test]
fn frame_slot_waits_only_for_its_previous_submission() {
    let ring = [Some(42), None, Some(99)];
    let mut waited = None;
    assert_eq!(acquire_slot(&ring, 1, |_| panic!("warmup slot")), 1);
    assert_eq!(acquire_slot(&ring, 2, |&id| waited = Some(id)), 2);
    assert_eq!(waited, Some(99));
    assert_eq!(ring[2], Some(99));
}

/// Loads `CoreGraphics.framework` via `dlopen`/`dlsym`, creates an extended-linear Display P3
/// (or sRGB fallback symbol) `CGColorSpaceRef`, enables `wantsExtendedDynamicRangeContent` on
/// `layer`, attaches the colorspace, and releases our `CGColorSpaceRef`.
#[cfg(target_os = "macos")]
fn attach_edr_colorspace(layer: Id) -> Result<(), SiliconError> {
    // SAFETY: `dlopen` on system `CoreGraphics.framework` is idempotent.
    let cg = unsafe { objc::dlopen(COREGRAPHICS_PATH.as_ptr(), RTLD_NOW_GLOBAL) };
    if cg.is_null() {
        return Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "failed to dlopen CoreGraphics.framework for XDR EDR colorspace",
        )));
    }
    // SAFETY: Resolving standard C functions from loaded `CoreGraphics.framework`.
    let create_sym = unsafe { dlsym(cg, c"CGColorSpaceCreateWithName".as_ptr()) };
    // SAFETY: Resolving `CGColorSpaceRelease` from loaded `CoreGraphics.framework`.
    let release_sym = unsafe { dlsym(cg, c"CGColorSpaceRelease".as_ptr()) };
    if create_sym.is_null() || release_sym.is_null() {
        return Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "CoreGraphics CGColorSpaceCreateWithName/CGColorSpaceRelease symbols unavailable",
        )));
    }
    // SAFETY: Resolving `kCGColorSpaceExtendedLinearDisplayP3` global `CFStringRef` symbol.
    let mut name_sym = unsafe { dlsym(cg, c"kCGColorSpaceExtendedLinearDisplayP3".as_ptr()) };
    if name_sym.is_null() {
        // SAFETY: Resolving `kCGColorSpaceExtendedLinearSRGB` global `CFStringRef` symbol.
        name_sym = unsafe { dlsym(cg, c"kCGColorSpaceExtendedLinearSRGB".as_ptr()) };
    }
    if name_sym.is_null() {
        return Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "CoreGraphics extended linear colorspace symbols unavailable",
        )));
    }
    // SAFETY: `name_sym` is the address of `CG_EXTERN const CFStringRef kCGColorSpaceExtendedLinear*`.
    let cs_name: *const c_void = unsafe { *(name_sym.cast::<*const c_void>()) };
    if cs_name.is_null() {
        return Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "CoreGraphics extended linear colorspace CFStringRef is null",
        )));
    }
    // SAFETY: `create_sym` matches `CGColorSpaceRef CGColorSpaceCreateWithName(CFStringRef)`.
    let cs_create: unsafe extern "C" fn(*const c_void) -> Id =
        unsafe { core::mem::transmute(create_sym) };
    // SAFETY: `release_sym` matches `void CGColorSpaceRelease(CGColorSpaceRef)`.
    let cs_release: unsafe extern "C" fn(Id) = unsafe { core::mem::transmute(release_sym) };

    // SAFETY: `cs_name` is a valid CoreGraphics `CFStringRef`; returns owned (+1) `CGColorSpaceRef`.
    let cs = unsafe { cs_create(cs_name) };
    if cs.is_null() {
        return Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "CGColorSpaceCreateWithName returned null for extended linear colorspace",
        )));
    }
    // SAFETY: `layer` is a live `CAMetalLayer*`; enabling EDR and attaching `cs` (retained by layer).
    unsafe { msg1::<u8, ()>(layer, sel(c"setWantsExtendedDynamicRangeContent:"), 1u8) };
    // SAFETY: `layer` is a live `CAMetalLayer*` and `cs` is a live `CGColorSpaceRef`.
    unsafe { msg1::<Id, ()>(layer, sel(c"setColorspace:"), cs) };
    // SAFETY: Balancing our +1 ownership of `cs` from `CGColorSpaceCreateWithName`.
    unsafe { cs_release(cs) };
    Ok(())
}

impl LiveMetalWindow {
    /// Opens a live Retina macOS window backed by a 120 Hz ProMotion triple-buffered SDR
    /// (`BGRA8Unorm`) `CAMetalLayer` bound to `metal` and brings it to the front immediately.
    pub fn open(
        metal: &MetalDevice,
        title: &str,
        width_pts: u32,
        height_pts: u32,
    ) -> Result<Self, SiliconError> {
        Self::open_with_mode(metal, title, width_pts, height_pts, WindowColorMode::SdrBgra8)
    }

    /// Opens a live Retina macOS window backed by a 120 Hz ProMotion triple-buffered XDR/EDR
    /// (`RGBA16Float` + Extended Linear Display P3) `CAMetalLayer` bound to `metal`.
    pub fn open_hdr(
        metal: &MetalDevice,
        title: &str,
        width_pts: u32,
        height_pts: u32,
    ) -> Result<Self, SiliconError> {
        Self::open_with_mode(
            metal,
            title,
            width_pts,
            height_pts,
            WindowColorMode::HdrRgba16FloatEdr,
        )
    }

    /// Opens a live Retina macOS window backed by a 120 Hz ProMotion triple-buffered
    /// `CAMetalLayer` configured for `mode` (`SdrBgra8` or `HdrRgba16FloatEdr`).
    #[cfg(target_os = "macos")]
    pub fn open_with_mode(
        metal: &MetalDevice,
        title: &str,
        width_pts: u32,
        height_pts: u32,
        mode: WindowColorMode,
    ) -> Result<Self, SiliconError> {
        // SAFETY: libSystem exposes this thread query without preconditions.
        if unsafe { pthread_main_np() } != 1 {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "AppKit windows must be created on the main thread",
            )));
        }
        // SAFETY: `dlopen` on system AppKit & QuartzCore frameworks is idempotent.
        let appkit = unsafe { objc::dlopen(APPKIT_PATH.as_ptr(), RTLD_NOW_GLOBAL) };
        let quartz = unsafe { objc::dlopen(QUARTZCORE_PATH.as_ptr(), RTLD_NOW_GLOBAL) };
        if appkit.is_null() || quartz.is_null() {
            return Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
                "failed to dlopen AppKit.framework or QuartzCore.framework",
            )));
        }

        let _pool = AutoreleasePool::new();
        let app_cls = cls(c"NSApplication");
        let win_cls = cls(c"NSWindow");
        let layer_cls = cls(c"CAMetalLayer");
        if app_cls.is_null() || win_cls.is_null() || layer_cls.is_null() {
            return Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
                "NSApplication / NSWindow / CAMetalLayer classes unavailable",
            )));
        }

        // SAFETY: `+sharedApplication` initializes/returns the singleton `NSApplication*`.
        let app: Id = unsafe { msg0(app_cls, sel(c"sharedApplication")) };
        if app.is_null() {
            return Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
                "NSApplication::sharedApplication returned nil",
            )));
        }
        // `NSApplicationActivationPolicyRegular = 0` so the window shows in front & receives input.
        // SAFETY: Calling standard AppKit lifecycle selectors on `NSApplication`.
        unsafe {
            let _: u8 = msg1(app, sel(c"setActivationPolicy:"), 0isize);
            msg0::<()>(app, sel(c"finishLaunching"));
        }

        let title = ns_string_from_str(title);
        if title.is_null() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "failed to create NSString for the window title",
            )));
        }
        // SAFETY: `alloc` + `initWithContentRect:styleMask:backing:defer:` returns an owned (+1) `NSWindow*`.
        let win_alloc: Id = unsafe { msg0(win_cls, sel(c"alloc")) };
        let window: Id = unsafe {
            msg4(
                win_alloc,
                sel(c"initWithContentRect:styleMask:backing:defer:"),
                CGRect {
                    origin: CGPoint { x: 120.0, y: 120.0 },
                    size: CGSize { width: f64::from(width_pts), height: f64::from(height_pts) },
                },
                NS_WINDOW_STYLE_MASK_DEFAULT,
                NS_BACKING_STORE_BUFFERED,
                0u8,
            )
        };
        if window.is_null() {
            return Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
                "NSWindow initWithContentRect returned nil",
            )));
        }

        // SAFETY: The initialized window owns its content view.
        let content_view: Id = unsafe { msg0(window, sel(c"contentView")) };
        if content_view.is_null() {
            // SAFETY: Balance the +1 window before it has been shown.
            unsafe { release(window) };
            return Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
                "NSWindow contentView returned nil",
            )));
        }
        // SAFETY: Configure window title, release behavior, mouse-moved delivery, centering, and Retina backing view.
        let scale: f64 = unsafe {
            msg1::<u8, ()>(window, sel(c"setReleasedWhenClosed:"), 0);
            msg1::<u8, ()>(window, sel(c"setAcceptsMouseMovedEvents:"), 1);
            msg1::<Id, ()>(window, sel(c"setTitle:"), title);
            msg0::<()>(window, sel(c"center"));
            msg0::<f64>(window, sel(c"backingScaleFactor"))
        };
        let scale = if scale.is_finite() && scale >= 1.0 { scale } else { 2.0 };
        // Cap internal render scale cleanly for 120 Hz even on 6K Pro Display XDR while staying ultra-crisp.
        let effective_scale = scale.min(2.0);
        let width_px = ((f64::from(width_pts) * effective_scale) as u32).max(64);
        let height_px = ((f64::from(height_pts) * effective_scale) as u32).max(64);

        // SAFETY: `+layer` returns an autoreleased `CAMetalLayer*`; we retain it for ownership.
        let layer_ar: Id = unsafe { msg0(layer_cls, sel(c"layer")) };
        if layer_ar.is_null() {
            // SAFETY: Balance owned `window` on error.
            unsafe { release(window) };
            return Err(SiliconError::MetalUnavailable(ErrorMsg::from_str_trunc(
                "CAMetalLayer::layer returned nil",
            )));
        }
        // SAFETY: Retaining live `CAMetalLayer*` beyond the autorelease pool.
        let layer = unsafe { retain(layer_ar) };

        // SAFETY: Configuring `CAMetalLayer` for 120 Hz triple-buffered compute-direct presentation.
        unsafe {
            msg1::<Id, ()>(layer, sel(c"setDevice:"), metal.raw_device());
            msg1::<usize, ()>(layer, sel(c"setPixelFormat:"), mode.raw_pixel_format());
            // `framebufferOnly = NO` lets our hardware RT compute shader write directly to `drawable.texture`.
            msg1::<u8, ()>(layer, sel(c"setFramebufferOnly:"), 0);
            msg1::<usize, ()>(layer, sel(c"setMaximumDrawableCount:"), FRAME_RING_LEN);
            msg1::<u8, ()>(layer, sel(c"setDisplaySyncEnabled:"), 1);
        }

        if mode == WindowColorMode::HdrRgba16FloatEdr {
            if let Err(err) = attach_edr_colorspace(layer) {
                // SAFETY: Balance owned `layer` and `window` on error.
                unsafe { release(layer) };
                // SAFETY: Balance owned `window` on error.
                unsafe { release(window) };
                return Err(err);
            }
        }

        // SAFETY: Attach `CAMetalLayer` to `contentView`, set scale/size, and present window.
        unsafe {
            msg1::<u8, ()>(content_view, sel(c"setWantsLayer:"), 1);
            msg1::<Id, ()>(content_view, sel(c"setLayer:"), layer);
            // Set `contentsScale` and `drawableSize` after attaching `layer` so AppKit does not reset them.
            msg1::<f64, ()>(layer, sel(c"setContentsScale:"), effective_scale);
            msg1::<CGSize, ()>(
                layer,
                sel(c"setDrawableSize:"),
                CGSize { width: f64::from(width_px), height: f64::from(height_px) },
            );

            msg1::<Id, ()>(window, sel(c"makeKeyAndOrderFront:"), core::ptr::null_mut());
            msg1::<u8, ()>(app, sel(c"activateIgnoringOtherApps:"), 1);
        }

        Ok(Self {
            app,
            window,
            layer,
            in_flight: core::array::from_fn(|_| None),
            ring_cursor: 0,
            left_down: false,
            held_keys: 0,
            shift_held: false,
            cursor_locked: false,
            fps_capture_enabled: false,
            color_mode: mode,
            width_px,
            height_px,
        })
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn open_with_mode(
        _metal: &MetalDevice,
        _title: &str,
        _width_pts: u32,
        _height_pts: u32,
        _mode: WindowColorMode,
    ) -> Result<Self, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "LiveMetalWindow requires macOS",
        )))
    }

    /// Current drawable pixel width.
    #[inline]
    pub fn width_px(&self) -> u32 {
        self.width_px
    }

    /// Current drawable pixel height.
    #[inline]
    pub fn height_px(&self) -> u32 {
        self.height_px
    }

    /// Active swapchain color mode (`SdrBgra8` or `HdrRgba16FloatEdr`).
    #[inline]
    pub fn color_mode(&self) -> WindowColorMode {
        self.color_mode
    }

    /// Current triple-buffered frame ring slot (`0..FRAME_RING_LEN`) so callers can index
    /// per-frame `[MetalBuffer; FRAME_RING_LEN]` uniform/instance rings without CPU/GPU hazards.
    #[inline]
    pub fn ring_slot(&self) -> usize {
        #[cfg(target_os = "macos")]
        {
            acquire_slot(&self.in_flight, self.ring_cursor, MetalInFlightCmd::wait_until_completed)
        }
        #[cfg(not(target_os = "macos"))]
        {
            self.ring_cursor
        }
    }

    /// Reads `-[NSScreen maximumExtendedDynamicRangeColorComponentValue]` (`f32`, e.g. `16.0` on
    /// MacBook Pro Liquid Retina XDR displays, `1.0` on SDR panels) from the window's active screen.
    #[cfg(target_os = "macos")]
    pub fn max_edr_headroom(&self) -> f32 {
        let _pool = AutoreleasePool::new();
        // SAFETY: `self.window` is a live `NSWindow*`; `-screen` returns nullable `NSScreen*`.
        let mut screen: Id = unsafe { msg0(self.window, sel(c"screen")) };
        if screen.is_null() {
            let screen_cls = cls(c"NSScreen");
            if !screen_cls.is_null() {
                // SAFETY: `+[NSScreen mainScreen]` returns nullable `NSScreen*`.
                screen = unsafe { msg0(screen_cls, sel(c"mainScreen")) };
            }
        }
        if screen.is_null() {
            return 1.0;
        }
        // SAFETY: `screen` is a live `NSScreen*`; `-maximumExtendedDynamicRangeColorComponentValue`
        // returns `CGFloat` (`f64` in `d0`).
        let val: f64 =
            unsafe { msg0(screen, sel(c"maximumExtendedDynamicRangeColorComponentValue")) };
        if val.is_finite() && val >= 1.0 { val as f32 } else { 1.0 }
    }

    /// Returns `1.0` (SDR) on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn max_edr_headroom(&self) -> f32 {
        1.0
    }

    /// Updates the live macOS window title bar (e.g. live FPS / GPU ms / Grays/s HUD).
    #[cfg(target_os = "macos")]
    pub fn set_title(&self, title: &str) {
        let _pool = AutoreleasePool::new();
        let title = ns_string_from_str(title);
        if !title.is_null() {
            // SAFETY: The window and title are live through the call.
            unsafe { msg1::<Id, ()>(self.window, sel(c"setTitle:"), title) };
        }
    }

    #[cfg(not(target_os = "macos"))]
    pub fn set_title(&self, _title: &str) {}

    /// Locks or unlocks the macOS mouse cursor for infinite-360° first-person look.
    ///
    /// Tracks `self.cursor_locked` so `+[NSCursor hide]` / `+[NSCursor unhide]` calls are
    /// always strictly balanced 1:1 (never hiding twice or unhiding when not hidden).
    #[cfg(target_os = "macos")]
    pub fn set_cursor_locked(&mut self, locked: bool) {
        if self.cursor_locked == locked {
            return;
        }
        let _pool = AutoreleasePool::new();
        // SAFETY: `dlopen` on system `CoreGraphics.framework` is idempotent.
        let cg = unsafe { objc::dlopen(COREGRAPHICS_PATH.as_ptr(), RTLD_NOW_GLOBAL) };
        if !cg.is_null() {
            // SAFETY: Resolving `CGAssociateMouseAndMouseCursorPosition` from `CoreGraphics.framework`.
            let sym = unsafe { dlsym(cg, c"CGAssociateMouseAndMouseCursorPosition".as_ptr()) };
            if !sym.is_null() {
                // SAFETY: `sym` matches `CGError CGAssociateMouseAndMouseCursorPosition(boolean_t)`.
                let associate: unsafe extern "C" fn(u32) -> i32 =
                    unsafe { core::mem::transmute(sym) };
                let connected: u32 = if locked { 0 } else { 1 };
                // SAFETY: `0` disassociates mouse deltas from cursor position; `1` re-associates them.
                let _ = unsafe { associate(connected) };
            }
        }
        let cursor_cls = cls(c"NSCursor");
        if !cursor_cls.is_null() {
            if locked {
                // SAFETY: `+[NSCursor hide]` decrements AppKit's cursor visibility counter;
                // guarded by `self.cursor_locked` so hide/unhide stay strictly balanced 1:1.
                unsafe { msg0::<()>(cursor_cls, sel(c"hide")) };
            } else {
                // SAFETY: `+[NSCursor unhide]` balances the earlier `+[NSCursor hide]` call 1:1.
                unsafe { msg0::<()>(cursor_cls, sel(c"unhide")) };
            }
        }
        self.cursor_locked = locked;
    }

    /// No-op on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn set_cursor_locked(&mut self, _locked: bool) {}

    /// Returns `true` while the mouse cursor is hidden and locked for infinite-360° FPS mouse-look.
    #[cfg(target_os = "macos")]
    #[inline]
    pub fn is_cursor_locked(&self) -> bool {
        self.cursor_locked
    }

    /// Always `false` on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    #[inline]
    pub fn is_cursor_locked(&self) -> bool {
        false
    }

    /// Enables opt-in FPS mouse-capture mode: locks the cursor immediately when the window is key,
    /// toggles lock on `Tab`, re-locks on left-click inside the key window, and unlocks on `Esc`
    /// before a second `Esc` closes (`Q` still closes immediately).
    #[cfg(target_os = "macos")]
    pub fn enable_fps_mouse_capture(&mut self) {
        self.fps_capture_enabled = true;
        let _pool = AutoreleasePool::new();
        // SAFETY: `self.window` is a live `NSWindow*`; `-isKeyWindow` returns `BOOL` (`u8`).
        let is_key: u8 = unsafe { msg0(self.window, sel(c"isKeyWindow")) };
        if is_key != 0 {
            self.set_cursor_locked(true);
        }
    }

    /// No-op on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn enable_fps_mouse_capture(&mut self) {}

    /// Drains all pending Cocoa events without blocking, updates drawable size on live window
    /// resize, and returns the accumulated input deltas for this frame.
    #[cfg(target_os = "macos")]
    pub fn poll_events(&mut self) -> WindowInputState {
        let _pool = AutoreleasePool::new();
        let mut input = WindowInputState {
            drawable_width: self.width_px,
            drawable_height: self.height_px,
            ..WindowInputState::default()
        };

        // Check if the user closed the window via the red close button or Cmd+W.
        // SAFETY: `self.window` is a live `NSWindow*`; `-isVisible` returns `BOOL`.
        let visible: u8 = unsafe { msg0(self.window, sel(c"isVisible")) };
        if visible == 0 {
            if self.cursor_locked {
                self.set_cursor_locked(false);
            }
            input.should_close = true;
            return input;
        }

        // Auto-unlock cursor whenever the window loses focus (e.g. Cmd-Tab / Alt-Tab) so the
        // user's pointer is never trapped outside the window.
        // SAFETY: `self.window` is a live `NSWindow*`; `-isKeyWindow` returns `BOOL` (`u8`).
        let mut is_key: u8 = unsafe { msg0(self.window, sel(c"isKeyWindow")) };
        if is_key == 0 && self.cursor_locked {
            self.set_cursor_locked(false);
        }

        input.drawable_width = self.width_px;
        input.drawable_height = self.height_px;

        let default_mode = ns_string_from_str("kCFRunLoopDefaultMode");
        loop {
            // SAFETY: Non-blocking `nextEventMatchingMask:untilDate:nil:inMode:dequeue:YES`.
            let event: Id = unsafe {
                msg4(
                    self.app,
                    sel(c"nextEventMatchingMask:untilDate:inMode:dequeue:"),
                    NS_EVENT_MASK_ANY,
                    core::ptr::null_mut::<core::ffi::c_void>(),
                    default_mode,
                    1u8,
                )
            };
            if event.is_null() {
                break;
            }
            // SAFETY: Reading standard `NSEvent` properties.
            let etype: usize = unsafe { msg0(event, sel(c"type")) };
            match etype {
                NS_EVENT_LEFT_MOUSE_DOWN => {
                    self.left_down = true;
                    if self.fps_capture_enabled && !self.cursor_locked && is_key != 0 {
                        // SAFETY: `-window` returns the nullable `NSWindow*` for this event.
                        let ev_win: Id = unsafe { msg0(event, sel(c"window")) };
                        if ev_win == self.window {
                            self.set_cursor_locked(true);
                        }
                    } else if is_key != 0 {
                        input.left_click_pressed = true;
                    }
                }
                NS_EVENT_LEFT_MOUSE_UP => {
                    self.left_down = false;
                }
                NS_EVENT_MOUSE_MOVED => {
                    if is_key != 0 || self.cursor_locked {
                        // SAFETY: `-deltaX` / `-deltaY` return `CGFloat` (`f64`).
                        let dx: f64 = unsafe { msg0(event, sel(c"deltaX")) };
                        let dy: f64 = unsafe { msg0(event, sel(c"deltaY")) };
                        input.look_dx += dx as f32;
                        input.look_dy += dy as f32;
                    }
                }
                NS_EVENT_LEFT_MOUSE_DRAGGED => {
                    if self.left_down {
                        // SAFETY: `-deltaX` / `-deltaY` return `CGFloat` (`f64`).
                        let dx: f64 = unsafe { msg0(event, sel(c"deltaX")) };
                        let dy: f64 = unsafe { msg0(event, sel(c"deltaY")) };
                        input.drag_dx += dx as f32;
                        input.drag_dy += dy as f32;
                        input.look_dx += dx as f32;
                        input.look_dy += dy as f32;
                    }
                }
                NS_EVENT_SCROLL_WHEEL => {
                    // SAFETY: `-scrollingDeltaY` returns `CGFloat` (`f64`).
                    let sy: f64 = unsafe { msg0(event, sel(c"scrollingDeltaY")) };
                    input.scroll_dy += sy as f32;
                }
                NS_EVENT_KEY_DOWN => {
                    // SAFETY: `-keyCode` returns macOS virtual key code (`u16`).
                    let kc: u16 = unsafe { msg0(event, sel(c"keyCode")) };
                    // SAFETY: `-isARepeat` returns `BOOL` (`u8`: `0` on initial press, non-zero on auto-repeat).
                    let is_repeat: u8 = unsafe { msg0(event, sel(c"isARepeat")) };
                    // SAFETY: `-modifierFlags` returns `NSEventModifierFlags` (`NSUInteger` / `usize`).
                    let flags: usize = unsafe { msg0(event, sel(c"modifierFlags")) };
                    self.shift_held = (flags & NS_EVENT_MODIFIER_FLAG_SHIFT) != 0;
                    self.held_keys |= held_key_bit(kc);
                    if is_repeat == 0 {
                        match kc {
                            VK_Q => input.should_close = true,
                            VK_ESCAPE => {
                                if self.cursor_locked {
                                    self.set_cursor_locked(false);
                                } else {
                                    input.should_close = true;
                                }
                            }
                            VK_TAB => {
                                if self.fps_capture_enabled || self.cursor_locked {
                                    let next_locked = !self.cursor_locked;
                                    if !next_locked || is_key != 0 {
                                        self.set_cursor_locked(next_locked);
                                    }
                                }
                            }
                            VK_SPACE => {
                                input.toggle_pause = true;
                                input.jump_pressed = true;
                            }
                            VK_R => input.reset_camera = true,
                            VK_D => input.toggle_diff_mode = true,
                            VK_V => input.toggle_denoise = true,
                            VK_H => input.toggle_hdr_boost = true,
                            VK_O => input.toggle_optimize = true,
                            VK_G => input.toggle_ground_mode = true,
                            VK_L => input.toggle_lens = true,
                            VK_T => input.cycle_time_of_day = true,
                            VK_X => input.toggle_xray = true,
                            VK_E => input.interact_pressed = true,
                            VK_1 => input.requested_spp = 1,
                            VK_2 => input.requested_spp = 2,
                            VK_4 => input.requested_spp = 4,
                            _ => {}
                        }
                    }
                }
                NS_EVENT_KEY_UP => {
                    // SAFETY: `-keyCode` returns macOS virtual key code (`u16`).
                    let kc: u16 = unsafe { msg0(event, sel(c"keyCode")) };
                    // SAFETY: `-modifierFlags` returns `NSEventModifierFlags` (`NSUInteger` / `usize`).
                    let flags: usize = unsafe { msg0(event, sel(c"modifierFlags")) };
                    self.shift_held = (flags & NS_EVENT_MODIFIER_FLAG_SHIFT) != 0;
                    self.held_keys &= !held_key_bit(kc);
                }
                NS_EVENT_FLAGS_CHANGED => {
                    // SAFETY: `-modifierFlags` returns `NSEventModifierFlags` (`NSUInteger` / `usize`).
                    let flags: usize = unsafe { msg0(event, sel(c"modifierFlags")) };
                    self.shift_held = (flags & NS_EVENT_MODIFIER_FLAG_SHIFT) != 0;
                }
                _ => {}
            }
            // Forward non-key events so macOS window dragging, resizing, and close button work,
            // while swallowing key-down/key-up so macOS never plays the system alert beep on WASD.
            if etype != NS_EVENT_KEY_DOWN && etype != NS_EVENT_KEY_UP {
                // SAFETY: Forwarding event to `NSApplication::sendEvent:`.
                unsafe { msg1::<Id, ()>(self.app, sel(c"sendEvent:"), event) };
                // SAFETY: Refresh key-window status after AppKit processes focus/activation events.
                is_key = unsafe { msg0(self.window, sel(c"isKeyWindow")) };
                if is_key == 0 && self.cursor_locked {
                    self.set_cursor_locked(false);
                }
            }
        }
        if input.should_close && self.cursor_locked {
            self.set_cursor_locked(false);
        }
        input.cursor_locked = self.cursor_locked;
        input.move_fwd = (self.held_keys & (HELD_KEY_W | HELD_KEY_UP)) != 0;
        input.move_back = (self.held_keys & (HELD_KEY_S | HELD_KEY_DOWN)) != 0;
        input.move_left = (self.held_keys & (HELD_KEY_A | HELD_KEY_LEFT)) != 0;
        input.move_right = (self.held_keys & (HELD_KEY_D | HELD_KEY_RIGHT)) != 0;
        input.move_up = (self.held_keys & (HELD_KEY_SPACE | HELD_KEY_E)) != 0;
        input.move_down = (self.held_keys & HELD_KEY_C) != 0;
        input.boost_held = self.shift_held;
        input
    }

    #[cfg(not(target_os = "macos"))]
    pub fn poll_events(&mut self) -> WindowInputState {
        WindowInputState { should_close: true, ..WindowInputState::default() }
    }

    /// Acquires the next 120 Hz `CAMetalDrawable`, optionally rebuilds the hardware TLAS in the
    /// same command buffer, encodes each [`RtComputePass`] sequentially in its own compute encoder
    /// (automatic Metal read-after-write texture/memory barriers between passes with zero CPU
    /// round-trips), presents the drawable, commits, and advances the triple-buffered frame ring.
    ///
    /// Waits ONLY on frame `N - 3` (`in_flight[ring_cursor]`) before reusing the ring slot so
    /// CPU and GPU run with zero pipeline bubble.
    #[cfg(target_os = "macos")]
    pub fn present_rt_passes(
        &mut self,
        metal: &MetalDevice,
        passes: &[RtComputePass<'_>],
        blases: &[&MetalAccelStruct],
        tlas_rebuild: Option<(&MetalAccelStruct, &MetalBuffer, usize, &MetalBuffer)>,
    ) -> Result<FramePresentTiming, SiliconError> {
        if passes.is_empty() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "present_rt_passes requires at least one compute pass",
            )));
        }

        for pass in passes {
            pass.validate()?;
        }
        let _pool = AutoreleasePool::new();
        let slot = self.ring_cursor;

        let last_gpu_elapsed_ns = match self.in_flight[slot].take() {
            Some(command) => command.wait_and_finish_optional_timing()?.gpu_elapsed_ns,
            None => 0,
        };

        // SAFETY: `-nextDrawable` acquires the next swapchain `id<CAMetalDrawable>` (paces to 120 Hz).
        let drawable: Id = unsafe { msg0(self.layer, sel(c"nextDrawable")) };
        if drawable.is_null() {
            return Ok(FramePresentTiming { last_gpu_elapsed_ns, presented: false });
        }
        // SAFETY: `-texture` returns the backing `id<MTLTexture>` of the drawable; sync live dimensions.
        let texture: Id = unsafe { msg0(drawable, sel(c"texture")) };
        if texture.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "CAMetalDrawable texture returned nil",
            )));
        }
        // SAFETY: `-width` and `-height` return `NSUInteger` (`usize`) on live `id<MTLTexture>`.
        let tex_w: usize = unsafe { msg0(texture, sel(c"width")) };
        let tex_h: usize = unsafe { msg0(texture, sel(c"height")) };
        if tex_w > 0 && tex_h > 0 {
            self.width_px = tex_w as u32;
            self.height_px = tex_h as u32;
        }

        // SAFETY: Creating ONE command buffer on `metal.raw_queue()` for TLAS + all compute passes.
        let cmd_buf: Id = unsafe { msg0(metal.raw_queue(), sel(c"commandBuffer")) };
        if cmd_buf.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "commandBuffer returned nil during present_rt_passes",
            )));
        }

        // 1. Rebuild hardware TLAS on GPU in the same command buffer (zero host round-trip!).
        if let Some((tlas, instance_buf, instance_count, scratch_buf)) = tlas_rebuild {
            metal.encode_tlas_rebuild_on_cmd_buf(
                cmd_buf,
                tlas,
                blases,
                instance_buf,
                instance_count,
                scratch_buf,
            )?;
        }

        // 2. Encode each compute pass in its own compute command encoder on `cmd_buf` so Metal
        // automatically synchronizes texture/buffer read-after-write hazards between passes.
        for pass in passes {
            // SAFETY: Creating compute command encoder on live `cmd_buf`.
            let enc: Id = unsafe { msg0(cmd_buf, sel(c"computeCommandEncoder")) };
            if enc.is_null() {
                return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                    "computeCommandEncoder returned nil during present_rt_passes",
                )));
            }
            let tg_size = MtlSize {
                width: pass.threadgroups[0],
                height: pass.threadgroups[1],
                depth: pass.threadgroups[2],
            };
            let tpg_size = MtlSize {
                width: pass.threads_per_tg[0],
                height: pass.threads_per_tg[1],
                depth: pass.threads_per_tg[2],
            };
            // SAFETY: Binding compiled pipeline state, buffers, read/write private textures,
            // optional swapchain drawable texture, optional TLAS + BLAS residency, and dispatching.
            unsafe {
                msg1::<Id, ()>(enc, sel(c"setComputePipelineState:"), pass.kernel.raw_pipeline());
                for &(buf_slot, buf) in pass.buffers {
                    msg3::<Id, usize, usize, ()>(
                        enc,
                        sel(c"setBuffer:offset:atIndex:"),
                        buf.raw_buffer(),
                        0,
                        buf_slot,
                    );
                }
                for &(tex_slot, tex) in pass.read_textures {
                    msg2::<Id, usize, ()>(
                        enc,
                        sel(c"setTexture:atIndex:"),
                        tex.raw_texture(),
                        tex_slot,
                    );
                }
                for &(tex_slot, tex) in pass.write_textures {
                    msg2::<Id, usize, ()>(
                        enc,
                        sel(c"setTexture:atIndex:"),
                        tex.raw_texture(),
                        tex_slot,
                    );
                }
                if let Some(out_tex_slot) = pass.bind_drawable_slot {
                    msg2::<Id, usize, ()>(enc, sel(c"setTexture:atIndex:"), texture, out_tex_slot);
                }
                if let Some((tlas_slot, tlas)) = pass.tlas {
                    msg2::<Id, usize, ()>(
                        enc,
                        sel(c"setAccelerationStructure:atBufferIndex:"),
                        tlas.raw_accel(),
                        tlas_slot,
                    );
                    for blas in blases {
                        msg2::<Id, usize, ()>(
                            enc,
                            sel(c"useResource:usage:"),
                            blas.raw_accel(),
                            MTL_RESOURCE_USAGE_READ,
                        );
                    }
                    msg2::<Id, usize, ()>(
                        enc,
                        sel(c"useResource:usage:"),
                        tlas.raw_accel(),
                        MTL_RESOURCE_USAGE_READ,
                    );
                }
                msg2::<MtlSize, MtlSize, ()>(
                    enc,
                    sel(c"dispatchThreadgroups:threadsPerThreadgroup:"),
                    tg_size,
                    tpg_size,
                );
                msg0::<()>(enc, sel(c"endEncoding"));
            }
        }

        // SAFETY: The drawable is live and all command encoders have ended.
        unsafe { msg1::<Id, ()>(cmd_buf, sel(c"presentDrawable:"), drawable) };
        // SAFETY: Transfer the uncommitted command to the ring for completion and release.
        self.in_flight[slot] = Some(unsafe { commit_command(cmd_buf, objc::monotonic_ns()) });
        self.ring_cursor = (slot + 1) % FRAME_RING_LEN;

        Ok(FramePresentTiming { last_gpu_elapsed_ns, presented: true })
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn present_rt_passes(
        &mut self,
        _metal: &MetalDevice,
        _passes: &[RtComputePass<'_>],
        _blases: &[&MetalAccelStruct],
        _tlas_rebuild: Option<(&MetalAccelStruct, &MetalBuffer, usize, &MetalBuffer)>,
    ) -> Result<FramePresentTiming, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "LiveMetalWindow presentation requires macOS",
        )))
    }

    /// Single-pass convenience wrapper around [`Self::present_rt_passes`]: acquires the next
    /// 120 Hz `CAMetalDrawable`, optionally rebuilds the hardware TLAS in the same command buffer,
    /// binds `frame.buffers`, `frame.tlas` at `frame.tlas_slot`, and `drawable.texture` at
    /// `frame.out_tex_slot`, dispatches `frame.kernel`, presents, and commits via the triple-buffered
    /// frame ring.
    pub fn present_rt_frame(
        &mut self,
        metal: &MetalDevice,
        frame: &RtFrameDesc<'_>,
    ) -> Result<FramePresentTiming, SiliconError> {
        let pass = RtComputePass {
            kernel: frame.kernel,
            buffers: frame.buffers,
            read_textures: &[],
            write_textures: &[],
            bind_drawable_slot: Some(frame.out_tex_slot),
            tlas: Some((frame.tlas_slot, frame.tlas)),
            threadgroups: frame.threadgroups,
            threads_per_tg: frame.threads_per_tg,
        };
        let rebuild = frame.tlas_rebuild.map(|(instance_buf, instance_count, scratch_buf)| {
            (frame.tlas, instance_buf, instance_count, scratch_buf)
        });
        self.present_rt_passes(metal, &[pass], frame.blases, rebuild)
    }
}

#[cfg(target_os = "macos")]
impl Drop for LiveMetalWindow {
    fn drop(&mut self) {
        let _pool = AutoreleasePool::new();
        if self.cursor_locked {
            self.set_cursor_locked(false);
        }
        // MetalInFlightCmd waits before releasing the retained command.
        for cmd in &mut self.in_flight {
            drop(cmd.take());
        }
        // SAFETY: Close owned `NSWindow*` and release `CAMetalLayer*` and `NSWindow*`.
        unsafe {
            msg0::<()>(self.window, sel(c"close"));
            release(self.layer);
            release(self.window);
        }
    }
}

impl MetalDevice {
    /// Executes an ordered sequence of hardware-RT / compute passes completely **headless**
    /// (zero `NSWindow`, zero `CAMetalLayer`, zero swapchain drawable) in a single Metal command
    /// buffer, optionally rebuilding the hardware TLAS first, and waits for GPU completion.
    ///
    /// Returns GPU execution time in nanoseconds. Any pass with `bind_drawable_slot.is_some()` is
    /// rejected with [`SiliconError::InvalidArgument`] (use `write_textures` or `buffers` instead).
    #[cfg(target_os = "macos")]
    pub fn dispatch_rt_passes_headless(
        &self,
        passes: &[RtComputePass<'_>],
        blases: &[&MetalAccelStruct],
        tlas_rebuild: Option<(&MetalAccelStruct, &MetalBuffer, usize, &MetalBuffer)>,
    ) -> Result<u64, SiliconError> {
        if passes.is_empty() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "dispatch_rt_passes_headless requires at least one compute pass",
            )));
        }
        for pass in passes {
            pass.validate()?;
            if pass.bind_drawable_slot.is_some() {
                return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                    "dispatch_rt_passes_headless does not support bind_drawable_slot",
                )));
            }
        }

        let _pool = AutoreleasePool::new();
        // SAFETY: Creating ONE command buffer on `self.raw_queue()` for TLAS + all headless passes.
        let cmd_buf: Id = unsafe { msg0(self.raw_queue(), sel(c"commandBuffer")) };
        if cmd_buf.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "commandBuffer returned nil during dispatch_rt_passes_headless",
            )));
        }

        if let Some((tlas, instance_buf, instance_count, scratch_buf)) = tlas_rebuild {
            self.encode_tlas_rebuild_on_cmd_buf(
                cmd_buf,
                tlas,
                blases,
                instance_buf,
                instance_count,
                scratch_buf,
            )?;
        }

        for pass in passes {
            // SAFETY: Creating compute command encoder on live `cmd_buf`.
            let enc: Id = unsafe { msg0(cmd_buf, sel(c"computeCommandEncoder")) };
            if enc.is_null() {
                return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                    "computeCommandEncoder returned nil during dispatch_rt_passes_headless",
                )));
            }
            let tg_size = MtlSize {
                width: pass.threadgroups[0],
                height: pass.threadgroups[1],
                depth: pass.threadgroups[2],
            };
            let tpg_size = MtlSize {
                width: pass.threads_per_tg[0],
                height: pass.threads_per_tg[1],
                depth: pass.threads_per_tg[2],
            };
            // SAFETY: Binding compiled pipeline state, buffers, read/write textures, optional TLAS
            // + BLAS residency, and dispatching compute threadgroups on `enc`.
            unsafe {
                msg1::<Id, ()>(enc, sel(c"setComputePipelineState:"), pass.kernel.raw_pipeline());
                for &(buf_slot, buf) in pass.buffers {
                    msg3::<Id, usize, usize, ()>(
                        enc,
                        sel(c"setBuffer:offset:atIndex:"),
                        buf.raw_buffer(),
                        0,
                        buf_slot,
                    );
                }
                for &(tex_slot, tex) in pass.read_textures {
                    msg2::<Id, usize, ()>(
                        enc,
                        sel(c"setTexture:atIndex:"),
                        tex.raw_texture(),
                        tex_slot,
                    );
                }
                for &(tex_slot, tex) in pass.write_textures {
                    msg2::<Id, usize, ()>(
                        enc,
                        sel(c"setTexture:atIndex:"),
                        tex.raw_texture(),
                        tex_slot,
                    );
                }
                if let Some((tlas_slot, tlas)) = pass.tlas {
                    msg2::<Id, usize, ()>(
                        enc,
                        sel(c"setAccelerationStructure:atBufferIndex:"),
                        tlas.raw_accel(),
                        tlas_slot,
                    );
                    for blas in blases {
                        msg2::<Id, usize, ()>(
                            enc,
                            sel(c"useResource:usage:"),
                            blas.raw_accel(),
                            MTL_RESOURCE_USAGE_READ,
                        );
                    }
                    msg2::<Id, usize, ()>(
                        enc,
                        sel(c"useResource:usage:"),
                        tlas.raw_accel(),
                        MTL_RESOURCE_USAGE_READ,
                    );
                }
                msg2::<MtlSize, MtlSize, ()>(
                    enc,
                    sel(c"dispatchThreadgroups:threadsPerThreadgroup:"),
                    tg_size,
                    tpg_size,
                );
                msg0::<()>(enc, sel(c"endEncoding"));
            }
        }

        // SAFETY: All command encoders have ended and this command is uncommitted.
        let command = unsafe { commit_command(cmd_buf, objc::monotonic_ns()) };
        Ok(command.wait_and_finish_optional_timing()?.gpu_elapsed_ns)
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn dispatch_rt_passes_headless(
        &self,
        _passes: &[RtComputePass<'_>],
        _blases: &[&MetalAccelStruct],
        _tlas_rebuild: Option<(&MetalAccelStruct, &MetalBuffer, usize, &MetalBuffer)>,
    ) -> Result<u64, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "headless Metal RT dispatch requires macOS",
        )))
    }
}
