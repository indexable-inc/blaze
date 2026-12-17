//! The window tucked away (the live step line's `tuck` button, scene/widgets/steps.flecs): the main window is ordered
//! out and the turn's pixel-art item floats alone at the screen's top right corner, in a small panel over every
//! window and Space, still moving as the step changes (harness-native-render's block.rs, the picture the transcript
//! draws). When the turn ends the item becomes a cup of tea (or a cross, on an error) and hops; a press on it, or the
//! Dock icon, brings the window back on that chat.
//!
//! The panel is AppKit's alone: a layer-backed view whose layer holds the item's picture as an image, texels
//! unfiltered, on a solid plate with one hairline (the app's rule for what floats). No Metal: the display link is
//! paused while the window is out of sight, and a timer here steps the picture a dozen times a second.
use objc2::rc::Retained;
use objc2::{MainThreadMarker, MainThreadOnly, Message, define_class, msg_send};
use objc2_app_kit::{
    NSBackingStoreType, NSColor, NSEvent, NSPanel, NSResponder, NSView, NSWindow, NSWindowAnimationBehavior,
    NSWindowCollectionBehavior, NSWindowStyleMask,
};
use objc2_core_foundation::{CFData, CFType};
use objc2_core_graphics::{
    CGBitmapInfo, CGColorRenderingIntent, CGColorSpace, CGDataProvider, CGImage, CGImageAlphaInfo,
};
use objc2_foundation::{NSObject, NSObjectProtocol, NSPoint, NSRect, NSSize, NSString, NSTimer};
use objc2_quartz_core::{CALayer, CATransaction, kCAFilterNearest};

use harness_native_render::block;

/// Points a texel of the item is drawn at, the plate's padding round it, and its gap from the screen's corner.
const TEXEL: f64 = 3.0;
const PAD: f64 = 7.0;
const MARGIN: f64 = 14.0;
/// Steps of the picture a second.
const HZ: f64 = 12.0;
/// How far the item hops (points up) at each step after its turn ends well, and how far it shakes (points across)
/// after it ends on an error; then it rests.
const HOP: [f64; 14] = [0.0, 4.0, 7.0, 8.0, 7.0, 4.0, 0.0, 0.0, 3.0, 5.0, 3.0, 0.0, 2.0, 0.0];
const SHAKE: [f64; 8] = [-3.0, 3.0, -3.0, 3.0, -2.0, 2.0, -1.0, 0.0];

define_class!(
    // SAFETY: NSView has no subclassing requirements beyond calling super's designated initialiser; no Drop.
    #[unsafe(super(NSView, NSResponder, NSObject))]
    #[thread_kind = MainThreadOnly]
    #[name = "HarnessMiniView"]
    pub struct MiniView;

    // SAFETY: NSView inherits NSObject's implementation of every protocol method.
    unsafe impl NSObjectProtocol for MiniView {}

    impl MiniView {
        /// A press while another app is in front acts at once.
        // SAFETY: NSView's acceptsFirstMouse: takes a nullable event and returns BOOL.
        #[unsafe(method(acceptsFirstMouse:))]
        fn accepts_first_mouse(&self, _event: Option<&NSEvent>) -> bool {
            super::callback(|| true)
        }

        // SAFETY: NSResponder's mouseDown: takes an NSEvent and returns void.
        #[unsafe(method(mouseDown:))]
        fn mouse_down(&self, _event: Option<&NSEvent>) {
            super::callback(|| {
                // Closing the panel can release its content view during this call.
                let _view = self.retain();
                super::untuck();
            });
        }
    }
);

// The run loop retains a scheduled timer even if panel construction unwinds.
struct StepTimer(Retained<NSTimer>);

impl Drop for StepTimer {
    fn drop(&mut self) {
        self.0.invalidate();
    }
}

/// The tucked-away window's item, floating.
pub struct Mini {
    _timer: StepTimer,
    panel: Retained<NSPanel>,
    plate: Retained<CALayer>,
    art: Retained<CALayer>,
    /// The chat it stands for.
    pub sid: u64,
    /// Where it rests (screen points, AppKit's: from the bottom left).
    home: NSPoint,
    /// When it was shown and when its turn ended (media time), and the step last drawn with its item.
    since: f64,
    ended: Option<f64>,
    drawn: Option<(u64, &'static str)>,
}

impl Mini {
    /// The item for chat `sid`, shown at the top right of `window`'s screen; `timer` steps it.
    pub fn show(mtm: MainThreadMarker, window: &NSWindow, sid: u64, timer: Retained<NSTimer>, now: f64) -> Option<Self> {
        let timer = StepTimer(timer);
        let Ok(edge) = u32::try_from(block::SIDE) else {
            eprintln!("harness-native: mini: picture edge exceeds u32");
            return None;
        };
        let side = f64::from(edge) * TEXEL + PAD * 2.0;
        let rect = NSRect::new(NSPoint::new(0.0, 0.0), NSSize::new(side, side));
        let panel = NSPanel::initWithContentRect_styleMask_backing_defer(
            NSPanel::alloc(mtm),
            rect,
            NSWindowStyleMask::Borderless | NSWindowStyleMask::NonactivatingPanel,
            NSBackingStoreType::Buffered,
            false,
        );
        // SAFETY: this struct keeps its own reference; AppKit must not release it on close as well.
        unsafe { panel.setReleasedWhenClosed(false) };
        panel.setOpaque(false);
        panel.setBackgroundColor(Some(&NSColor::clearColor()));
        panel.setHasShadow(true);
        panel.setHidesOnDeactivate(false);
        panel.setAnimationBehavior(NSWindowAnimationBehavior::None);
        // Over every window (NSFloatingWindowLevel) on every Space, and out of the window cycle.
        panel.setLevel(3);
        panel.setCollectionBehavior(
            NSWindowCollectionBehavior::CanJoinAllSpaces
                | NSWindowCollectionBehavior::Stationary
                | NSWindowCollectionBehavior::IgnoresCycle
                | NSWindowCollectionBehavior::FullScreenAuxiliary,
        );
        // SAFETY: MiniView has no ivars and inherits NSView's designated NSRect initializer.
        let view: Option<Retained<MiniView>> = unsafe { msg_send![MiniView::alloc(mtm), initWithFrame: rect] };
        let view = view?;
        view.setWantsLayer(true);
        view.setToolTip(Some(&NSString::from_str("Bring the window back")));
        // The plate: the app's ground, solid, one hairline, the radius of what floats.
        let plate = CALayer::new();
        plate.setFrame(rect);
        plate.setCornerRadius(8.0);
        plate.setBorderWidth(1.0);
        plate.setBackgroundColor(Some(&NSColor::colorWithSRGBRed_green_blue_alpha(0.039, 0.043, 0.051, 0.96).CGColor()));
        let art = CALayer::new();
        art.setFrame(NSRect::new(NSPoint::new(PAD, PAD), NSSize::new(side - PAD * 2.0, side - PAD * 2.0)));
        // SAFETY: kCAFilterNearest is a valid static filter name: texels are shown as squares, never smoothed.
        art.setMagnificationFilter(unsafe { kCAFilterNearest });
        plate.addSublayer(&art);
        // Do not hide the main window if the return button cannot be drawn.
        view.layer()?.addSublayer(&plate);
        panel.setContentView(Some(&view));
        let room = window.screen().map_or(rect, |s| s.visibleFrame());
        let home = NSPoint::new(room.origin.x + room.size.width - side - MARGIN, room.origin.y + room.size.height - side - MARGIN);
        panel.setFrameOrigin(home);
        let mut mini = Self { panel, plate, art, _timer: timer, sid, home, since: now, ended: None, drawn: None };
        mini.step(now, "think", true);
        mini.panel.orderFrontRegardless();
        Some(mini)
    }

    /// The picture at `now`: item `face`, moving; once its turn no longer `running`, hopping (or, for `fail`, shaking)
    /// from where it stood, then at rest, its hairline in the ending's colour.
    pub fn step(&mut self, now: f64, face: &'static str, running: bool) {
        match (running, self.ended) {
            (false, None) => self.ended = Some(now),
            // Another turn began while it was away.
            (true, Some(_)) => self.ended = None,
            (false, Some(_)) | (true, None) => {}
        }
        let at = crate::whole((now - self.since) * HZ);
        if self.drawn == Some((at, face)) {
            return;
        }
        self.drawn = Some((at, face));
        let k = self.ended.map(|e| usize::try_from(crate::whole((now - e) * HZ)).unwrap_or(usize::MAX));
        let (dx, dy) = match (k, face) {
            (Some(k), "fail") => (SHAKE.get(k).copied().unwrap_or(0.0), 0.0),
            (Some(k), _) => (0.0, HOP.get(k).copied().unwrap_or(0.0)),
            (None, _) => (0.0, 0.0),
        };
        self.panel.setFrameOrigin(NSPoint::new(self.home.x + dx, self.home.y + dy));
        let edge = match (self.ended.is_some(), face) {
            (true, "fail") => (0.94, 0.43, 0.43, 0.9),
            (true, _) => (0.59, 0.75, 0.43, 0.9),
            (false, _) => (1.0, 1.0, 1.0, 0.14),
        };
        // No implicit animation: a layer's change lands at once, as everything in the app does.
        struct Commit;
        impl Drop for Commit {
            fn drop(&mut self) {
                CATransaction::commit();
            }
        }
        CATransaction::begin();
        let _commit = Commit;
        CATransaction::setDisableActions(true);
        self.plate.setBorderColor(Some(&NSColor::colorWithSRGBRed_green_blue_alpha(edge.0, edge.1, edge.2, edge.3).CGColor()));
        self.draw(&block::picture(face, crate::narrow(now - self.since)));
    }

    /// `texels` (the item's side squared, straight RGBA) as the art layer's image.
    fn draw(&self, texels: &[u8]) {
        let n = block::SIDE;
        // CoreGraphics takes premultiplied alpha.
        if texels.len() != n * n * 4 {
            eprintln!("harness-native: mini: expected {n} by {n} RGBA8 texels, got {} bytes", texels.len());
            return;
        }
        let mut buf = texels.to_vec(); // alloc: one small picture a step
        for pixel in buf.chunks_exact_mut(4) {
            if let [r, g, b, alpha] = pixel {
                let a = u16::from(*alpha);
                for channel in [r, g, b] {
                    *channel = u8::try_from(u16::from(*channel) * a / 255).unwrap_or(u8::MAX);
                }
            }
        }
        let Some(space) = CGColorSpace::new_device_rgb() else { return };
        let data = CFData::from_bytes(&buf);
        let Some(provider) = CGDataProvider::with_cf_data(Some(&data)) else { return };
        // SAFETY: the provider owns n complete rows of premultiplied RGBA8.
        // CGImage retains it and a null decode pointer selects the default mapping.
        let image = unsafe {
            CGImage::new(
                n, n, 8, 32, n * 4, Some(&space), CGBitmapInfo(CGImageAlphaInfo::PremultipliedLast.0),
                Some(&provider), core::ptr::null(), false, CGColorRenderingIntent::RenderingIntentDefault,
            )
        };
        let Some(image) = image else { return };
        let contents: &CFType = &image;
        // SAFETY: CALayer accepts and retains CGImage contents before our reference drops.
        unsafe { self.art.setContents(Some(contents.as_ref())) };
    }

    /// Gone: its timer stopped, its panel closed.
    pub fn close(self) {
        drop(self);
    }
}

impl Drop for Mini {
    fn drop(&mut self) {
        self.panel.orderOut(None);
        self.panel.close();
    }
}
