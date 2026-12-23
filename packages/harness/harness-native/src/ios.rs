//! The phone's shell: UIKit in place of AppKit (src/window.rs is the Mac's). The app's core, its scenes and its
//! renderer are the same; UIKit only hands out what the system owns: a view whose layer is a `CAMetalLayer`, the
//! display's clock (`CADisplayLink`), touches and the keyboard.
//!
//! Touch: a tap is a click where the finger lifts (pointer down and up there); a finger that moves scrolls what is
//! under it, as a trackpad's precise wheel does (began, changed, ended), with no glide after it lifts yet. Typing: the
//! view is the first responder and a `UIKeyInput`, so the system keyboard's text goes to the app as committed text,
//! Return and Delete as their keys. The keyboard covers the view's foot: the view is as tall as what the keyboard
//! leaves, so the composer stands on it.
//!
//! Overlays that float in windows of their own on the Mac (menus, popovers, hover cards) are drawn over the frame in
//! the one view, as an offscreen shot lays them.
use crate::app::{App, Chrome, KeyMods, Wheel};
use crate::gpu::{self, Dest, Pass, Renderer};
use crate::term::{self, Button, KeyAction};
use objc2::rc::Retained;
use objc2::runtime::AnyClass;
use objc2::{ClassType, MainThreadMarker, MainThreadOnly, define_class, msg_send, sel};
use objc2_core_foundation::{CGPoint, CGRect, CGSize};
use objc2_core_graphics::{CGColorSpace, kCGColorSpaceExtendedSRGB};
use objc2_foundation::{NSNotification, NSNotificationCenter, NSObject, NSObjectProtocol, NSRunLoop, NSRunLoopCommonModes, NSSet, NSString, NSValue};
use objc2_metal::MTLCreateSystemDefaultDevice;
use objc2_quartz_core::{CADisplayLink, CAMetalLayer};
use objc2_ui_kit::{
    UIApplication, UIApplicationDelegate, UIEvent, UIKeyInput, UIResponder, UIScene, UISceneConnectionOptions, UISceneDelegate,
    UISceneSession, UITextInputTraits, UITouch, UIView, UIViewController, UIWindow, UIWindowScene, UIWindowSceneDelegate,
};
use core::cell::RefCell;
use std::sync::Arc;

/// How far a finger moves (points) before its touch is a scroll, not a tap.
const SLOP: f64 = 8.0;
/// NSEvent's scroll phases, which the app's wheel speaks: began, changed, ended.
const BEGAN: usize = 1;
const CHANGED: usize = 4;
const ENDED: usize = 8;
/// The Mac's virtual key codes for the two keys the system keyboard sends as keys: Return and Delete.
const KEY_RETURN: u16 = 36;
const KEY_DELETE: u16 = 51;

struct State {
    link: Retained<CADisplayLink>,
    app: App,
    renderer: Renderer,
    layer: Retained<CAMetalLayer>,
    window: Retained<UIWindow>,
    view: Retained<HarnessView>,
    last: Option<f64>,
    /// The touch in hand: where it began and was last (view points), and whether it has become a scroll.
    touch: Option<(CGPoint, CGPoint, bool)>,
    /// How much of the window's foot the keyboard covers, points.
    keyboard: f64,
}

impl Drop for State {
    fn drop(&mut self) {
        self.link.invalidate();
        // SAFETY: the main-thread state still retains this observer during unregistration.
        unsafe { NSNotificationCenter::defaultCenter().removeObserver(&self.view) };
    }
}

// The panic hook has run. Abort before reentering damaged state or unwinding
// through UIKit or dispatch, even if the payload's destructor would panic.
fn catch_callback<R>(body: impl FnOnce() -> R) -> R {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(body)) {
        Ok(value) => value,
        Err(_payload) => std::process::abort(),
    }
}

// Notifications may arrive on the posting thread. Reject them before accessing UIKit or TLS.
fn callback<R>(body: impl FnOnce() -> R) -> Option<R> {
    catch_callback(|| MainThreadMarker::new().map(|_| body()))
}

thread_local! {
    /// `main`'s grants from [`run`] until the scene's start takes them.
    static LAUNCH: RefCell<Option<crate::Grants>> = const { RefCell::new(None) };
    static STATE: RefCell<Option<State>> = const { RefCell::new(None) };
}

fn with<R>(f: impl FnOnce(&mut State) -> R) -> Option<R> {
    STATE.with(|s| s.try_borrow_mut().ok().and_then(|mut g| g.as_mut().map(f)))
}

define_class!(
    // SAFETY: UIView has no subclassing requirements beyond calling super's designated initialiser; no Drop.
    #[unsafe(super(UIView, UIResponder, NSObject))]
    #[thread_kind = MainThreadOnly]
    #[name = "HarnessView"]
    struct HarnessView;

    // SAFETY: UIView inherits NSObjectProtocol and we preserve its implementations.
    unsafe impl NSObjectProtocol for HarnessView {}

    impl HarnessView {
        /// The view's layer is the Metal layer the renderer presents into.
        // SAFETY: UIView.layerClass returns a non-null CALayer subclass.
        #[unsafe(method(layerClass))]
        fn layer_class() -> &'static AnyClass {
            catch_callback(|| CAMetalLayer::class())
        }

        /// It takes the keyboard.
        // SAFETY: UIResponder queries a BOOL with no arguments.
        #[unsafe(method(canBecomeFirstResponder))]
        fn can_become_first_responder(&self) -> bool {
            callback(|| true).unwrap_or(false)
        }

        /// The display's clock: one frame.
        // SAFETY: Our display link invokes this void selector with itself.
        #[unsafe(method(step:))]
        fn step(&self, _link: &CADisplayLink) {
            let _ = callback(|| {
                self.draw_frame();
            });
        }

        // SAFETY: UIKit passes a live touch set and an optional event for this void selector.
        #[unsafe(method(touchesBegan:withEvent:))]
        fn touches_began(&self, touches: &NSSet<UITouch>, _event: Option<&UIEvent>) {
            let _ = callback(|| {
                let Some(p) = self.point(touches) else { return };
                let _ = with(|st| {
                    st.touch = Some((p, p, false));
                    st.app.pointer_move(crate::narrow(p.x), crate::narrow(p.y), KeyMods::default());
                });
                // A touch anywhere brings the keyboard's owner back.
                let _ = self.becomeFirstResponder();
            });
        }

        // SAFETY: UIKit passes a live touch set and an optional event for this void selector.
        #[unsafe(method(touchesMoved:withEvent:))]
        fn touches_moved(&self, touches: &NSSet<UITouch>, _event: Option<&UIEvent>) {
            let _ = callback(|| {
                let Some(p) = self.point(touches) else { return };
                let _ = with(|st| {
                    let Some((from, last, scrolling)) = st.touch else { return };
                    let far = (p.x - from.x).hypot(p.y - from.y) > SLOP;
                    if !scrolling && !far {
                        return;
                    }
                    let phase = if scrolling { CHANGED } else { BEGAN };
                    st.touch = Some((from, p, true));
                    // The content follows the finger: natural scrolling's deltas.
                    let ev = Wheel { dx: crate::narrow(p.x - last.x), dy: crate::narrow(p.y - last.y), precise: true, phase, momentum: 0, inverted: true };
                    st.app.scroll_wheel(ev, KeyMods::default());
                });
            });
        }

        // SAFETY: UIKit passes a live touch set and an optional event for this void selector.
        #[unsafe(method(touchesEnded:withEvent:))]
        fn touches_ended(&self, touches: &NSSet<UITouch>, _event: Option<&UIEvent>) {
            let _ = callback(|| {
                let at = self.point(touches);
                let _ = with(|st| {
                    let Some((from, last, scrolling)) = st.touch.take() else { return };
                    let p = at.unwrap_or(last);
                    let m = KeyMods::default();
                    if scrolling {
                        st.app.scroll_wheel(Wheel { dx: 0.0, dy: 0.0, precise: true, phase: ENDED, momentum: 0, inverted: true }, m);
                    } else {
                        // A tap: a click where it began.
                        st.app.pointer_down(crate::narrow(from.x), crate::narrow(from.y), Button::Left, 1, m);
                        st.app.pointer_up(crate::narrow(p.x), crate::narrow(p.y), Button::Left, m);
                    }
                });
            });
        }

        // SAFETY: UIKit passes a live touch set and an optional event for this void selector.
        #[unsafe(method(touchesCancelled:withEvent:))]
        fn touches_cancelled(&self, _touches: &NSSet<UITouch>, _event: Option<&UIEvent>) {
            let _ = callback(|| {
                let _ = with(|st| {
                    if let Some((_, _, true)) = st.touch.take() {
                        st.app.scroll_wheel(Wheel { dx: 0.0, dy: 0.0, precise: true, phase: ENDED, momentum: 0, inverted: true }, KeyMods::default());
                    }
                });
            });
        }

        /// The keyboard came, went or changed size: the view ends where it begins.
        // SAFETY: The center supplies a live notification to this void selector.
        #[unsafe(method(keyboardChanged:))]
        fn keyboard_changed(&self, note: &NSNotification) {
            let _ = callback(|| {
                let Some(info) = note.userInfo() else { return };
                let key = NSString::from_str("UIKeyboardFrameEndUserInfoKey");
                let Some(value) = info.objectForKey(&key) else { return };
                let Some(value) = value.downcast_ref::<NSValue>() else { return };
                if !value.contains_encoding::<CGRect>() {
                    return;
                }
                // SAFETY: UIKit supplies CGRectValue for this encoding. Foundation's
                // get_rect sends the macOS rectValue selector instead.
                let end: CGRect = unsafe { msg_send![value, CGRectValue] };
                let _ = with(|st| {
                    let all = st.window.bounds();
                    if !end.origin.y.is_finite() || !all.size.height.is_finite() || all.size.height < 0.0 {
                        return;
                    }
                    st.keyboard = (all.size.height - end.origin.y).clamp(0.0, all.size.height);
                    fit(st);
                    st.app.poke();
                });
            });
        }
    }

    // SAFETY: All text trait methods are optional.
    unsafe impl UITextInputTraits for HarnessView {}

    // SAFETY: The three required text methods below use UIKit signatures on the main thread.
    unsafe impl UIKeyInput for HarnessView {
        // SAFETY: UIKeyInput expects a BOOL with no arguments.
        #[unsafe(method(hasText))]
        fn has_text(&self) -> bool {
            callback(|| true).unwrap_or(false)
        }

        // SAFETY: UIKeyInput supplies a non-null string for this void selector.
        #[unsafe(method(insertText:))]
        fn insert_text(&self, text: &NSString) {
            let _ = callback(|| {
                let text = text.to_string();
                let _ = with(|st| {
                    if text == "\n" {
                        st.app.key(&key(KEY_RETURN, "\r"));
                    } else {
                        st.app.commit_text(&text);
                    }
                });
            });
        }

        // SAFETY: UIKeyInput expects no arguments or return value.
        #[unsafe(method(deleteBackward))]
        fn delete_backward(&self) {
            let _ = callback(|| {
                let _ = with(|st| st.app.key(&key(KEY_DELETE, "")));
            });
        }
    }
);

/// The Metal view's frame in its window: under the status bar and the island, between the screen's rounded sides, and
/// down to the keyboard while it is up, else to the home indicator's strip.
fn fit(st: &mut State) {
    let all = st.window.bounds();
    let safe = st.window.safeAreaInsets();
    let foot = st.keyboard.max(safe.bottom);
    let want = CGRect::new(
        CGPoint::new(all.origin.x + safe.left, all.origin.y + safe.top),
        CGSize::new((all.size.width - safe.left - safe.right).max(1.0), (all.size.height - safe.top - foot).max(1.0)),
    );
    if st.view.frame() != want {
        st.view.setFrame(want);
    }
}

/// A key the system keyboard sends as a key, pressed with no modifiers.
fn key(code: u16, text: &str) -> term::KeyIn<'_> {
    term::KeyIn { code, text, unshifted: None, mods: KeyMods::default(), action: KeyAction::Press, composing: false }
}

impl HarnessView {
    /// Where the first of `touches` is, in the view's points.
    fn point(&self, touches: &NSSet<UITouch>) -> Option<CGPoint> {
        touches.anyObject().map(|t| t.locationInView(Some(self)))
    }

    /// One frame: the app steps and draws at the view's size, the renderer presents it.
    fn draw_frame(&self) {
        let now = objc2_quartz_core::CACurrentMediaTime();
        let _ = with(|st| {
            // The safe area moves with the device's turn: the view follows it.
            fit(st);
            let bounds = self.bounds();
            let scale = self.contentScaleFactor();
            let (w, h) = (crate::narrow(bounds.size.width), crate::narrow(bounds.size.height));
            let pixels = CGSize::new((bounds.size.width * scale).round(), (bounds.size.height * scale).round());
            let drawable_edge = 1.0..=16_384.0;
            if !w.is_finite() || !h.is_finite() || w < 1.0 || h < 1.0
                || !drawable_edge.contains(&pixels.width) || !drawable_edge.contains(&pixels.height)
            {
                return;
            }
            st.layer.setDrawableSize(pixels);
            let dt = crate::narrow(st.last.map_or(1.0 / 120.0, |l| (now - l).clamp(0.0, 0.1)));
            st.last = Some(now);
            // No title strip: the view begins under the status bar (`fit`).
            st.app.set_chrome(Chrome { strip: 0.0, title_x: 0.0 });
            st.app.set_screen([0.0, 0.0, w, h]);
            let renderer = &st.renderer;
            let draw = st.app.frame((w, h), crate::narrow(scale), dt, &mut |x, y, w, h, b| renderer.upload_atlas(x, y, w, h, b));
            // What floats in its own window on the Mac is drawn over the frame here, where layout placed it.
            let floats: Vec<crate::draw::Draw> = st
                .app
                .take_floats()
                .into_iter()
                .map(|mut f| {
                    f.draw.frame.view = draw.frame.view;
                    f.draw.frame.place = [0.0; 4];
                    f.draw
                })
                .collect(); // alloc: the frame's open overlays, none or one or two
            let Some(drawable) = st.layer.nextDrawable() else { return };
            let mut passes = Vec::with_capacity(1 + floats.len().min(64)); // alloc: the view's pass and one per open overlay
            passes.push(Pass { draw: &draw, dest: Dest::Drawable(drawable.clone()), over: false });
            passes.extend(floats.iter().map(|f| Pass { draw: f, dest: Dest::Drawable(drawable.clone()), over: true }));
            if let Err(e) = st.renderer.render_passes(&passes) {
                eprintln!("harness-native: {e}");
            }
        });
    }
}

define_class!(
    // SAFETY: UIResponder has no subclassing requirements; no Drop.
    #[unsafe(super(UIResponder, NSObject))]
    #[thread_kind = MainThreadOnly]
    #[name = "HarnessSceneDelegate"]
    struct SceneDelegate;

    // SAFETY: UIResponder inherits NSObjectProtocol unchanged.
    unsafe impl NSObjectProtocol for SceneDelegate {}

    // SAFETY: The connection callback matches UISceneDelegate and runs on the main thread.
    unsafe impl UISceneDelegate for SceneDelegate {
        /// The app's one scene connected: its window, the view, the app, and the display's clock.
        // SAFETY: UISceneDelegate supplies a scene, session and connection options for this void selector.
        #[unsafe(method(scene:willConnectToSession:options:))]
        fn will_connect(&self, scene: &UIScene, _session: &UISceneSession, _options: &UISceneConnectionOptions) {
            let _ = callback(|| {
                let mtm = self.mtm();
                let Some(scene) = scene.downcast_ref::<UIWindowScene>() else { return };
                if let Err(e) = start(mtm, scene) {
                    eprintln!("harness-native: {e}");
                    std::process::exit(1);
                }
            });
        }
    }

    // SAFETY: The scene delegate conforms to UISceneDelegate and all extra methods are optional.
    unsafe impl UIWindowSceneDelegate for SceneDelegate {}
);

define_class!(
    // SAFETY: UIResponder has no subclassing requirements; no Drop.
    #[unsafe(super(UIResponder, NSObject))]
    #[thread_kind = MainThreadOnly]
    #[name = "HarnessAppDelegate"]
    struct AppDelegate;

    // SAFETY: UIResponder inherits NSObjectProtocol unchanged.
    unsafe impl NSObjectProtocol for AppDelegate {}

    // SAFETY: UIApplicationDelegate adds only optional methods to this main-thread responder.
    unsafe impl UIApplicationDelegate for AppDelegate {}
);

/// The window, the view and the app for `scene`.
fn start(mtm: MainThreadMarker, scene: &UIWindowScene) -> Result<(), String> {
    let window = UIWindow::initWithWindowScene(UIWindow::alloc(mtm), scene);
    let bounds = window.bounds();
    // SAFETY: UIView's designated initialiser, on a fresh allocation of its subclass.
    let view: Option<Retained<HarnessView>> = unsafe { msg_send![HarnessView::alloc(mtm), initWithFrame: bounds] };
    let view = view.ok_or("HarnessView initialization returned nil")?;
    let alloc = LAUNCH
        .with(|l| l.borrow().as_ref().map(|g| g.alloc))
        .ok_or_else(|| "harness-native: the scene connected without main's grants (ios::run hands them over)".to_owned())?;
    let renderer = Renderer::compiled(MTLCreateSystemDefaultDevice().ok_or("no Metal device")?, alloc)
        .map_err(|e| format!("{}", blaze_text::Shown(&e)))?;
    let layer = view.layer().downcast::<CAMetalLayer>()
        .map_err(|layer| format!("HarnessView needs a CAMetalLayer, got {:?}", layer.class().name()))?;
    layer.setDevice(Some(&**renderer.device()));
    layer.setPixelFormat(gpu::PIXEL_FORMAT);
    layer.setMaximumDrawableCount(3);
    // SAFETY: kCGColorSpaceExtendedSRGB is a valid static colour space name.
    layer.setColorspace(CGColorSpace::with_name(Some(unsafe { kCGColorSpaceExtendedSRGB })).as_deref());
    let controller = UIViewController::new(mtm);
    // A plain root view, in the app's ground, holds the Metal view, so the Metal view can keep to the safe area and end
    // above the keyboard.
    let root = controller.view().ok_or("UIViewController returned no root view")?;
    root.setBackgroundColor(Some(&objc2_ui_kit::UIColor::colorWithRed_green_blue_alpha(0.039, 0.043, 0.051, 1.0)));
    root.addSubview(&view);
    window.setRootViewController(Some(&controller));
    window.makeKeyAndVisible();

    let wake: crate::app::Wake = Arc::new(|| {
        dispatch2::DispatchQueue::main().exec_async(|| {
            let _ = callback(|| with(|st| st.app.poke()));
        });
    });
    let grants = LAUNCH
        .with(|l| l.borrow_mut().take())
        .ok_or_else(|| "harness-native: the scene connected without main's grants (ios::run hands them over)".to_owned())?;
    let mut app = App::new(wake, grants)?;
    app.set_gpu_clock(renderer.gpu_clock());
    app.set_media(renderer.media());
    // A phone has no room for the tree beside the chat: it starts folded.
    app.fold_sidebar_now();
    // No vibrancy under the Metal view here: the sidebar's ground is drawn opaque.
    app.opaque_sidebar();
    if let Err(e) = app.start_sound() {
        eprintln!("harness-native: sound: {e}");
    }
    // SAFETY: step: accepts a CADisplayLink and returns void. State owns both before scheduling.
    let link = unsafe { CADisplayLink::displayLinkWithTarget_selector(&view, sel!(step:)) };
    let state = State { link, app, renderer, layer, window, view, last: None, touch: None, keyboard: 0.0 };
    // SAFETY: both the main loop and its common modes constant live throughout registration.
    unsafe { state.link.addToRunLoop_forMode(&NSRunLoop::mainRunLoop(), NSRunLoopCommonModes) };
    let name = NSString::from_str("UIKeyboardWillChangeFrameNotification");
    // SAFETY: keyboardChanged: accepts a notification and returns void. State unregisters before releasing the view.
    unsafe {
        NSNotificationCenter::defaultCenter().addObserver_selector_name_object(&state.view, sel!(keyboardChanged:), Some(&name), None);
    }
    let _ = state.view.becomeFirstResponder();
    STATE.with(|s| *s.borrow_mut() = Some(state));
    Ok(())
}

/// Run the app on `grants`: UIKit's main loop, which makes the scene's delegate (Info.plist names it) and with it the
/// window. UIKit makes the delegates by class name, with no way to hand them a value, so the grants wait in the
/// main thread's `LAUNCH` cell until the scene takes them (a driver's capture, as `STATE` is).
pub fn run(grants: crate::Grants) -> ! {
    let Some(mtm) = MainThreadMarker::new() else {
        eprintln!("harness-native: UIKit must start on the main thread");
        std::process::exit(1);
    };
    LAUNCH.with(|l| *l.borrow_mut() = Some(grants));
    // The classes UIKit makes by name exist before it asks for them.
    let _ = (SceneDelegate::class(), HarnessView::class());
    let delegate = NSString::from_class(AppDelegate::class());
    UIApplication::main(None, Some(&delegate), mtm)
}
