//! Offscreen frames to a PNG (`HARNESS_NATIVE_SHOT=<path>`): the same App and Renderer as the window, drawn into a texture
//! and read back, after the daemon has had a moment to send its list and the selected terminal's screen.
//! Point `HARNESS_NATIVE_SHOT_FIXTURE` at a recorded world to replay it. Use `HARNESS_NATIVE_GALLERY=1`
//! for examples or `HARNESS_NATIVE_SHOT_HOVER=x,y,t` to hover at time `t` in seconds.
//! `HARNESS_NATIVE_SHOT_BACKING` sets the display scale (default 2) and `HARNESS_NATIVE_SHOT_ZOOM` the cmd-= steps.
//! `HARNESS_NATIVE_SHOT_HEADROOM` draws for a display with that EDR headroom (default 1, SDR: the PNG is what it was);
//! the PNG clips past white, so `HARNESS_NATIVE_SHOT_PFM=<path>` also writes the frame as it is, float RGB (a PFM of the
//! extended sRGB-encoded, premultiplied values) and logs its brightest value.
//!
//! A driver over Metal and the app: every variable it reads comes from the config `main` read once (src/config.rs).
use crate::app::App;
use crate::config::Var;
use crate::gpu::{Dest, MAX_FRAME_PIXELS, Pass, Renderer};
use std::sync::Arc;
use std::time::{Duration, Instant};

fn due<T>(event: &mut Option<T>, now: f32, at: impl FnOnce(&T) -> f32) -> Option<T> {
    if event.as_ref().is_some_and(|e| now >= at(e)) { event.take() } else { None }
}

fn nums(s: &str) -> impl Iterator<Item = f32> + '_ {
    s.split(',').filter_map(|n| n.trim().parse::<f32>().ok())
}

/// A shot to `path`, of the app on `grants`.
pub fn run(path: &str, grants: crate::Grants) -> Result<(), String> {
    let _main = objc2::MainThreadMarker::new().ok_or("offscreen rendering requires the main thread")?;
    // What the shot itself reads; the app keeps its own (the same values).
    let cfg = grants.config.clone();
    // HARNESS_NATIVE_SHOT_BACKING: device pixels a point (2, a Retina display, unless set; 1 for a standard one).
    let backing = cfg.parsed::<f32>(Var::ShotBacking).filter(|b| *b > 0.0).unwrap_or(2.0);
    let (w, h) = (1280.0_f32, 800.0_f32);
    // Reject empty or oversized Metal textures before the renderer tries to allocate them.
    let edge = |points: f32| usize::try_from(crate::whole(f64::from(points * backing)))
        .map_err(|e| format!("HARNESS_NATIVE_SHOT_BACKING={backing}: invalid texture edge: {e}"));
    let (width, height) = (edge(w)?, edge(h)?);
    if !(1..=16_384).contains(&width) || !(1..=16_384).contains(&height)
        || width.checked_mul(height).map_or(true, |n| n > MAX_FRAME_PIXELS)
    {
        return Err(format!("HARNESS_NATIVE_SHOT_BACKING={backing}: invalid texture size {width}x{height} (maximum edge 16384, {MAX_FRAME_PIXELS} pixels)"));
    }
    let mut renderer =
        Renderer::compiled(objc2_metal::MTLCreateSystemDefaultDevice().ok_or("no Metal device")?, grants.alloc)
            .map_err(|e| format!("{}", blaze_text::Shown(&e)))?;
    let mut app = App::new(Arc::new(|| {}), grants)?;
    // The edits saved through the world api (src/world_api.rs), as a launch applies them.
    app.replay_world();
    // No window, so no vibrancy behind the sidebar: its ground is drawn opaque.
    app.opaque_sidebar();
    app.persist = false;
    // The canvas is the screen: a windowed overlay is kept on it, as the window keeps one on its screen.
    app.set_screen([0.0, 0.0, w, h]);
    app.set_gpu_clock(renderer.gpu_clock());
    app.set_media(renderer.media());
    // HARNESS_NATIVE_GALLERY=1: the layout-vocabulary examples instead of the app's view (a 32-point title strip as inset);
    // `prims`: the primitives gallery.
    // `genui`: one generative-UI cell's tree (HARNESS_NATIVE_GENUI=<tree.json>), drawn as a chat card draws it.
    let mut genui = None;
    if let Some(g) = cfg.get(Var::Gallery) {
        if g == "genui" {
            genui = Some((crate::gallery::load_genui(&app, 32.0)?, crate::gallery::genui_tree(&cfg, app.shared())?));
            crate::gallery::genui_cells(&cfg, app.shared())?;
        } else {
            crate::gallery::load(&app, 32.0, g == "prims")?;
        }
    }
    // HARNESS_NATIVE_APPEARANCE=light: the light appearance (the window follows the system's or NSApp's).
    app.dark = !cfg.is(Var::Appearance, "light");
    // HARNESS_NATIVE_SHOT_REDUCE_MOTION: drawn under Reduce Motion, as the window is when AppKit asks for it: Kip rests
    // still, blinking only, so two builds' frames of him compare pixel for pixel (packages/gpu-emit/shaders.md, "Verifying
    // the port").
    if cfg.is_set(Var::ShotReduceMotion) {
        app.set_reduce_motion(true);
    }
    // HARNESS_NATIVE_SHOT_HEADROOM=h: a display with h times SDR white of room (an XDR screen at full brightness: 16).
    if let Some(h) = cfg.parsed::<f32>(Var::ShotHeadroom) {
        app.headroom = harness_native_render::hdr::Headroom { current: h, potential: h, reference: 0.0 };
    }
    // HARNESS_NATIVE_SHOT_WORKING: every session row and every run row shows at work, with nothing really at work.
    app.shot_working = cfg.is_set(Var::ShotWorking);
    if cfg.is(Var::Sidebar, "0") {
        app.fold_sidebar_now();
    }
    // A title-bar strip as tall as AppKit's (Tahoe's, 32 points), so the shot lays the window out as the window does.
    app.set_chrome(crate::app::Chrome { strip: 32.0, title_x: 0.0 });
    // `1` opens the palette empty; anything else opens it with that query typed.
    if let Some(q) = cfg.get(Var::ShotPalette) {
        app.open_palette();
        if q != "1" {
            app.palette_query(q);
        }
    }
    // HARNESS_NATIVE_SHOT_OPEN `<url>|<path>`: opened as a press on a link to it would (the browser pane on the right).
    if let Some(t) = cfg.get(Var::ShotOpen) {
        app.open_target(t, false);
    }
    // HARNESS_NATIVE_SHOT_LEARN <screen>: Learn, the home, at one screen of its demo course (src/app/learn.rs
    // shot_learn names them), with no session selected.
    if let Some(screen) = cfg.get(Var::ShotLearn) {
        app.shot_learn(screen)?;
    }
    // HARNESS_NATIVE_SHOT_FIXTURE <json>: a recorded world (the daemon's list and runs, chats' events) instead of the
    // daemon's (App::shot_fixture); run with a private HARNESS_HOME and no daemon.
    if let Some(f) = cfg.get(Var::ShotFixture) {
        app.shot_fixture(f)?;
    }
    // A session id, a run (`r12`) or one of its stages (`r12.0`).
    if let Some(s) = cfg.get(Var::ShotSelect) {
        if s == "archive" {
            app.select_archive_later();
        } else if let Some(run) = s.strip_prefix('r') {
            let (n, k) = run.split_once('.').map_or((run, None), |(n, k)| (n, k.parse().ok()));
            if let Ok(n) = n.parse() {
                app.select_run(n, k);
            }
        } else if let Ok(sid) = s.parse() {
            app.select_session(sid);
            // HARNESS_NATIVE_SHOT_CHAT_MENU `model|effort|all`: that chat's model and effort picker open on that menu.
            if let Some(page) = cfg.get(Var::ShotChatMenu) {
                app.shot_chat_pick(sid, page);
            }
        }
    }
    // HARNESS_NATIVE_SHOT_PLAN `5h=0.08,week=0.79` (a `!` after a share: refused): every chat's status bar shows that plan
    // as if its agent had reported it (src/app/chat/plan.rs), so a shot shows the plan meter before any agent has.
    if let Some(spec) = cfg.get(Var::ShotPlan) {
        app.set_shot_plan(spec)?;
    }
    // HARNESS_NATIVE_SHOT_CHROME `strip,title_x`: a title-bar strip as the window would report it (points), so the title
    // bar and its subtitle show; HARNESS_NATIVE_SHOT_UNFOCUSED: drawn as a window that is not key (the title dimmed).
    let pair = |s: &str| {
        let mut v = nums(s);
        let fields = [v.next()?, v.next()?];
        v.next().is_none().then_some(fields)
    };
    if let Some([strip, title_x]) = cfg.get(Var::ShotChrome).and_then(pair) {
        app.set_chrome(crate::app::Chrome { strip, title_x });
    }
    if cfg.is_set(Var::ShotUnfocused) {
        app.focused = false;
    }
    // HARNESS_NATIVE_SHOT_ZOOM: steps of cmd-= (negative: cmd--) from the default zoom.
    let zoom: i32 = cfg.parsed(Var::ShotZoom).unwrap_or(0);
    for _ in 0..zoom.unsigned_abs() {
        let before = app.zoom();
        app.step_zoom(zoom.signum());
        if app.zoom() == before {
            break;
        }
    }
    let secs: f32 = cfg.parsed(Var::ShotSecs).unwrap_or(2.5);
    if !secs.is_finite() || secs < 0.0 {
        return Err(format!("HARNESS_NATIVE_SHOT_SECS={secs}: expected a finite, nonnegative duration"));
    }
    // Pointer input (window points): clicks `x,y;x,y` one every 0.4 s from 1 s in, and a drag `x0,y0,x1,y1` at 0.8 s (or at
    // `x0,y0,x1,y1,t` seconds): pressed, moved in 8 steps, a frame drawn mid-drag, then let go.
    let triple = |s: &str| {
        let mut v = nums(s);
        let fields = (v.next()?, v.next()?, v.next()?, v.next());
        v.next().is_none().then_some(fields)
    };
    let quad = |s: &str| {
        let mut v = nums(s);
        let fields = (v.next()?, v.next()?, v.next()?, v.next()?, v.next());
        v.next().is_none().then_some(fields)
    };
    let mut clicks = cfg
        .get(Var::ShotClick)
        .unwrap_or_default()
        .split(';')
        .filter_map(pair)
        .enumerate()
        .map(|(i, [x, y])| (1.0 + 0.4 * crate::unsigned_f32(u64::try_from(i).unwrap_or(u64::MAX)), x, y))
        .peekable();
    let mut drag = cfg.get(Var::ShotDrag).and_then(quad);
    let mut up_next = false;
    // HARNESS_NATIVE_SHOT_HOVER `x,y,t`: the pointer moves to (x, y) at t seconds (a hover mid-spring for a shot just after).
    // Several as `x,y,t;x,y,t`, each logged with the pointer's shape it resolves to a frame later (src/app/pointer.rs).
    let mut hovers = cfg
        .get(Var::ShotHover)
        .unwrap_or_default()
        .split(';')
        .filter_map(|s| {
            let (x, y, t, extra) = triple(s)?;
            extra.is_none().then_some([x, y, t])
        })
        .peekable();
    let mut hovered: Option<(f32, f32)> = None;
    // HARNESS_NATIVE_SHOT_ROW_MENU `x,y,t[,ctrl]`: a right press on the sidebar row at (x, y) (window points) at t seconds
    // (with a fourth value of 1, a control-click instead), handed on as the window hands one: that row's menu opens at the
    // point (src/app/row_menu.rs), and what it offers is logged. HARNESS_NATIVE_SHOT_KEY `none+down,t` then moves its
    // highlight, `none+return,t` runs it, `none+escape,t` closes it.
    let mut row_menu = cfg.get(Var::ShotRowMenu).and_then(triple);
    // HARNESS_NATIVE_SHOT_KEY `k,t`: Command-k at t seconds, into this offscreen app only (`w,2.4`: archive the selected
    // object, which kills its session). With a `+`, the keys as a binding names them: `cmd+shift+t,1.5`, `none+down,2`
    // (`none+` a key with no modifiers: a tree arrow, the palette's Return), dispatched as the window would.
    // A Command key bound to an Edit selector (cmd+c, cmd+x, cmd+v) runs what the window's responder would (see `press`).
    // HARNESS_NATIVE_SHOT_TYPE `text,t`: `text` typed at t seconds, into this offscreen app only (the palette's query
    // when it is open, the Archive's search when it has the keyboard).
    let mut typed = cfg.get(Var::ShotType).and_then(|s| {
        s.rsplit_once(',').and_then(|(k, t)| Some((k.to_owned(), t.trim().parse::<f32>().ok()?)))
    });
    // Several as `k,t;k,t` (rapid cmd+] presses).
    let mut keys = cfg
        .get(Var::ShotKey)
        .unwrap_or_default()
        .split(';')
        .filter_map(|s| {
            s.split_once(',').and_then(|(k, t)| Some((k, t.trim().parse::<f32>().ok()?)))
        })
        .peekable();
    // HARNESS_NATIVE_SHOT_COPY `t`: Command-C at t seconds, as the window's copy: does, into this offscreen app only: what it
    // copies is logged, never put on the pasteboard, and what it took pulses (with HARNESS_NATIVE_SHOT_SEQ, mid-pulse).
    let mut copy_at = cfg.parsed::<f32>(Var::ShotCopy);
    // HARNESS_NATIVE_SHOT_SEQ `t0,t1`: every frame from t0 to t1 seconds also written, as `<path>-<ms>.png` (time is then
    // counted in frames of 1/60 s, so a slow readback does not skip animation).
    let seq = cfg.get(Var::ShotSeq).and_then(pair);
    let mut frames = 0u32;
    // A replay of explicit live world calls for visual checks (the same typed API as the native window).
    // HARNESS_NATIVE_SHOT_CALLS names JSON [{at: seconds, call: <world_api::Call>}]; these are never journaled.
    // Read strictly (serde's `deny_unknown_fields`); `at` a number, an integer too (serde's f32 took one).
    struct ShotCall { at: f32, call: crate::world_api::Call }
    impl blaze_data::FromValue<crate::proto::H> for ShotCall {
        fn from_value(c: &blaze_data::Cursor<'_, '_, crate::proto::H>) -> Result<Self, blaze_data::ShapeError<crate::proto::H>> {
            c.fields(|f| {
                let seconds = f.cursor("at")?.f64_or_int()?;
                // Keep out-of-range values invalid for the duration check below.
                let at = if seconds.abs() <= f64::from(f32::MAX) { crate::narrow(seconds) } else { f32::NAN };
                Ok::<_, blaze_data::ShapeError<crate::proto::H>>(ShotCall { at, call: f.take("call")? })
            })
        }
    }
    let calls = match cfg.get(Var::ShotCalls) {
        Some(path) => {
            let size = std::fs::metadata(&path).map_err(|e| format!("shot calls {path}: {e}"))?.len();
            if size > 1024 * 1024 { return Err(format!("shot calls {path} exceeds 1 MiB")); }
            let source = std::fs::read(&path).map_err(|e| format!("shot calls {path}: {e}"))?;
            let mut calls: Vec<ShotCall> = blaze_json::from_slice_in(&source, blaze_json::Limits::SHIPPED, app.shared())
                .map_err(|e| format!("shot calls {path}: {e}"))?;
            if calls.len() > 128 || calls.iter().any(|c| !c.at.is_finite() || c.at < 0.0 || c.at > secs) {
                return Err(format!("shot calls {path}: at most 128 calls, each between 0 and {secs} seconds"));
            }
            calls.sort_by(|a, b| a.at.total_cmp(&b.at));
            calls
        }
        None => Vec::new(),
    };
    let mut calls = calls.into_iter().peekable();
    // HARNESS_NATIVE_SHOT_WHEEL `x,y,dy,t[,dx]`: a trackpad swipe of `dy` (and `dx`) points (negative: toward the end)
    // over (x, y) from t seconds, under natural scrolling: a began, changed events over 8 frames, an ended.
    let mut wheel = cfg
        .get(Var::ShotWheel)
        .and_then(quad)
        .map(|v| (v, 0usize));
    // HARNESS_NATIVE_SHOT_DROP `x,y,t[,t_off]`: Finder files carried over (x, y) (window points) from t seconds, as the
    // window's dragging callbacks report them (a DropZone there lights), and carried off at t_off. No drag is made.
    let mut carried = cfg.get(Var::ShotDrop).and_then(triple);
    let mut at = (0.0f32, 0.0f32);
    let (left, none) = (crate::term::Button::Left, crate::app::KeyMods::default());
    // HARNESS_NATIVE_GENUI_NEXT=<tree.json>,<secs>: the cell's tree changes to that one at that time (a value gliding to
    // its next, a float opening).
    let mut next = match cfg.get(Var::GenuiNext) {
        Some(v) => {
            let (path, secs) = v.rsplit_once(',').ok_or_else(|| format!("HARNESS_NATIVE_GENUI_NEXT={v}: not <tree.json>,<secs>"))?;
            let secs: f32 = secs.trim().parse().map_err(|e| format!("HARNESS_NATIVE_GENUI_NEXT={v}: {secs}: {e}"))?;
            let text = std::fs::read_to_string(path).map_err(|e| format!("HARNESS_NATIVE_GENUI_NEXT {path}: {e}"))?;
            Some((secs, crate::proto::parse_json(&text, app.shared()).map_err(|e| format!("HARNESS_NATIVE_GENUI_NEXT {path}: {e}"))?))
        }
        None => None,
    };
    let start = Instant::now();
    let tex = renderer.offscreen(width, height);
    let mut frame = || -> Result<bool, String> {
        // AVFoundation says its players' status and first frames through the main queue, and a shot runs no run loop.
        harness_native_render::media::Media::pump();
        let t = if seq.is_some() { crate::unsigned_f32(u64::from(frames)) / 60.0 } else { start.elapsed().as_secs_f32() };
        if next.as_ref().is_some_and(|(secs, _)| t >= *secs) {
            if let (Some((_, tree)), Some((_, now))) = (&mut genui, next.take()) {
                *tree = now;
            }
        }
        if let Some((root, tree)) = &genui {
            app.fill_genui_gallery(*root, tree);
        }
        frames = frames.checked_add(1).ok_or("offscreen frame count overflow")?;
        while let Some(call) = calls.next_if(|c| t >= c.at) {
            app.world_call(call.call).map_err(|e| format!("shot world call at {}s: {e}", call.at))?;
        }
        // The last hover's shape, resolved by the frame after it moved.
        if let Some((x, y)) = hovered.take() {
            eprintln!("harness-native: hover {x},{y} pointer {}", app.pointer_line());
        }
        if let Some([x, y, _]) = hovers.next_if(|[_, _, when]| t >= *when) {
            app.pointer_move(x, y, crate::app::KeyMods::default());
            hovered = Some((x, y));
        }
        if let Some(((x, y, down, _, across), n)) = wheel.as_mut().filter(|(v, _)| t >= v.3) {
            if *n == 0 {
                app.pointer_move(*x, *y, none);
            }
            let (phase, dx, dy) = match *n {
                0 => (1, 0.0, 0.0),
                1..=8 => (4, across.unwrap_or(0.0) / 8.0, *down / 8.0),
                _ => (8, 0.0, 0.0),
            };
            app.scroll_wheel(
                crate::app::Wheel { dx, dy, precise: true, phase, momentum: 0, inverted: true },
                none,
            );
            *n += 1;
            if *n > 9 {
                wheel = None;
            }
        }
        if let Some((x, y, on, off)) = carried.as_mut() {
            if *on >= 0.0 && t >= *on {
                let lit = app.genui_files_over(Some((*x, *y)));
                eprintln!("harness-native: shot files over {x},{y} at {t:.3}: a drop zone takes them: {lit}");
                *on = -1.0;
            }
            if *on < 0.0 && off.is_some_and(|end| t >= end) {
                app.genui_files_over(None);
                carried = None;
            }
        }
        if due(&mut copy_at, t, |c| *c).is_some() {
            let got = app.copy();
            eprintln!("harness-native: shot copy at {t:.3}: {:?}", got.as_deref().map(|s| s.chars().take(80).collect::<String>()));
        }
        if let Some((text, _)) = due(&mut typed, t, |k| k.1) {
            app.commit_text(&text);
        }
        if let Some((x, y, _, ctrl)) = due(&mut row_menu, t, |v| v.2) {
            let (b, m) = if ctrl.is_some_and(|c| c != 0.0) {
                (left, crate::app::KeyMods { ctrl: true, ..none })
            } else {
                (crate::term::Button::Right, none)
            };
            app.pointer_move(x, y, m);
            app.pointer_down(x, y, b, 1, m);
            app.pointer_up(x, y, b, m);
            eprintln!("harness-native: shot row menu at {x},{y}: {}", app.row_menu_line());
        }
        while let Some((k, _)) = keys.next_if(|k| t >= k.1) {
            press(&mut app, k);
        }
        if up_next {
            eprintln!("harness-native: drag let go at {:.0} window shift {:.1}", at.0, app.window_shift());
            app.pointer_up(at.0, at.1, left, none);
            up_next = false;
        } else if let Some((x, y, end_x, end_y, _)) = due(&mut drag, t, |d| d.4.unwrap_or(0.8)) {
            app.pointer_down(x, y, left, 1, none);
            for k in 1u8..=8 {
                let f = f32::from(k) / 8.0;
                at = (x + (end_x - x) * f, y + (end_y - y) * f);
                app.pointer_move(at.0, at.1, none);
                // The trackpad pulses the drag asked for (window.rs plays them; here they are logged).
                for h in app.take_haptics() {
                    eprintln!("harness-native: haptic {h:?} at {:.0}", at.0);
                }
            }
            up_next = true;
        } else if let Some((_, x, y)) = clicks.next_if(|c| t >= c.0) {
            at = (x, y);
            app.pointer_down(x, y, left, 1, none);
            up_next = true;
        }
        let r = &renderer;
        let mut draw = app.frame((w, h), backing, 1.0 / 60.0, &mut |x, y, gw, gh, b| {
            r.upload_atlas(x, y, gw, gh, b)
        });
        let in_sequence = seq.is_some_and(|[from, to]| t >= from && t <= to);
        let shoot = in_sequence || t >= secs;
        if shoot && !draw.media.is_empty() {
            // Settled, then drawn again with no time passing, so what the cell says of its media (a shader's status, a
            // video's time) is what the settled pictures show.
            settle_media(&renderer, &draw);
            draw = app.frame((w, h), backing, 0.0, &mut |x, y, gw, gh, b| r.upload_atlas(x, y, gw, gh, b));
        } else if !shoot && !app.stats_shown() {
            // As the window's every frame does: Media builds and steps between the frames a shot keeps.
            renderer.media().borrow_mut().prepare(&draw.media);
        }
        let floats = floats_in_place(&mut app, &draw);
        if in_sequence {
            render(&mut renderer, &draw, &floats, &tex)?;
            write_png(
                &format!("{path}-{:05}.png", crate::whole(f64::from((t * 1000.0).round()))),
                &app,
                renderer.read(&tex),
                width,
                height,
            )?;
            eprintln!("harness-native: seq t={t:.3} {} shift={:.2}", app.probe(), app.window_shift());
        }
        if t >= secs {
            render(&mut renderer, &draw, &floats, &tex)?;
            return Ok(true);
        }
        // F3's overlay shown: every frame goes to the GPU, so its GPU time is a real one.
        if app.stats_shown() {
            render(&mut renderer, &draw, &floats, &tex)?;
        }
        Ok(false)
    };
    // No AppKit event loop drains temporary Metal and AVFoundation objects between shots.
    while !objc2::rc::autoreleasepool(|_| frame())? {
        std::thread::sleep(Duration::from_millis(16));
    }
    write_png(path, &app, renderer.read(&tex), width, height)?;
    eprintln!("harness-native: wrote {path}");
    // As the window does when the app quits: the chats' drafts are kept for the next launch.
    app.flush_drafts();
    if let Some(pfm) = cfg.get(Var::ShotPfm) {
        write_pfm(pfm, &renderer.read_float(&tex), width, height)?;
    }
    // The tooltip AppKit would show for the hovered node (it isn't drawn offscreen), when a hover was asked for.
    if cfg.is_set(Var::ShotHover) {
        eprintln!("harness-native: tooltip {:?}", app.tooltip());
    }
    // HARNESS_NATIVE_MENU_DUMP: the menu bar the window would have, read back from the NSMenu built from the keys.
    if cfg.is_set(Var::MenuDump) {
        #[cfg(target_os = "macos")]
        eprint!("harness-native: menu bar\n{}", crate::window::dump_menu(&app.menu()));
    }
    Ok(())
}

/// The frame's windowed overlays (src/app/floats.rs) as a shot shows them: each draw over the whole canvas (the main
/// frame's view, from its corner), so its picture lands where its window would put it. The system shadow a window casts
/// is not drawn here.
fn floats_in_place(app: &mut App, main: &crate::draw::Draw) -> Vec<crate::draw::Draw> {
    app.take_floats()
        .into_iter()
        .map(|mut f| {
            f.draw.frame.view = main.frame.view;
            f.draw.frame.place = [0.0; 4];
            f.draw
        })
        .collect() // alloc: the frame's open overlays, none or one or two
}

/// The window's draw into `tex`, then each windowed overlay's over it, in one command buffer.
fn render(renderer: &mut Renderer, draw: &crate::draw::Draw, floats: &[crate::draw::Draw], tex: &crate::gpu::Tex) -> Result<(), String> {
    let mut passes = Vec::with_capacity(3); // Main picture and up to two open overlays.
    passes.push(Pass { draw, dest: Dest::Texture(tex.clone()), over: false });
    passes.extend(floats.iter().map(|f| Pass { draw: f, dest: Dest::Texture(tex.clone()), over: true }));
    renderer.render_passes(&passes).map_err(|e| e.to_string())
}

/// The frame's floats (RGBA, rows top first) as a PFM: `PF`, little-endian (scale -1), RGB, rows bottom first. Logs the
/// brightest value written and the linear light it is (over SDR white), so a check can read the headroom used.
fn write_pfm(path: &str, px: &[f32], w: usize, h: usize) -> Result<(), String> {
    let stride = w.checked_mul(4).filter(|&n| n != 0).ok_or("invalid PFM row width")?;
    if h == 0 || stride.checked_mul(h) != Some(px.len()) {
        return Err(format!("{path}: expected a {w}x{h} RGBA readback, got {} samples", px.len()));
    }
    let mut out = format!("PF\n{w} {h}\n-1.0\n").into_bytes();
    let bytes = px.len().checked_mul(3).ok_or("PFM byte count overflow")?;
    out.try_reserve_exact(bytes).map_err(|e| format!("{path}: allocating PFM: {e}"))?;
    let mut top = 0.0f32;
    for row in px.chunks_exact(stride).rev() {
        for p in row.chunks_exact(4) {
            for &c in p.iter().take(3) {
                out.extend_from_slice(&c.to_le_bytes());
                if c.is_finite() {
                    top = top.max(c);
                }
            }
        }
    }
    std::fs::write(path, &out).map_err(|e| format!("{path}: {e}"))?;
    eprintln!(
        "harness-native: wrote {path} (brightest {top:.4}, {:.3}x SDR white)",
        harness_native_render::hdr::srgb_decode_ext(top)
    );
    Ok(())
}

/// A frame drawn once shows the cells' Shaders and Videos as they settle, not as the first frame found them: Media pumps and
/// prepares until each visible one has its picture, for at most [`SETTLE`]. The borrow ends before `render` takes it.
fn settle_media(renderer: &Renderer, draw: &crate::draw::Draw) {
    if !draw.media.is_empty() && !renderer.media().borrow_mut().settle(&draw.media, SETTLE) {
        eprintln!("harness-native: shot: the cells' shaders and videos did not settle in {SETTLE:?}; drawn as they are");
    }
}

/// How long a shot waits for its Shaders and Videos to settle.
const SETTLE: Duration = Duration::from_secs(3);

fn write_png(path: &str, app: &App, mut px: Vec<u8>, w: usize, h: usize) -> Result<(), String> {
    if px.is_empty() || w.checked_mul(h).and_then(|n| n.checked_mul(4)) != Some(px.len()) {
        return Err(format!("{path}: expected a {w}x{h} RGBA readback, got {} bytes", px.len()));
    }
    let w = u32::try_from(w).map_err(|e| format!("{path}: PNG width: {e}"))?;
    let h = u32::try_from(h).map_err(|e| format!("{path}: PNG height: {e}"))?;
    // Where the scene paints nothing the window shows what is under it; offscreen there is nothing, so lay the theme's
    // ground under it.
    let g = crate::look::tone(app.world.world_ref(), "ground");
    let g = if app.dark { g.dark } else { g.light };
    let ground = [g.r, g.g, g.b];
    for pixel in px.chunks_exact_mut(4) {
        let [r, g, b, alpha] = pixel else { return Err(format!("{path}: incomplete RGBA pixel")) };
        let under = 1.0 - f32::from(*alpha) / 255.0;
        for (channel, bg) in [r, g, b].into_iter().zip(ground) {
            let blended = (f32::from(*channel) + bg * 255.0 * under).round().min(255.0);
            *channel = u8::try_from(crate::whole(f64::from(blended))).unwrap_or(u8::MAX);
        }
        *alpha = 255;
    }
    let alloc = app.alloc();
    let mut pixels = blaze_own::Vec::new_in(alloc);
    pixels.try_extend_from_slice(&px).map_err(|e| format!("{path}: allocating PNG pixels: {e}"))?;
    drop(px);
    let bytes = bstd::image::Image::new(w, h, bstd::image::Color::Rgba, bstd::image::Depth::Eight, pixels)
        .and_then(|image| bstd::image::encode(&image, alloc))
        .map_err(|e| format!("{path}: {e}"))?;
    std::fs::write(path, bytes.as_slice()).map_err(|e| format!("{path}: {e}"))
}

/// A `HARNESS_NATIVE_SHOT_KEY` key: a Command key through the window's key equivalents (`App::shortcut`), any other
/// through its keyDown (`App::key`), as AppKit would hand them over.
fn press(app: &mut App, spec: &str) {
    let chord = if spec.contains('+') && spec.len() > 1 {
        crate::keys::Chord::parse(&spec.replace("none+", ""))
    } else if spec.len() > 1 && crate::keys::code_of(&spec.to_lowercase()).is_some() {
        // A named key alone (`f3`): no modifiers, as its binding names it.
        Some(crate::keys::Chord { key: spec.to_lowercase(), ..Default::default() })
    } else {
        Some(crate::keys::Chord { key: spec.to_lowercase(), cmd: true, ..Default::default() })
    };
    let Some(c) = chord else {
        eprintln!("harness-native: shot key {spec:?}: not keys");
        return;
    };
    let code = crate::keys::code_of(&c.key).unwrap_or(0);
    let ch = (c.key.chars().count() == 1).then(|| c.key.chars().next()).flatten();
    let out = if c.cmd {
        app.shortcut(code, ch, c.mods())
    } else {
        let text = ch.map(String::from).unwrap_or_default();
        app.key(&crate::term::KeyIn {
            code,
            text: &text,
            unshifted: ch,
            mods: c.mods(),
            action: crate::term::KeyAction::Press,
            composing: false,
        })
    };
    eprintln!("harness-native: shot key {spec}: {out:?}");
    // A selector goes up the responder chain to the view (src/window.rs): this app plays the view's part, with
    // HARNESS_NATIVE_SHOT_CLIP as the pasteboard (`\n` in it a newline), or HARNESS_NATIVE_SHOT_CLIP_PICTURE (a PNG file)
    // as a picture on it; what a copy or cut would put on it is logged.
    if let crate::app::Outcome::Selector(sel) = out {
        let clip = app.config().get(Var::ShotClip).unwrap_or_default().replace("\\n", "\n");
        let picture = app.config().get(Var::ShotClipPicture).map(str::to_owned);
        let took = match sel.as_str() {
            "copy:" => app.copy(),
            "cut:" => app.cut(),
            "paste:" => {
                match picture.map(std::fs::read) {
                    Some(Ok(png)) => app.paste_pictures(&[png]),
                    Some(Err(e)) => eprintln!("harness-native: shot paste: HARNESS_NATIVE_SHOT_CLIP_PICTURE: {e}"),
                    None => app.paste(&clip),
                }
                None
            }
            _ => None,
        };
        eprintln!("harness-native: shot {sel} pasteboard {took:?}");
    }
}
