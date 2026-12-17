//! `blaze-shell`: native macOS GUI shell rendered by Metal + `blaze-ui`'s Rust-authored SDF
//! & glyph shaders + CoreText, driven by `blaze-sh`'s sans-IO structured pipeline engine,
//! O(1) CoW session forks, `blaze-vt` PTY terminal blocks, and live Rust cells via `blaze run`.

/// Runloop wait timeout for the custom macOS event loop.
/// Hidden, minimized, or occluded windows never spin at `0.0` even while `dirty` is set, because
/// painting is skipped until the window is shown again (`0.0` while hidden caused a 100%-CPU spin).
#[cfg(any(target_os = "macos", test))]
const fn event_poll_timeout_secs(dirty: bool, is_not_shown: bool) -> f64 {
    if is_not_shown {
        0.1
    } else if dirty {
        0.0
    } else {
        0.008
    }
}

/// Yield to AppKit even when a descendant keeps writing after the child exits.
/// The caller drains any remaining output once the child has been reaped.
#[cfg(any(target_os = "macos", test))]
fn poll_pty_frame(mut read_chunk: impl FnMut() -> bool, wait: impl FnOnce() -> Option<i32>) -> Option<i32> {
    for _ in 0..16 {
        if !read_chunk() {
            break;
        }
    }
    // Closing the slave can precede exit. Only waitpid knows the result.
    wait()
}

/// EngineState accepts text only. Never panic on an unrelated binary variable,
/// merge two lossy names or include environment contents in a diagnostic.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn text_environment(
    entries: impl Iterator<Item = (std::ffi::OsString, std::ffi::OsString)>,
) -> Vec<(String, String)> {
    entries.filter_map(|(key, value)| {
        match (key.into_string(), value.into_string()) {
            (Ok(k), Ok(v)) => Some((k, v)),
            (Err(_), _) | (Ok(_), Err(_)) => {
                eprintln!("blaze-shell: skipped a non-UTF-8 environment entry");
                None
            }
        }
    }).collect()
}

#[cfg(test)]
mod event_loop_tests {
    use super::event_poll_timeout_secs;

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn binary_environment_entry_does_not_lose_valid_siblings() {
        use std::ffi::OsString;
        use std::os::unix::ffi::OsStringExt;
        let entries = vec![
            ("BAD".into(), OsString::from_vec(vec![255])),
            ("OK".into(), "二".into()),
        ];
        assert_eq!(super::text_environment(entries.into_iter()), vec![("OK".to_owned(), "二".to_owned())]);
    }

    #[test]
    fn busy_pty_yields_and_eof_waits_for_status() {
        let mut chunks = 0;
        let busy = super::poll_pty_frame(|| {
            chunks += 1;
            assert!(chunks <= 16);
            true
        }, || None);
        assert_eq!(busy, None);
        assert_eq!(chunks, 16);
        assert_eq!(super::poll_pty_frame(|| true, || Some(17)), Some(17));
        assert_eq!(super::poll_pty_frame(|| false, || None), None);
        assert_eq!(super::poll_pty_frame(|| false, || Some(23)), Some(23));
    }

    #[test]
    fn dirty_hidden_window_does_not_busy_spin() {
        // When the window is hidden, minimized, or occluded, painting is skipped so `dirty` stays
        // true; returning `0.0` would spin `nextEventMatchingMask` at 100% CPU.
        assert!(event_poll_timeout_secs(true, true) > 0.0);
        assert!(event_poll_timeout_secs(false, true) > 0.0);
        assert_eq!(event_poll_timeout_secs(true, false), 0.0);
        assert!(event_poll_timeout_secs(false, false) > 0.0);
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn main() {
    eprintln!("blaze-shell requires Linux or macOS for POSIX process and socket support");
    std::process::exit(1);
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn main() {
    let mut args = Vec::new();
    for arg in std::env::args_os() {
        let Ok(text) = arg.into_string() else {
            eprintln!("blaze-shell: command-line arguments must be UTF-8");
            std::process::exit(2);
        };
        args.push(text);
    }
    if args.get(1).map(String::as_str) == Some("api") {
        std::process::exit(blaze_shell::term_server::run_cli_api(args.get(2..).unwrap_or_default()));
    }
    #[cfg(target_os = "macos")]
    macos_app::run(args);
    #[cfg(target_os = "linux")]
    if let Err(error) = headless_repl() {
        eprintln!("blaze-shell: command stream: {error}");
        std::process::exit(1);
    }
}

#[cfg(target_os = "linux")]
fn headless_repl() -> std::io::Result<()> {
    use std::io::{self, BufRead, Read, Write};

    use blaze_own::Heap;
    use blaze_sh::{EngineState, Value};
    use blaze_shell::host::{RunOpts, run_command_line};

    let alloc = Heap::process().alloc();
    let cwd = std::env::current_dir()
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_else(|_| "/".to_owned());
    let env_owned = text_environment(std::env::vars_os());
    let env_refs: Vec<(&str, &str)> = env_owned
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();
    let mut state = EngineState::new(&cwd, &env_refs, alloc);
    let capture_deadline = core::time::Duration::from_secs(
        blaze_shell::config::load_cached(state.get_env("HOME").unwrap_or(""))
            .external_capture_deadline_secs,
    );

    let stdin = io::stdin();
    let mut stdout = Some(io::stdout());
    let mut input = stdin.lock();
    // Match the lexer budget, allowing a trailing CRLF. Never execute a partial line.
    const MAX_LINE: u32 = 8 << 20;
    let read_limit = u64::from(MAX_LINE + 2);
    let mut bytes = Vec::new();
    loop {
        // Keep incomplete cells together under the same byte limit as the editor.
        let used = u64::try_from(bytes.len()).map_err(io::Error::other)?;
        let remaining = read_limit.saturating_sub(used);
        if input.by_ref().take(remaining).read_until(b'\n', &mut bytes)? == 0 {
            if bytes.is_empty() {
                break;
            }
            return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "incomplete shell command"));
        }
        let line = bytes.strip_suffix(b"\r\n")
            .or_else(|| bytes.strip_suffix(b"\n"))
            .unwrap_or(&bytes);
        // At the editor limit is_incomplete stops scanning. Even the first
        // line could open a cell whose remaining lines must never run as shell.
        if line.len() >= usize::try_from(MAX_LINE).unwrap_or(usize::MAX) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "shell command reached byte limit"));
        }
        let src = std::str::from_utf8(line)
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
        let trimmed = src.trim();
        if blaze_sh::is_incomplete(src) {
            continue;
        }
        if trimmed == "exit" || trimmed == "quit" {
            break;
        }
        if trimmed.is_empty() {
            bytes.clear();
            continue;
        }
        let res = run_command_line(
            trimmed,
            state.fork(),
            RunOpts { allow_interactive_pty: false, watch: None, capture_deadline },
        );
        bytes.clear();
        if let Some(out) = stdout.as_mut() {
            let result = (|| -> io::Result<()> {
                for line in &res.streamed_lines {
                    writeln!(out, "{line}")?;
                }
                if !matches!(res.outcome.value, Value::Nothing) {
                    let mut s = String::new();
                    res.outcome.value.format_cell(&mut s).map_err(|error| {
                        io::Error::new(io::ErrorKind::InvalidData, format!("cannot format shell result: {error}"))
                    })?;
                    writeln!(out, "{s}")?;
                }
                out.flush()
            })();
            if let Err(error) = result {
                if error.kind() != io::ErrorKind::BrokenPipe {
                    return Err(error);
                }
                stdout = None;
            }
        }
        state = res.outcome.state;
    }
    Ok(())
}

#[cfg(target_os = "macos")]
mod macos_app {
    use core::cell::RefCell;
    use std::path::PathBuf;
    use std::sync::Arc;
    use std::sync::mpsc;
    use std::time::{Instant, SystemTime, UNIX_EPOCH};

    use blaze_own::Alloc;
    use blaze_sh::{
        Bytes, ColDisplay, DateTime, EngineState, ErrorKind, Nanos, PathKind, Record, ShellError,
        Span, Table, Value,
    };
    use blaze_ui::shaders::ViewportUniform;
    use blaze_vim::{
        KeyCode as VimKeyCode, KeyEvent as VimKeyEvent, Mode as VimMode, Mods as VimMods,
        Outcome as VimOutcome,
    };
    use blaze_vt::input::key::{Key, OptionAsAlt, Platform};
    use blaze_vt::terminal::{Effect, Opts as VtOpts, Terminal};
    use objc2::rc::{Retained, autoreleasepool};
    use objc2::{MainThreadMarker, MainThreadOnly, define_class, msg_send, sel};
    use objc2_app_kit::{
        NSApplication, NSApplicationActivationPolicy, NSAutoresizingMaskOptions, NSBackingStoreType,
        NSCursor, NSEvent, NSEventMask, NSEventModifierFlags, NSEventType, NSMenu, NSMenuItem,
        NSPasteboard, NSPasteboardTypeString, NSResponder, NSView, NSWindow, NSWindowOcclusionState,
        NSWindowStyleMask, NSWindowTitleVisibility,
    };
    use objc2_core_graphics::CGColor;
    use objc2_foundation::{
        NSDate, NSDefaultRunLoopMode, NSObject, NSObjectProtocol, NSPoint, NSRect, NSSize,
        NSString,
    };
    use objc2_metal::MTLCreateSystemDefaultDevice;
    use objc2_quartz_core::{CAMetalLayer, CATransaction, kCAGravityTopLeft};

    use blaze_shell::agent_hub::{
        AgentHub, AgentHubAction, AgentRecord, AgentStatus, layout_agent_hub_pane,
    };
    use blaze_shell::blocks::{BlockBody, BlockId, BlockStore};
    use blaze_shell::editor::{CommandPalette, Editor, HistoryEntry, PaletteAction, shell_literal};
    use blaze_shell::finite_f32 as ui_coord;
    use blaze_shell::font::{FontBook, Metrics};
    use blaze_shell::host::{
        ExternalEnd, InteractiveSpawn, RunOpts, RunWatch, RustCellMeta, run_command_line,
    };
    use blaze_shell::image_atlas::ImageAtlas;
    use blaze_shell::keys;
    use blaze_shell::layout::{
        Chrome, LayoutInput, PEEK_EDGE, SidebarMotion, SidebarStatus, TILE_GAP, TOP_BAR_H,
        TabBarItem, build_pane_scene, collect_branch_tree, draw_split_dividers,
        layout_command_palette, layout_fullscreen_terminal_pane, layout_workspace_sidebar,
    };
    use blaze_shell::prompt::{GitStatusWorker, PromptInfo, try_native_git_command};
    use blaze_shell::pty::{Pty, Read as PtyRead};
    use blaze_shell::render::{FrameDraw, PIXEL_FORMAT, Renderer};
    use blaze_shell::rust_cell;
    use blaze_shell::svg_icons::IconAtlas;
    use blaze_shell::theme;
    use blaze_shell::tiling::{
        CloseOutcome, FocusDir, PaneId, SplitAxis, SplitHandle, TabId, TileLayout, TileManager,
    };
    use blaze_shell::view::{
        ActiveDrag, ActivePopover, CursorTrail, DragPayload, HitAction, HitRect, HoverKind,
        OutputNav, OutputVisualMode, Scene, TextFace, TextSelection, compute_text_selection,
        extract_visual_lines, output_nav_geometry, select_at_point,
    };
    use blaze_shell::yazi::{
        YaziAction, YaziState, layout_yazi_pane, load_change_preview, load_hover_preview,
    };

    const FONT_POINTS: f64 = 13.0;
    const MIN_FONT_POINTS: f64 = 8.5;
    const MAX_FONT_POINTS: f64 = 28.0;
    const ZOOM_STEP_POINTS: f64 = 1.5;
    const CURSOR_TRAIL_SECS: f32 = 0.20;
    /// macOS `FullSizeContentView` native window resize border zone (px).
    /// Matches AppKit's actual ~4pt inner edge band (avoiding a dead inset strip) with a slightly
    /// wider corner zone so diagonal corner grabs always reach `NSThemeFrame`.
    const RESIZE_EDGE: f32 = 4.5;
    const RESIZE_CORNER: f32 = 9.0;

    #[inline]
    /// Show or hide the close, minimise and zoom buttons (they live in the sidebar's header).
    fn set_traffic_lights_visible(window: &NSWindow, visible: bool) {
        for kind in [
            objc2_app_kit::NSWindowButton::CloseButton,
            objc2_app_kit::NSWindowButton::MiniaturizeButton,
            objc2_app_kit::NSWindowButton::ZoomButton,
        ] {
            if let Some(button) = window.standardWindowButton(kind) {
                button.setHidden(!visible);
            }
        }
    }

    fn on_resize_edge(x: f32, y: f32, w: f32, h: f32) -> bool {
        if x <= RESIZE_EDGE || x >= w - RESIZE_EDGE || y <= RESIZE_EDGE || y >= h - RESIZE_EDGE {
            return true;
        }
        let corner_x = x <= RESIZE_CORNER || x >= w - RESIZE_CORNER;
        let corner_y = y <= RESIZE_CORNER || y >= h - RESIZE_CORNER;
        corner_x && corner_y
    }

    struct CliOpts {
        demo: bool,
        demo_popup: bool,
        demo_history: bool,
        demo_tiled: bool,
        scroll_bottom: bool,
        scroll_y: Option<f32>,
        cwd: Option<String>,
        cmd: Option<String>,
        screenshot: Option<PathBuf>,
        /// Start with the workspace sidebar docked (`--sidebar`).
        sidebar: bool,
    }

    fn parse_cli(args: Vec<String>) -> CliOpts {
        let mut sidebar = false;
        let mut demo = false;
        let mut demo_popup = false;
        let mut demo_history = false;
        let mut demo_tiled = false;
        let mut scroll_bottom = false;
        let mut scroll_y = None;
        let mut cwd = None;
        let mut cmd = None;
        let mut screenshot = None;
        let mut args = args.into_iter().skip(1);
        while let Some(arg) = args.next() {
            match arg.as_str() {
                "--demo" => demo = true,
                "--demo-popup" => {
                    demo = true;
                    demo_popup = true;
                }
                "--demo-history" => {
                    demo = true;
                    demo_history = true;
                }
                "--demo-tiled" => {
                    demo = true;
                    demo_tiled = true;
                }
                "--scroll-bottom" => scroll_bottom = true,
                "--sidebar" => sidebar = true,
                "--scroll" => {
                    if let Some(v) = args.next() {
                        scroll_y = v.parse::<f32>().ok();
                    }
                }
                "--cwd" => {
                    if let Some(d) = args.next() {
                        cwd = Some(d);
                    }
                }
                "--cmd" => {
                    if let Some(c) = args.next() {
                        cmd = Some(c);
                    }
                }
                "--screenshot" => {
                    if let Some(p) = args.next() {
                        screenshot = Some(PathBuf::from(p));
                    }
                }
                _ => {}
            }
        }
        CliOpts {
            demo,
            demo_popup,
            demo_history,
            demo_tiled,
            scroll_bottom,
            scroll_y,
            cwd,
            cmd,
            screenshot,
            sidebar,
        }
    }

    // Create the waiter first so a failed thread launch never strands a child.
    fn launch_detached(mut command: std::process::Command) {
        if let Err(error) = std::thread::Builder::new().spawn(move || {
            if let Err(error) = blaze_shell::run_to_exit(&mut command) {
                eprintln!("blaze-shell: failed to run {:?}: {error}", command.get_program());
            }
        }) {
            eprintln!("blaze-shell: cannot start process waiter: {error}");
        }
    }

    // Only intercept one complete literal call. Leave expansions, redirects and
    // compound statements to the shell instead of reinterpreting their source.
    fn native_words(line: &str, head: &str) -> Option<Vec<String>> {
        use blaze_sh::ast::{CallArg, ExprKind, Stmt};

        let Ok(block) = blaze_sh::parse(line, Alloc::global()) else { return None };
        let [Stmt::Expr(expr)] = block.stmts.as_slice() else { return None };
        let ExprKind::Call(call) = &expr.kind else { return None };
        if call.forced_external || call.head.as_ref() != head {
            return None;
        }
        let mut words = Vec::new();
        for arg in &call.args {
            match arg {
                CallArg::Positional(value) => {
                    let ExprKind::String(text) = &value.kind else { return None };
                    let raw = value.span.slice(line);
                    if text.contains('\0')
                        || (raw == text.as_ref() && raw.contains(['<', '>', '&', '$', '`']))
                    {
                        return None;
                    }
                    words.push(text.as_ref().to_owned());
                }
                CallArg::Flag { name, short, value: None, .. }
                    if matches!(head, "top" | "btop" | "htop" | "sysmon")
                        || (head == "agent" && words.is_empty() && !*short && name.as_ref() == "host") =>
                {
                    words.push(format!("{}{}", if *short { "-" } else { "--" }, name.as_ref()));
                }
                CallArg::Flag { .. } => return None,
            }
        }
        Some(words)
    }

    fn local_path_literal(path: &str) -> String {
        if path.starts_with('-') || (!path.starts_with('/') && path.contains(':')) {
            shell_literal(&format!("./{path}"))
        } else {
            shell_literal(path)
        }
    }

    fn ssh_destination(host: &str) -> bool {
        !host.is_empty() && !host.starts_with('-')
            && host.bytes().all(|b| b.is_ascii_alphanumeric() || b"._-@".contains(&b))
    }

    fn remote_cd(path: &str) -> String {
        let (prefix, literal) = if path == "~" || path.starts_with("~/") {
            ("\"$HOME\"", path.strip_prefix('~').unwrap_or(path))
        } else if path.starts_with('-') {
            ("./", path)
        } else {
            ("", path)
        };
        let escaped = literal.replace('\'', "'\\''");
        format!("cd {prefix}'{escaped}' && exec \"${{SHELL:-/bin/sh}}\" -l")
    }

    #[test]
    fn native_directory_jumps_keep_paths_literal() {
        let path = "srv:~/a'b; $(pwd)";
        let line = format!("cd {}", shell_literal(path));
        assert_eq!(native_words(&line, "cd"), Some(vec![path.to_owned()]));
        assert!(native_words("cd srv:dir; ls", "cd").is_none());
        assert!(native_words("cd srv:dir>file", "cd").is_none());
        assert!(!ssh_destination("-oProxyCommand=bad"));
        assert!(remote_cd("~/a'b").starts_with("cd \"$HOME\"'/a'\\''b' && "));
    }

    /// Spawn a fresh native macOS `blaze-shell` window inheriting `cwd` (`Cmd+N`).
    fn spawn_new_window(cwd: &str) {
        if let Ok(exe) = std::env::current_exe() {
            let mut command = std::process::Command::new(exe);
            command.arg("--cwd")
                .arg(cwd)
                .stdin(std::process::Stdio::null())
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null());
            launch_detached(command);
        }
    }

    struct PendingDrag {
        start_x: f32,
        start_y: f32,
        x: f32,
        y: f32,
        active: bool,
        over_composer: bool,
        payload: DragPayload,
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum CursorKind {
        Arrow,
        Pointer,
        IBeam,
        ClosedHand,
        ResizeEW,
        ResizeNS,
    }

    fn apply_cursor(cur: &mut Option<CursorKind>, next: CursorKind) {
        if *cur == Some(next) {
            return;
        }
        *cur = Some(next);
        let cursor = match next {
            CursorKind::Arrow => NSCursor::arrowCursor(),
            CursorKind::Pointer => NSCursor::pointingHandCursor(),
            CursorKind::IBeam => NSCursor::IBeamCursor(),
            CursorKind::ClosedHand => NSCursor::closedHandCursor(),
            CursorKind::ResizeEW => NSCursor::resizeLeftRightCursor(),
            CursorKind::ResizeNS => NSCursor::resizeUpDownCursor(),
        };
        cursor.set();
    }
    // Shared alternatives keep the workspace and agent hit tests exhaustive.
    macro_rules! content_actions {
        () => {
            (HitAction::ForkBlock(_) | HitAction::ToggleFold(_) | HitAction::ToggleTableView(_)
            | HitAction::ToggleHiddenCols(_) | HitAction::TogglePtyFullscreen
            | HitAction::FindToggleCase | HitAction::FindNext | HitAction::FindPrev
            | HitAction::FindClose | HitAction::SysMonToggleTree(_)
            | HitAction::SysMonToggleCumulative(_) | HitAction::SysMonRequestKill(_)
            | HitAction::SysMonTogglePause(_) | HitAction::SysMonSort { .. }
            | HitAction::SysMonSelectRow { .. } | HitAction::SysMonToggleCollapse { .. }
            | HitAction::SysMonClose(_) | HitAction::FocusPaneBlock { .. }
            | HitAction::InspectProcessPid(_) | HitAction::KillProcessPid(_)
            | HitAction::SortTableColumn { .. } | HitAction::ToggleExpandCell { .. }
            | HitAction::SelectCompletion(_) | HitAction::SelectHistory(_)
            | HitAction::SelectPalette(_) | HitAction::CycleHistoryScope | HitAction::OpenBranchPicker
            | HitAction::SwitchGitBranch(_) | HitAction::ChangeDir(_) | HitAction::InsertToken(_)
            | HitAction::InsertLiveHint { .. } | HitAction::RunCommand(_) | HitAction::OpenLink { .. }
            | HitAction::CopyText(_))
        };
    }

    fn cursor_for_point(
        scene: &Scene,
        handles: &[SplitHandle],
        dragging_split: Option<SplitHandle>,
        alt_screen: bool,
        dragging: bool,
        selecting_text: bool,
        x: f32,
        y: f32,
        w: f32,
        h: f32,
    ) -> CursorKind {
        if let Some(sh) = dragging_split {
            return match sh.axis {
                SplitAxis::Vertical => CursorKind::ResizeEW,
                SplitAxis::Horizontal => CursorKind::ResizeNS,
            };
        }
        if x < 0.0 || y < 0.0 || x > w || y > h {
            return CursorKind::Arrow;
        }
        if dragging {
            return CursorKind::ClosedHand;
        }
        if let Some(sh) = handles.iter().find(|sh| sh.hit_rect.contains(x, y)) {
            return match sh.axis {
                SplitAxis::Vertical => CursorKind::ResizeEW,
                SplitAxis::Horizontal => CursorKind::ResizeNS,
            };
        }
        if alt_screen || selecting_text {
            return CursorKind::IBeam;
        }
        if let Some(act) = scene.hit_test(x, y) {
            return match act {
                HitAction::ResizeAgentSidebar | HitAction::ResizeTableColumn { .. } => {
                    CursorKind::ResizeEW
                }
                HitAction::FocusInlinePty(_) => CursorKind::IBeam,
                content_actions!() | HitAction::SwitchBranch(_) | HitAction::ForkActiveBranch
                | HitAction::ResetZoom | HitAction::SwitchTab(_) | HitAction::SwitchTabBranch { .. }
                | HitAction::ToggleSidebar | HitAction::NewTab | HitAction::CloseTab(_)
                | HitAction::SplitPane(_) | HitAction::NewWindow | HitAction::FocusPane(_)
                | HitAction::ClosePane(_) | HitAction::ToggleZoomPane(_) | HitAction::SelectAgent(_)
                | HitAction::AgentToggleOffline | HitAction::AgentReprobeServers
                | HitAction::AgentAttachSelected | HitAction::AgentNewTaskSelected
                | HitAction::AgentRequestKill | HitAction::AgentConfirmKill { .. }
                | HitAction::AgentCancelKill => CursorKind::Pointer,
            };
        }
        if scene.composer_rect.contains(x, y) {
            return CursorKind::IBeam;
        }
        if scene.drag_source_at(x, y).is_some() {
            return CursorKind::Pointer;
        }
        if y >= TOP_BAR_H
            && scene.text_runs.iter().any(|r| {
                !r.text.is_empty()
                    && y >= r.y - 1.0
                    && y <= r.y + 18.0
                    && x >= r.x
                    && x <= r.x + ui_coord(f64::from(u32::try_from(r.text.chars().count()).unwrap_or(u32::MAX))) * 9.0
            })
        {
            return CursorKind::IBeam;
        }
        CursorKind::Arrow
    }

    struct ActivePty<T = Pty> {
        block_id: BlockId,
        pty: T,
        started: Instant,
        agent: Option<AgentRecord>,
    }

    impl<T> ActivePty<T> {
        fn managed_agents(active: &Option<Self>) -> &[AgentRecord] {
            match active {
                Some(ap) => ap.agent.as_slice(),
                None => &[],
            }
        }

        fn require_vacant(active: &Option<Self>) -> Result<(), String> {
            match active {
                Some(ap) => Err(format!("terminal block {} is still running", ap.block_id.0)),
                None => Ok(()),
            }
        }
    }

    #[test]
    fn managed_agent_follows_its_pty_and_prevents_replacement_until_exit() {
        let mut source = Some(ActivePty {
            block_id: BlockId(1),
            pty: (),
            started: Instant::now(),
            agent: Some(AgentRecord { pid: Some(42), ..AgentRecord::default() }),
        });
        assert!(ActivePty::require_vacant(&source).is_err());
        let mut destination = Some(ActivePty { block_id: BlockId(2), ..source.take().unwrap() });
        assert!(ActivePty::managed_agents(&source).is_empty());
        assert_eq!(ActivePty::managed_agents(&destination)[0].pid, Some(42));
        drop(destination.take());
        assert!(ActivePty::managed_agents(&destination).is_empty());
        assert!(ActivePty::require_vacant(&destination).is_ok());
    }

    /// Owned `Send` mirror of `blaze_sh::Value` so background command threads can return
    /// typed tables, records, paths, sizes, dates, and spanned errors to the UI thread safely.
    enum SendValue {
        Nothing,
        Bool(bool),
        Int(i64),
        Float(f64),
        Size(Bytes),
        Duration(Nanos),
        Date(DateTime),
        Range(blaze_sh::RangeVal),
        String(String),
        Path(String, PathKind),
        Binary(Vec<u8>),
        Output {
            exit_code: i32,
            duration: Nanos,
            chunks: Vec<(i64, blaze_sh::OutputStream, Vec<u8>)>,
        },
        List(Vec<SendValue>),
        Record(Vec<(String, SendValue)>),
        Table {
            columns: Vec<String>,
            displays: Vec<ColDisplay>,
            default_grid: bool,
            hidden_mask: u64,
            initial_sort: Option<(usize, bool)>,
            rows: Vec<Vec<SendValue>>,
        },
        Error {
            kind: ErrorKind,
            span: Span,
            message: String,
            help: Option<String>,
        },
    }

    const JOB_DEPTH: usize = 64;
    const JOB_BYTES: usize = 64 << 20;

    impl SendValue {
        // Charge each occurrence before copying, even when persistent values share storage.
        fn from_value(v: &Value<'_>, depth: usize, left: &mut usize, binding: bool) -> Option<Self> {
            let child = depth.checked_sub(1)?;
            *left = left.checked_sub(core::mem::size_of::<Self>())?;
            Some(match v {
                Value::Nothing => Self::Nothing,
                Value::Bool(b) => Self::Bool(*b),
                Value::Int(n) => Self::Int(*n),
                Value::Float(f) => Self::Float(*f),
                Value::Size(b) => Self::Size(*b),
                Value::Duration(d) => Self::Duration(*d),
                Value::Date(dt) => Self::Date(*dt),
                Value::String(s) => {
                    *left = left.checked_sub(s.as_ref().len())?;
                    Self::String(s.as_ref().to_owned())
                }
                Value::Path { path, kind } => {
                    *left = left.checked_sub(path.as_ref().len())?;
                    Self::Path(path.as_ref().to_owned(), *kind)
                }
                Value::Binary(b) => {
                    *left = left.checked_sub(b.as_ref().len())?;
                    Self::Binary(b.as_ref().to_vec())
                }
                Value::Output(o) => Self::Output {
                    exit_code: o.exit_code,
                    duration: o.duration,
                    chunks: o
                        .chunks
                        .iter()
                        .map(|ch| {
                            *left = left.checked_sub(core::mem::size_of::<(i64, blaze_sh::OutputStream, Vec<u8>)>())?;
                            *left = left.checked_sub(ch.bytes.as_ref().len())?;
                            Some((ch.at.0, ch.stream, ch.bytes.as_ref().to_vec()))
                        })
                        .collect::<Option<Vec<_>>>()?,
                },
                Value::List(xs) => Self::List(xs.iter()
                    .map(|x| Self::from_value(x, child, left, binding))
                    .collect::<Option<Vec<_>>>()?),
                Value::Record(rec) => Self::Record(
                    rec.iter()
                        .map(|(k, val)| {
                            *left = left.checked_sub(core::mem::size_of::<String>())?;
                            *left = left.checked_sub(k.len())?;
                            Some((k.to_owned(), Self::from_value(val, child, left, binding)?))
                        })
                        .collect::<Option<Vec<_>>>()?,
                ),
                Value::Table(t) => {
                    *left = left.checked_sub(t.nrows().checked_mul(core::mem::size_of::<Vec<Self>>())?)?;
                    *left = left.checked_sub(t.col_display.len().checked_mul(core::mem::size_of::<ColDisplay>())?)?;
                    let columns = t.columns.iter().map(|c| {
                        *left = left.checked_sub(core::mem::size_of::<String>())?;
                        *left = left.checked_sub(c.as_ref().len())?;
                        Some(c.as_ref().to_owned())
                    }).collect::<Option<Vec<_>>>()?;
                    let displays = t.col_display.iter().copied().collect();
                    let mut rows = Vec::with_capacity(t.nrows().min(4096));
                    for r in 0..t.nrows() {
                        let mut row = Vec::with_capacity(t.ncols().min(256));
                        for c in 0..t.ncols() {
                            row.push(Self::from_value(t.cell(r, c)?, child, left, binding)?);
                        }
                        rows.push(row);
                    }
                    Self::Table {
                        columns,
                        displays,
                        default_grid: t.default_grid,
                        hidden_mask: t.hidden_mask,
                        initial_sort: t.initial_sort,
                        rows,
                    }
                }
                Value::Error(e) => {
                    *left = left.checked_sub(e.message.as_str().len())?;
                    *left = left.checked_sub(e.help.as_ref().map_or(0, |h| h.as_str().len()))?;
                    Self::Error {
                        kind: e.kind,
                        span: e.span,
                        message: e.message.as_str().to_owned(),
                        help: e.help.as_ref().map(|h| h.as_str().to_owned()),
                    }
                }
                Value::Range(r) => Self::Range(*r),
                Value::Closure(_) | Value::CellPath(_) => {
                    if binding {
                        return None;
                    }
                    let mut s = String::new();
                    if v.format_cell(&mut s).is_err() {
                        return None;
                    }
                    *left = left.checked_sub(s.len())?;
                    Self::String(s)
                }
            })
        }

        // Only from_value constructs recursive variants, so restoration and drop share JOB_DEPTH.
        fn into_value(self, alloc: Alloc<'static>) -> Value<'static> {
            match self {
                Self::Nothing => Value::Nothing,
                Self::Bool(b) => Value::Bool(b),
                Self::Int(n) => Value::Int(n),
                Self::Float(f) => Value::Float(f),
                Self::Size(b) => Value::Size(b),
                Self::Duration(d) => Value::Duration(d),
                Self::Date(dt) => Value::Date(dt),
                Self::Range(r) => Value::Range(r),
                Self::String(s) => Value::string(&s, alloc),
                Self::Path(p, kind) => Value::path(&p, kind, alloc),
                Self::Binary(b) => Value::binary(&b, alloc),
                Self::Output { exit_code, duration, chunks } => {
                    let mut pvec = blaze_sh::PVec::new(alloc);
                    for (at_ns, stream, bytes) in chunks {
                        pvec.push(blaze_sh::OutputChunk {
                            at: Nanos(at_ns),
                            stream,
                            bytes: blaze_own::Rc::from_slice_in(&bytes, alloc),
                        });
                    }
                    Value::Output(blaze_own::Rc::new_in(
                        blaze_sh::CommandOutput { exit_code, duration, chunks: pvec },
                        alloc,
                    ))
                }
                Self::List(xs) => {
                    let mut out = blaze_sh::PVec::new(alloc);
                    for x in xs {
                        out.push(x.into_value(alloc));
                    }
                    Value::List(out)
                }
                Self::Record(entries) => {
                    let mut rec = Record::new(alloc);
                    for (k, v) in entries {
                        rec.insert_str(&k, v.into_value(alloc));
                    }
                    Value::Record(rec)
                }
                Self::Table { columns, displays, default_grid, hidden_mask, initial_sort, rows } => {
                    let col_refs: Vec<&str> = columns.iter().map(String::as_str).collect();
                    let mut t = Table::from_col_names(&col_refs, alloc);
                    t.default_grid = default_grid;
                    t.hidden_mask = hidden_mask;
                    t.initial_sort = initial_sort;
                    for (col, disp) in columns.iter().zip(displays.into_iter()) {
                        t.set_col_display(col, disp);
                    }
                    for row in rows {
                        let vals: Vec<Value<'static>> =
                            row.into_iter().map(|v| v.into_value(alloc)).collect();
                        t.push_row_values(&vals);
                    }
                    Value::Table(t)
                }
                Self::Error { kind, span, message, help } => {
                    let mut err = ShellError::new(kind, span, &message, alloc);
                    if let Some(h) = help {
                        err = err.with_help(&h, alloc);
                    }
                    Value::Error(blaze_own::Rc::new_in(err, alloc))
                }
            }
        }
    }

    fn session_env(state: &EngineState<'_>) -> Vec<(String, String)> {
        let mut env = Vec::with_capacity(state.env.len().min(4096));
        state.env.for_each(&mut |k, v| {
            env.push((k.as_ref().to_owned(), v.as_ref().to_owned()));
        });
        env.sort_unstable();
        env
    }

    struct AsyncJobDone {
        block_id: BlockId,
        source: String,
        host: String,
        cwd: String,
        branch: Option<String>,
        duration_ms: u64,
        duration_ns: u64,
        exit_code: i32,
        streamed_lines: Vec<String>,
        rust_meta: Option<RustCellMeta>,
        interactive_spawn: Option<InteractiveSpawn>,
        /// How each captured external program of the line ended (the host's
        /// `ExecResult::external_ends`).
        external_ends: Vec<ExternalEnd>,
        value: SendValue,
        new_rust_cells: Vec<String>,
    }

    /// True for full-screen TUI or interactive REPL programs that genuinely need a foreground
    /// keyboard-attached PTY rather than non-blocking background execution.
    fn is_interactive_tty_cmd(trimmed: &str) -> bool {
        if trimmed.contains('|') {
            return false;
        }
        let mut parts = trimmed.split_whitespace();
        let Some(raw_cmd) = parts.next() else {
            return false;
        };
        let cmd = raw_cmd.trim_start_matches('^').rsplit('/').next().unwrap_or(raw_cmd);
        let has_args = parts.next().is_some();
        match cmd {
            "vim" | "nvim" | "vi" | "hx" | "nano" | "emacs" | "less" | "more" | "man" | "top"
            | "htop" | "btop" | "ssh" | "tmux" | "screen" | "fzf" | "lazygit" | "gitui"
            | "tig" | "claude" | "codex" | "bash" | "zsh" | "fish" | "sh" | "sudo" | "watch"
            | "yazi" | "ranger" | "k9s" => true,
            "python" | "python3" | "node" | "bun" | "irb" | "sqlite3" | "psql" | "redis-cli" => {
                !has_args
            }
            _ => false,
        }
    }

    /// EngineState's Rc storage stays on the UI thread. Copy only bindings the
    /// parsed job reads from the submission fork, without sharing those Rc handles.
    struct JobBindings {
        values: std::collections::BTreeMap<String, (SendValue, bool)>,
        bytes_left: usize,
    }

    impl JobBindings {
        fn capture(&mut self, state: &EngineState<'_>, name: &str) -> bool {
            if matches!(name, "env" | "in") || self.values.contains_key(name) {
                return true;
            }
            let Some(slot) = state.get_var(name) else {
                // Preserve an undefined variable as undefined on the worker.
                return true;
            };
            // A closure or cell path has only a display representation in SendValue.
            let Some(left) = self.bytes_left.checked_sub(core::mem::size_of::<String>())
                .and_then(|left| left.checked_sub(name.len())) else {
                return false;
            };
            self.bytes_left = left;
            let Some(value) = SendValue::from_value(&slot.value, JOB_DEPTH, &mut self.bytes_left, true) else {
                return false;
            };
            self.values.insert(name.to_owned(), (value, slot.mutable));
            true
        }

        fn capture_expr(&mut self, state: &EngineState<'_>, expr: &blaze_sh::ast::Expr<'_>, depth: usize) -> bool {
            use blaze_sh::ast::{ExprKind, InterpPart};
            let Some(child) = depth.checked_sub(1) else { return false };
            match &expr.kind {
                ExprKind::Nothing | ExprKind::Bool(_) | ExprKind::Int(_) | ExprKind::Float(_)
                | ExprKind::String(_) | ExprKind::Size(_) | ExprKind::Duration(_) => true,
                ExprKind::Var(name) => self.capture(state, name.as_ref()),
                ExprKind::DotSubject => self.capture(state, "_"),
                ExprKind::CellPath { base, .. } | ExprKind::Flatten { base }
                | ExprKind::Unary { expr: base, .. } => self.capture_expr(state, base.inner(), child),
                ExprKind::Binary { left, right, .. } | ExprKind::IndexSlice { base: left, index: right } =>
                    self.capture_expr(state, left.inner(), child) && self.capture_expr(state, right.inner(), child),
                ExprKind::Interpolated(parts) => parts.as_slice().iter().all(|part| match part {
                    InterpPart::Literal(_) => true,
                    InterpPart::Expr(expr) => self.capture_expr(state, expr, child),
                }),
                ExprKind::List(items) => items.as_slice().iter().all(|item| self.capture_expr(state, item, child)),
                ExprKind::Record(fields) => fields.as_slice().iter().all(|(_, v)| self.capture_expr(state, v, child)),
                ExprKind::Table { .. } | ExprKind::Closure { .. } | ExprKind::Filter { .. }
                | ExprKind::Project { .. } | ExprKind::BarePath(_) | ExprKind::Range { .. }
                | ExprKind::Pipeline(_) | ExprKind::Call(_) | ExprKind::If { .. }
                | ExprKind::Match { .. } | ExprKind::Try { .. } | ExprKind::Block(_)
                | ExprKind::RustCell { .. } => false,
            }
        }

        fn restore(self, state: &mut EngineState<'static>) {
            for (name, (value, mutable)) in self.values {
                state.set_var(&name, value.into_value(state.alloc()), mutable);
            }
        }
    }

    fn async_bindings(trimmed: &str, state: &EngineState<'_>) -> Option<JobBindings> {
        use blaze_sh::ast::{CallArg, ExprKind, Stmt};

        let Ok(block) = blaze_sh::parse(trimmed, state.alloc()) else {
            return None;
        };
        let multiple = block.stmts.as_slice().len() > 1;
        if !multiple && is_interactive_tty_cmd(trimmed) {
            return None;
        }
        // A statement starts a fresh pipeline. Only the last statement can take
        // the foreground PTY, which the worker hands back to the UI.
        let pipelines = block.stmts.as_slice().iter().map(|stmt| {
            let Stmt::Expr(expr) = stmt else {
                return None;
            };
            if let ExprKind::Pipeline(stages) = &expr.kind {
                Some(stages.as_slice())
            } else {
                Some(core::slice::from_ref(expr))
            }
        });
        let mut slow = false;
        let mut needs_previous = false;
        for stages in pipelines.clone() {
            let mut has_input = false;
            for stage in stages? {
                let ExprKind::Call(call) = &stage.kind else {
                    slow |= matches!(&stage.kind, ExprKind::RustCell { .. });
                    has_input = false;
                    continue;
                };
                let head = call.head.as_ref();
                if !call.forced_external {
                    if state.aliases.contains_key(head) || state.defs.contains_key(head)
                        || matches!(head, "cd" | "z" | "use" | "fork" | "which" | "help")
                        || (multiple && matches!(head, "save" | "cp" | "mv" | "rm" | "mkdir" | "touch"))
                    {
                        return None;
                    }
                    if blaze_sh::is_builtin(head) {
                        // These commands can implicitly read `$_` on Nothing input.
                        needs_previous |= !has_input && matches!(
                            head, "length" | "count" | "top" | "freq" | "find" | "schema" | "describe"
                        );
                        slow |= head == "sleep"
                            || (multiple && matches!(head, "ls" | "tree" | "open" | "ps" | "sys"));
                        has_input = matches!(head, "lines" | "length" | "count");
                        continue;
                    }
                }
                slow = true;
                has_input = true; // Captured externals always return Value::Output.
            }
        }
        // Avoid copying any large inputs for commands staying on the UI thread.
        let mut bindings = JobBindings { values: std::collections::BTreeMap::new(), bytes_left: JOB_BYTES };
        if !slow || (needs_previous && !bindings.capture(state, "_")) {
            return None;
        }
        for stages in pipelines {
            for stage in stages? {
                if matches!(&stage.kind, ExprKind::RustCell { .. }) {
                    continue;
                }
                let ExprKind::Call(call) = &stage.kind else {
                    if !bindings.capture_expr(state, stage, JOB_DEPTH) {
                        return None;
                    }
                    continue;
                };
                for arg in &call.args {
                    let value = match arg {
                        CallArg::Positional(value) | CallArg::Flag { value: Some(value), .. } => value,
                        CallArg::Flag { value: None, .. } => continue,
                    };
                    if !bindings.capture_expr(state, value, JOB_DEPTH) {
                        return None;
                    }
                }
            }
        }
        Some(bindings)
    }

    #[test]
    fn worker_rejects_session_writes_and_shadowed_commands_but_captures_reads() {
        let state = EngineState::new("/", &[], Alloc::global());
        let mut machine = blaze_sh::Machine::new("def localcmd [] { 1 }\nalias shortcut = echo", state);
        let blaze_sh::Step::Done(out) = machine.step() else {
            panic!("definitions need no host effects");
        };
        assert_eq!(out.exit_code, 0);
        let state = &out.state;
        for line in [
            "localcmd", "shortcut", "^tool | localcmd", "^tool | shortcut",
            "^tool; cd /", "^tool | cd /", "sleep $duration | fork branch",
            "^tool | which shortcut", "try { fork branch } catch { 0 } | ^cat", "vim",
        ] {
            assert!(async_bindings(line, state).is_none(), "{line}");
        }
        for line in [
            "^shortcut", "tool --name=abc", "^tool 'a;b' | lines | length",
            "echo abc | ^tool", "sleep 1sec", "rust { 1 }", ":rs 1",
            "^tool $x", "^tool --name=$x", "^tool | echo $_", "sleep 1sec | length",
            "sleep $env.DURATION", "| ^tool",
        ] {
            assert!(async_bindings(line, state).is_some(), "{line}");
        }
    }

    #[test]
    fn worker_requires_every_statement_to_be_read_only_and_one_to_block() {
        let state = EngineState::new("/", &[], Alloc::global());
        for line in [
            "sleep 3600; pwd", "pwd; sleep 1sec", "^tool; pwd", "pwd; rust { 1 }",
            "rust { 1 }; rust { 2 }", "ls; pwd",
        ] {
            assert!(async_bindings(line, &state).is_some(), "{line}");
        }
        for line in [
            "pwd; pwd", "sleep 1sec; $env.X = 1", "sleep 1sec; cd /tmp",
            "sleep 1sec; z /tmp", "sleep 1sec; use foo", "let x = 1; sleep 1sec",
            "sleep 1sec; fork branch", "sleep 1sec; touch foo",
        ] {
            assert!(async_bindings(line, &state).is_none(), "{line}");
        }
    }

    #[test]
    fn worker_captures_reads_across_statements_and_resets_pipeline_input() {
        let alloc = Alloc::global();
        let mut state = EngineState::new("/", &[], alloc);
        state.set_var("before", Value::Int(1), false);
        state.set_var("after", Value::Int(2), true);
        state.set_var("_", Value::Int(3), false);
        let bindings = async_bindings("echo $before; ^tool; length; echo $after", &state).unwrap();
        let mut worker = EngineState::new("/", &[], alloc);
        bindings.restore(&mut worker);
        for (name, expected) in [("before", 1), ("after", 2), ("_", 3)] {
            assert!(matches!(&worker.get_var(name).unwrap().value, Value::Int(n) if *n == expected));
        }
    }

    #[test]
    fn worker_captures_expression_pipeline_inputs_from_the_submission() {
        let alloc = Alloc::global();
        let mut state = EngineState::new("/", &[], alloc);
        state.set_var("x", Value::string("named", alloc), false);
        state.set_var("_", Value::string("previous", alloc), false);
        for (line, expected) in [("$x | ^cat", "named"), ("| ^cat", "previous"), ("'' | ^cat", "")] {
            let bindings = async_bindings(line, &state).unwrap();
            let mut worker = EngineState::new("/", &[], alloc);
            bindings.restore(&mut worker);
            let mut machine = blaze_sh::Machine::new(line, worker);
            let blaze_sh::Step::Need(blaze_sh::Request::SpawnExternal { stdin: Some(bytes), .. })
                = machine.step() else {
                panic!("expected piped stdin for {line}");
            };
            assert_eq!(bytes.as_slice(), expected.as_bytes());
        }
    }

    #[test]
    fn worker_sleep_uses_the_submitted_duration_and_watch() {
        let mut state = EngineState::new("/", &[], Alloc::global());
        state.set_var("duration", Value::Duration(Nanos(1_000_000_000)), true);
        let mut nested = blaze_sh::PVec::new(state.alloc());
        nested.push(Value::CellPath(blaze_own::Rc::from_slice_in(&[], state.alloc())));
        state.set_var("_", Value::List(nested), false);
        assert!(async_bindings("sleep $duration | length", &state).is_none());
        assert!(async_bindings("^tool | length", &state).is_some());
        let line = "sleep $duration";
        let bindings = async_bindings(line, &state.fork()).unwrap();
        state.set_var("duration", Value::Int(0), true);
        let mut worker = EngineState::new("/", &[], Alloc::global());
        bindings.restore(&mut worker);
        let mut machine = blaze_sh::Machine::new(line, worker.fork());
        assert!(matches!(machine.step(), blaze_sh::Step::Need(blaze_sh::Request::Sleep {
            duration: Nanos(1_000_000_000),
        })));
        let watch = RunWatch::new(Instant::now());
        watch.cancel();
        let run = run_command_line(line, worker, RunOpts {
            allow_interactive_pty: true,
            watch: Some(&watch),
            capture_deadline: core::time::Duration::from_secs(2),
        });
        assert_eq!(run.outcome.exit_code, 130);
    }

    fn enter_command(editor: &mut Editor, popup_engaged: bool) -> Option<String> {
        if popup_engaged {
            if !editor.apply_selected_completion() {
                editor.dismiss_completions();
                return None;
            }
        } else {
            editor.try_expand_abbreviation();
        }
        Some(editor.take_submitted())
    }

    #[test]
    fn enter_with_an_expired_selection_keeps_the_command() {
        let mut editor = Editor::new();
        editor.set_text("git st".to_owned());
        assert_eq!(enter_command(&mut editor, true), None);
        assert_eq!(editor.text, "git st");
    }

    fn record_native(
        store: &mut BlockStore, command: &str, prompt: PromptInfo, started_ms: u64,
        duration_ns: u64, code: i32, body: BlockBody,
    ) -> BlockId {
        let state = store.active_state().fork();
        let id = store.record_block(
            command.to_owned(), prompt, state.fork(), state, started_ms,
            duration_ns / 1_000_000, code, body,
        );
        store.finish_run(id, code, duration_ns, |_| {});
        id
    }

    #[test]
    fn native_commands_refresh_historical_and_live_exit_status() {
        let mut state = EngineState::new("/", &[], Alloc::global());
        state.last_exit = 12;
        let mut store = BlockStore::new(state);
        for (name, code) in [("term", 1), ("sysmon", 0)] {
            let before = store.active_state().last_exit;
            let id = record_native(
                &mut store, name, PromptInfo::from_cwd("/", "/", before, 0),
                0, 0, code, BlockBody::Value(Value::Nothing),
            );
            let block = store.block(id).unwrap();
            assert_eq!(block.state_before.last_exit, before);
            assert_eq!(block.state_after.last_exit, code);
            assert_eq!(store.active_state().last_exit, code);
        }
    }

    fn wheel_terminal(store: &BlockStore, id: BlockId) -> Option<&Terminal<'static>> {
        let BlockBody::Terminal { term, running: true, .. } = &store.block(id)?.body else {
            return None;
        };
        if term.flags().mouse_event != blaze_vt::terminal::MouseEvents::None
            || store.is_terminal_on_alternate_screen(id)
        {
            return Some(term);
        }
        None
    }

    #[test]
    fn wheel_targets_only_a_terminal_requesting_mouse_or_alternate_scroll() {
        let alloc = Alloc::global();
        let state = EngineState::new("/", &[], alloc);
        let mut store = BlockStore::new(state.fork());
        let id = store.record_block(
            "app".to_owned(), PromptInfo::from_cwd("/", "/", 0, 0), state.fork(), state,
            0, 0, 0, BlockBody::Terminal {
                term: Terminal::new_in(VtOpts::new(80, 24, 1 << 16), alloc).unwrap(),
                running: true, exit_code: None, pid: None,
            },
        );
        assert!(wheel_terminal(&store, id).is_none());
        let BlockBody::Terminal { term, .. } = &mut store.block_mut(id).unwrap().body else {
            panic!("expected terminal");
        };
        term.feed(b"\x1b[?1000h");
        assert!(wheel_terminal(&store, id).is_some());
    }

    fn copy_to_pasteboard(text: &str) {
        if text.is_empty() {
            return;
        }
        let pb = NSPasteboard::generalPasteboard();
        // SAFETY: valid static AppKit pasteboard type.
        let t = unsafe { NSPasteboardTypeString };
        pb.clearContents();
        pb.setString_forType(&NSString::from_str(text), t);
    }

    /// Collect all live child PTY and background-job PIDs across every pane & tab so the
    /// folder-process monitor knows which processes belong to which `blaze-shell` pane/TUI.
    fn collect_shell_pane_pids(
        wm: &TileManager<'_>,
        panes: &std::collections::BTreeMap<PaneId, ShellApp>,
    ) -> Vec<blaze_sysmon::ShellPanePid> {
        let mut out = Vec::new();
        let mut pane_num = 0u32;
        let mut leaves = Vec::new();
        for tab in wm.tabs() {
            leaves.clear();
            tab.root.collect_leaves(&mut leaves);
            for &pid in &leaves {
                pane_num = pane_num.saturating_add(1);
                let Some(pane) = panes.get(&pid) else {
                    continue;
                };
                if let Some(ap) = &pane.active_pty {
                    let is_alt = pane
                        .store
                        .block(ap.block_id)
                        .is_some_and(|b| {
                            matches!(
                                &b.body,
                                BlockBody::Terminal { term, running: true, .. }
                                    if matches!(term.active(), blaze_vt::terminal::Which::Alternate)
                            )
                        });
                    out.push(blaze_sysmon::ShellPanePid {
                        pid: ap.pty.pid(),
                        pane_id: u64::from(pid.0),
                        block_id: ap.block_id.0,
                        pane_number: pane_num,
                        is_alt_screen: is_alt,
                    });
                }
                for blk in pane.store.active_blocks() {
                    if let BlockBody::Running { run, .. } = &blk.body {
                        let Some(p) = run.pid() else { continue };
                        out.push(blaze_sysmon::ShellPanePid {
                            pid: p,
                            pane_id: u64::from(pid.0),
                            block_id: blk.id.0,
                            pane_number: pane_num,
                            is_alt_screen: false,
                        });
                    }
                }
            }
        }
        out
    }

    /// Hydrate a hovered `CommandToken` into a rich `HoverKind::CommandExplain` popover using
    /// `blaze-cli-spec` (`man` page + `--help` + fish + curated specs) and `blaze-sh` builtins.
    fn hydrate_command_explain(
        source: &str,
        token_start: usize,
        token_end: usize,
        path_env: &str,
        home: Option<&str>,
    ) -> Option<HoverKind> {
        use blaze_cli_spec::explain::TokenRole;
        let alloc = Alloc::global();
        let tokens = blaze_sh::Scoped::new(blaze_cli_spec::explain::tokenize_command_spans(source, alloc), alloc);
        let tok = tokens.as_slice()
            .iter()
            .find(|t| t.start == token_start && t.end == token_end)?;
        let cmd = tok.cmd_base.as_str();
        let sub = tok.subcmd.as_ref().map(|s| s.as_str());
        let spec = if !cmd.is_empty() {
            let sub_for_spec = match tok.role {
                TokenRole::Command | TokenRole::Subcommand => None,
                TokenRole::Flag | TokenRole::FlagValue | TokenRole::Arg
                | TokenRole::Operator | TokenRole::Variable | TokenRole::Redir => sub,
            };
            blaze_shell::cli_spec_driver::lookup_nonblocking(cmd, sub_for_spec, path_env, home)
                .or_else(|| {
                    if sub_for_spec.is_some() {
                        blaze_shell::cli_spec_driver::lookup_nonblocking(cmd, None, path_env, home)
                    } else {
                        None
                    }
                })
        } else {
            None
        };
        let man_summary = match tok.role {
            TokenRole::Command if !cmd.is_empty() => {
                blaze_shell::cli_spec_driver::lookup_man_summary_nonblocking(cmd, None)
            }
            TokenRole::Subcommand if !cmd.is_empty() => {
                blaze_shell::cli_spec_driver::lookup_man_summary_nonblocking(cmd, Some(tok.text.as_str()))
            }
            TokenRole::Command | TokenRole::Subcommand | TokenRole::Flag
            | TokenRole::FlagValue | TokenRole::Arg | TokenRole::Operator
            | TokenRole::Variable | TokenRole::Redir => None,
        };
        let builtin_summary = match tok.role {
            TokenRole::Command => {
                if matches!(cmd, "top" | "btop" | "htop" | "sysmon") {
                    Some("Native Metal Activity & Apple Silicon GPU Monitor (process tree + app icons)")
                } else {
                    blaze_sh::BUILTIN_SPECS
                        .iter()
                        .find(|b| b.name == cmd)
                        .map(|b| b.summary)
                }
            }
            TokenRole::Subcommand | TokenRole::Flag
            | TokenRole::FlagValue | TokenRole::Arg | TokenRole::Operator
            | TokenRole::Variable | TokenRole::Redir => None,
        };
        let exp = blaze_cli_spec::explain::explain_token_in(
            tok,
            spec.as_deref(),
            man_summary.as_deref(),
            builtin_summary,
            alloc,
        )?;
        Some(HoverKind::CommandExplain {
            source: source.to_owned(),
            token_start,
            token_end,
            badge: exp.badge,
            title: exp.title.as_str().to_owned(),
            summary: exp.summary.as_str().to_owned(),
            details: exp
                .details
                .iter()
                .map(|d| (d.tag.as_str().to_owned(), d.text.as_str().to_owned()))
                .collect(),
            source_note: exp.source_note.as_str().to_owned(),
        })
    }

    // These keys have no dedicated arm in the editor, sysmon or overlay key
    // dispatchers. They can still supply text or trigger application shortcuts.
    macro_rules! non_shortcut_keys {
        () => {
            (Key::Unidentified | Key::Backquote | Key::Backslash | Key::BracketRight | Key::Comma
            | Key::Digit0 | Key::Digit1 | Key::Digit2 | Key::Digit3 | Key::Digit4 | Key::Digit5
            | Key::Digit6 | Key::Digit7 | Key::Digit8 | Key::Digit9 | Key::Equal | Key::IntlBackslash
            | Key::IntlRo | Key::IntlYen | Key::KeyD | Key::KeyG | Key::KeyH | Key::KeyI | Key::KeyJ
            | Key::KeyM | Key::KeyO | Key::KeyQ | Key::KeyS | Key::KeyT | Key::KeyV | Key::KeyX
            | Key::KeyY | Key::KeyZ | Key::Minus | Key::Period | Key::Quote | Key::Semicolon
            | Key::Slash | Key::AltLeft | Key::AltRight | Key::CapsLock | Key::ContextMenu
            | Key::ControlLeft | Key::ControlRight | Key::MetaLeft | Key::MetaRight | Key::ShiftLeft
            | Key::ShiftRight | Key::Convert | Key::KanaMode | Key::NonConvert | Key::Help
            | Key::Insert | Key::NumLock | Key::Numpad0 | Key::Numpad1 | Key::Numpad2 | Key::Numpad3
            | Key::Numpad4 | Key::Numpad5 | Key::Numpad6 | Key::Numpad7 | Key::Numpad8 | Key::Numpad9
            | Key::NumpadAdd | Key::NumpadBackspace | Key::NumpadClear | Key::NumpadClearEntry
            | Key::NumpadComma | Key::NumpadDecimal | Key::NumpadDivide | Key::NumpadEqual
            | Key::NumpadMemoryAdd | Key::NumpadMemoryClear | Key::NumpadMemoryRecall
            | Key::NumpadMemoryStore | Key::NumpadMemorySubtract | Key::NumpadMultiply
            | Key::NumpadParenLeft | Key::NumpadParenRight | Key::NumpadSubtract | Key::NumpadSeparator
            | Key::NumpadUp | Key::NumpadDown | Key::NumpadRight | Key::NumpadLeft | Key::NumpadBegin
            | Key::NumpadHome | Key::NumpadEnd | Key::NumpadInsert | Key::NumpadDelete
            | Key::NumpadPageUp | Key::NumpadPageDown | Key::F1 | Key::F2 | Key::F3 | Key::F4 | Key::F5
            | Key::F6 | Key::F7 | Key::F8 | Key::F9 | Key::F10 | Key::F11 | Key::F12 | Key::F13
            | Key::F14 | Key::F15 | Key::F16 | Key::F17 | Key::F18 | Key::F19 | Key::F20 | Key::F21
            | Key::F22 | Key::F23 | Key::F24 | Key::F25 | Key::FnLock | Key::PrintScreen
            | Key::ScrollLock | Key::Pause | Key::BrowserBack | Key::BrowserFavorites
            | Key::BrowserForward | Key::BrowserHome | Key::BrowserRefresh | Key::BrowserSearch
            | Key::BrowserStop | Key::Eject | Key::LaunchApp1 | Key::LaunchApp2 | Key::LaunchMail
            | Key::MediaPlayPause | Key::MediaSelect | Key::MediaStop | Key::MediaTrackNext
            | Key::MediaTrackPrevious | Key::Power | Key::Sleep | Key::AudioVolumeDown
            | Key::AudioVolumeMute | Key::AudioVolumeUp | Key::WakeUp | Key::Copy | Key::Cut
            | Key::Paste)
        };
    }

    fn digit_slot(key: Key) -> Option<usize> {
        [
            Key::Digit1, Key::Digit2, Key::Digit3, Key::Digit4, Key::Digit5,
            Key::Digit6, Key::Digit7, Key::Digit8, Key::Digit9,
        ].iter().position(|&digit| digit == key).map(|i| i + 1)
    }

    fn focus_direction(key: Key) -> Option<FocusDir> {
        if matches!(key, Key::ArrowLeft | Key::KeyH) {
            Some(FocusDir::Left)
        } else if matches!(key, Key::ArrowRight | Key::KeyL) {
            Some(FocusDir::Right)
        } else if matches!(key, Key::ArrowUp | Key::KeyK) {
            Some(FocusDir::Up)
        } else if matches!(key, Key::ArrowDown | Key::KeyJ) {
            Some(FocusDir::Down)
        } else {
            None
        }
    }

    fn to_vim_key(key: Key, text: &str, ctrl: bool, alt: bool, shift: bool) -> Option<VimKeyEvent> {
        let mods = VimMods { ctrl, alt, shift };
        let code = match key {
            Key::Escape => VimKeyCode::Escape,
            Key::Enter | Key::NumpadEnter => VimKeyCode::Enter,
            Key::Backspace => VimKeyCode::Backspace,
            Key::Delete => VimKeyCode::Delete,
            Key::ArrowLeft => VimKeyCode::Left,
            Key::ArrowRight => VimKeyCode::Right,
            Key::ArrowUp => VimKeyCode::Up,
            Key::ArrowDown => VimKeyCode::Down,
            Key::Home => VimKeyCode::Home,
            Key::End => VimKeyCode::End,
            Key::Tab => VimKeyCode::Tab,
            non_shortcut_keys!() | Key::BracketLeft | Key::KeyA | Key::KeyB | Key::KeyC | Key::KeyE
            | Key::KeyF | Key::KeyK | Key::KeyL | Key::KeyN | Key::KeyP | Key::KeyR | Key::KeyU
            | Key::KeyW | Key::Space | Key::PageDown | Key::PageUp => {
                if ctrl {
                    let ch = if key == Key::KeyR {
                        'r'
                    } else if key == Key::BracketLeft {
                        '['
                    } else {
                        return None;
                    };
                    VimKeyCode::Char(ch)
                } else {
                    let ch = text.chars().next()?;
                    if ch.is_control() {
                        return None;
                    }
                    VimKeyCode::Char(ch)
                }
            }
        };
        Some(VimKeyEvent { code, mods })
    }

    struct ShellApp {
        store: BlockStore,
        editor: Editor,
        prompt: PromptInfo,
        home: String,
        git_worker: GitStatusWorker,
        scroll_y: f32,
        auto_scroll_bottom: bool,
        scroll_to_block: Option<BlockId>,
        active_pty: Option<ActivePty>,
        /// Whether the PTY fills the pane. Alternate-screen TUIs (`claude`, `vim`, `htop`) move into
        /// a dedicated pane with this set (`[terminal] alt_screen = "pane"`, the default); with
        /// `"inline"` they stay in the scrollback. `Cmd+Shift+F` (or the block `⤢` pill) toggles it.
        pty_fullscreen: bool,
        /// When an inline PTY is running (`!pty_fullscreen`), whether keyboard & scroll focus is
        /// captured by the inline PTY (`true`) or returned to the shell composer (`false`).
        pty_focused: bool,
        /// Optional row-count override for the inline PTY box, adjusted with `Cmd+Opt+`/`-`/`0`
        /// while focused inside the inline alternate-screen terminal.
        pty_inline_rows_override: Option<u16>,
        /// This pane's text size in points; `Cmd+=`/`Cmd+-`/`Cmd+0` change it for this pane only.
        font_points: f64,
        /// `Some(origin)` when this pane exists only for one alternate-screen program moved here
        /// from pane `origin` (`[terminal] alt_screen = "pane"`): it is never moved again and it
        /// closes when the program exits, handing focus back to `origin`.
        dedicated_tui: Option<PaneId>,
        /// The running terminal block whose alternate-screen placement was already decided (moved,
        /// kept inline by config, or refused with an error), so the decision is made once.
        alt_screen_settled: Option<BlockId>,
        active_sysmon: Option<BlockId>,
        sysmon_fullscreen: bool,
        last_sysmon_tick: Instant,
        yazi: Option<YaziState>,
        agent_hub: Option<AgentHub>,
        agent_seq: usize,
        last_scene: Scene,
        job_tx: mpsc::Sender<AsyncJobDone>,
        job_rx: mpsc::Receiver<AsyncJobDone>,
        running_jobs: usize,
        output_seq: u64,
    }

    impl ShellApp {
        fn new_in(initial_cwd: Option<&str>) -> Self {
            let alloc = Alloc::global();
            let cwd = initial_cwd
                .filter(|p| std::path::Path::new(p).is_dir())
                .map(str::to_owned)
                .unwrap_or_else(|| {
                    std::env::current_dir()
                        .map(|p| p.to_string_lossy().into_owned())
                        .unwrap_or_else(|_| "/".to_owned())
                });
            let home = std::env::var("HOME").unwrap_or_else(|_| "/".to_owned());
            blaze_shell::config::ensure_default_config(&home);
            let env_owned = super::text_environment(std::env::vars_os());
            let env_refs: Vec<(&str, &str)> = env_owned
                .iter()
                .map(|(k, v)| (k.as_str(), v.as_str()))
                .collect();
            let state = EngineState::new(&cwd, &env_refs, alloc);
            let prompt = PromptInfo::from_cwd(&cwd, &home, 0, 0);
            let git_worker = GitStatusWorker::spawn();
            git_worker.request(&cwd);
            let mut editor = Editor::new();
            editor.load_user_abbreviations(&home);
            editor.load_persistent_history(&home);
            let local_host = editor.local_host.clone();
            editor.zoxide.record_visit(&local_host, &cwd, now_ns());
            let (job_tx, job_rx) = mpsc::channel();

            Self {
                store: BlockStore::new(state),
                editor,
                prompt,
                home,
                git_worker,
                scroll_y: 0.0,
                auto_scroll_bottom: false,
                scroll_to_block: None,
                active_pty: None,
                pty_fullscreen: false,
                pty_focused: false,
                pty_inline_rows_override: None,
                font_points: FONT_POINTS,
                dedicated_tui: None,
                alt_screen_settled: None,
                active_sysmon: None,
                sysmon_fullscreen: false,
                last_sysmon_tick: Instant::now(),
                yazi: None,
                agent_hub: None,
                agent_seq: 0,
                last_scene: Scene::new(),
                job_tx,
                job_rx,
                running_jobs: 0,
                output_seq: 0,
            }
        }

        fn cwd(&self) -> &str {
            self.store.active_state().cwd.as_ref()
        }

        fn pty_accepts_input(&self) -> bool {
            (self.pty_fullscreen || self.pty_focused)
                && self.active_pty.as_ref().is_some_and(|ap| {
                    self.store.active_branch().blocks.binary_search(&ap.block_id).is_ok()
                })
        }

        fn send_pty_focus_event(&mut self, focused: bool) {
            let Some(ap) = &self.active_pty else { return };
            if let Some(BlockBody::Terminal { term, running: true, .. }) =
                self.store.block_mut(ap.block_id).map(|blk| &mut blk.body)
            {
                term.set_focused(focused);
                let seq = blaze_vt::input::focus::encode(
                    if focused {
                        blaze_vt::input::focus::FocusEvent::Gained
                    } else {
                        blaze_vt::input::focus::FocusEvent::Lost
                    },
                    blaze_vt::input::focus::FocusOpts {
                        reporting: term.mode(blaze_vt::terminal::Mode::FocusEvent),
                    },
                );
                if !seq.is_empty() {
                    ap.pty.write_all(seq);
                }
            }
        }

        fn set_pty_focus(&mut self, focused: bool) -> bool {
            if self.pty_focused == focused {
                return false;
            }
            self.pty_focused = focused;
            self.send_pty_focus_event(focused);
            true
        }

        fn process_tag(&self) -> Option<&'static str> {
            if self.yazi.is_some() {
                Some("y")
            } else if self.agent_hub.is_some() {
                Some("agent")
            } else if self.active_pty.is_some() {
                Some("tty")
            } else {
                None
            }
        }

        /// Bind `$_`, `$last`, and `$_<seq>` in `state` so any subsequent command can pipe or
        /// inspect previous outputs with zero copying (O(1) CoW persistent values!).
        /// For `__blaze_schema` meta-cards (e.g. `open Cargo.lock | schema` or `schema $lock`),
        /// binds `$_` and `$last` to the inspected subject value (`__blaze_schema_subject`) so
        /// immediately clicking or typing `.package.source` queries the inspected data!
        fn bind_output_refs(seq: &mut u64, state: &mut EngineState<'static>, val: &Value<'static>) {
            if matches!(val, Value::Nothing | Value::Error(_)) {
                return;
            }
            *seq = seq.saturating_add(1);
            let effective_subject = match val {
                Value::Record(r) if blaze_shell::schema_view::is_schema_record(r) => {
                    r.get(blaze_sh::schema::SCHEMA_SUBJECT_KEY).cloned()
                }
                Value::Record(_) | Value::List(_) | Value::Table(_)
                | Value::Closure(_) | Value::CellPath(_) | Value::Nothing
                | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Size(_)
                | Value::Duration(_) | Value::Date(_) | Value::Range(_) | Value::String(_)
                | Value::Path { .. } | Value::Binary(_) | Value::Output(_) | Value::Error(_) => {
                    Some(val.clone())
                }
            };
            if let Some(subj) = effective_subject {
                state.set_var("_", subj.clone(), false);
                state.set_var("last", subj, false);
            }
            let numbered = format!("_{}", *seq);
            state.set_var(&numbered, val.clone(), false);
        }

        fn fork_branch(&mut self) {
            self.store.fork_active_branch(None);
            self.refresh_prompt(self.prompt.last_exit, self.prompt.last_duration_ms);
        }

        fn refresh_prompt(&mut self, last_exit: i32, last_duration_ms: u64) {
            let cwd = self.store.active_state().cwd.as_ref().to_owned();
            let prev_status = if self.prompt.cwd == cwd {
                self.prompt.git_status.clone()
            } else {
                None
            };
            self.prompt = PromptInfo::from_cwd(&cwd, &self.home, last_exit, last_duration_ms);
            if let Some(st) = prev_status {
                self.prompt.git_branch = Some(st.branch.clone());
                self.prompt.git_detached = st.detached;
                self.prompt.git_status = Some(st);
            }
            self.git_worker.request(&cwd);
        }

        fn recent_table_columns(&self) -> Vec<String> {
            for blk in self.store.active_blocks().iter().rev() {
                if let BlockBody::Value(Value::Table(t)) = &blk.body {
                    return t.columns.iter().map(|c| c.as_ref().to_owned()).collect();
                }
            }
            Vec::new()
        }

        fn refresh_editor_assist(&mut self, open_popup: bool) {
            let st = self.store.active_state().fork();
            let cols = self.recent_table_columns();
            if let Ok(home) = std::env::var("HOME") {
                self.editor.auto_popup = blaze_shell::config::load_cached(&home).auto_popup;
            }
            self.editor.refresh_assist(&st, &cols, open_popup);
        }

        fn submit_command(
            &mut self,
            src: &str,
            term_cols: u16,
            term_rows: u16,
            cell_px: (u32, u32),
            allow_async: bool,
        ) {
            let trimmed = src.trim();
            if trimmed.is_empty() {
                return;
            }
            if trimmed == "clear" {
                self.store.clear_active_branch();
                self.scroll_y = 0.0;
                return;
            }

            // 1. Native `y` / `y <dir>`: built-in Yazi-class 3-column GPU file manager with previews!
            let first_tok = trimmed.split([' ', '\t']).next().unwrap_or("");
            let native = match first_tok {
                "cd" | "z" | "y" | "agent" | "top" | "btop" | "htop" | "sysmon" =>
                    native_words(trimmed, first_tok),
                _ => None,
            };
            if let Some(args) = native.as_deref().filter(|args| first_tok == "y" && args.len() <= 1) {
                let target_dir = if let Some(arg) = args.first() {
                    let p = blaze_shell::host::resolve_path(arg, &self.prompt.cwd, &self.home);
                    if p.is_dir() { p } else { PathBuf::from(&self.prompt.cwd) }
                } else {
                    PathBuf::from(&self.prompt.cwd)
                };
                self.yazi = Some(YaziState::open(&target_dir));
                return;
            }

            // 2. Native `agent`: unified multi-server interactive Agent Hub / prompt launcher!
            if let Some(args) = native.as_deref().filter(|_| first_tok == "agent") {
                if args.is_empty() {
                    let local_host = self.editor.local_host.clone();
                    let home = self.home.clone();
                    let cwd = self.prompt.cwd.clone();
                    self.agent_hub = Some(AgentHub::open(
                        &local_host, &home, &cwd, ActivePty::managed_agents(&self.active_pty),
                    ));
                    return;
                }
                // `agent "<prompt>"` or `agent --host <srv> "<prompt>"`: launch an interactive agent session!
                let remote = trimmed.strip_prefix("agent").is_some_and(|rest| {
                    rest.trim_start().split([' ', '\t']).next() == Some("--host")
                });
                let (target_host, prompt_text) = if remote {
                    let [_, host, prompt @ ..] = args else {
                        eprintln!("blaze-shell: agent --host requires an SSH destination");
                        return;
                    };
                    (host.clone(), prompt.join(" "))
                } else {
                    (self.editor.local_host.clone(), args.join(" "))
                };
                self.launch_agent_session(
                    &target_host,
                    remote,
                    &self.prompt.cwd.clone(),
                    if prompt_text.is_empty() { None } else { Some(prompt_text) },
                    term_cols,
                    term_rows,
                    cell_px,
                );
                return;
            }

            // 2b. Native Metal Activity & GPU Monitor (`top` / `btop` / `htop` / `sysmon`).
            // Use `^top` to bypass and run external `/usr/bin/top` on a PTY if ever needed.
            if first_tok == "term" {
                let t0 = Instant::now();
                let started_ms = now_ms();
                let res = blaze_shell::term_server::split_shell_tokens(trimmed).and_then(|tokens| {
                    let srv = blaze_shell::term_server::start_global(&self.home);
                    blaze_shell::term_server::exec_term_command(
                        &srv, &self.prompt.cwd, tokens.get(1..).unwrap_or(&[]),
                    )
                });
                let dur_ns = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
                let (exit_code, body) = match res {
                    Ok(val) => (0, BlockBody::Value(val)),
                    Err(msg) => (
                        1,
                        BlockBody::Error {
                            err: blaze_sh::ShellError::new(
                                blaze_sh::ErrorKind::External,
                                Span::from_usize(0, trimmed.len()),
                                &msg,
                                Alloc::global(),
                            ),
                        },
                    ),
                };
                record_native(
                    &mut self.store, trimmed, self.prompt.clone(), started_ms, dur_ns, exit_code, body,
                );
                self.refresh_prompt(exit_code, dur_ns / 1_000_000);
                self.auto_scroll_bottom = true;
                self.scroll_to_block = None;
                return;
            }
            if let Some(args) = native.as_deref().filter(|_| {
                matches!(first_tok, "top" | "btop" | "htop" | "sysmon")
            }) {
                let mut sm = blaze_shell::sysmon_view::SysMonState::new();
                for arg in args {
                    match arg.as_str() {
                        "--gpu" | "-g" => sm.engine.set_sort(blaze_sysmon::SortColumn::Gpu),
                        "--mem" | "-m" => sm.engine.set_sort(blaze_sysmon::SortColumn::Mem),
                        "--pid" | "-p" => sm.engine.set_sort(blaze_sysmon::SortColumn::Pid),
                        "--name" | "-n" => sm.engine.set_sort(blaze_sysmon::SortColumn::Name),
                        "--list" | "--flat" | "-l" => {
                            if sm.engine.tree_mode() {
                                sm.engine.toggle_tree_mode();
                            }
                        }
                        _ => {}
                    }
                }
                let snap = blaze_shell::sysmon_driver::sample_snapshot(Alloc::global());
                sm.engine.ingest(snap);
                sm.refresh_selected_cmdline();
                // If an earlier sysmon block was still live in this pane, freeze it cleanly.
                if let Some(BlockBody::SysMon(prev_sm)) = self.active_sysmon.take()
                    .and_then(|id| self.store.block_mut(id)).map(|blk| &mut blk.body)
                {
                    prev_sm.running = false;
                }
                let prompt_snap = self.prompt.clone();
                let bid = record_native(
                    &mut self.store, trimmed, prompt_snap.clone(), now_ms(), 0, 0,
                    BlockBody::SysMon(Box::new(sm)),
                );
                self.refresh_prompt(0, 0);
                self.active_sysmon = Some(bid);
                self.sysmon_fullscreen = false;
                // Schedule first delta tick quickly (~220ms) so live CPU % & GPU % appear right away!
                self.last_sysmon_tick = Instant::now() - core::time::Duration::from_millis(680);
                self.editor.record_history_entry(HistoryEntry {
                    command: trimmed.to_owned(),
                    host: prompt_snap.host,
                    cwd: prompt_snap.cwd,
                    git_branch: prompt_snap.git_branch,
                    duration_ms: 0,
                    exit_code: 0,
                    timestamp_ns: now_ns(),
                    in_session: true,
                });
                self.auto_scroll_bottom = true;
                return;
            }

            // 3. Cross-host Zoxide CRDT `cd` / `z`: fuzzy directory jump + remote `host:path` SSH!
            let mut effective_cmd = trimmed.to_owned();
            if let Some([argument]) = native.as_deref().filter(|_| matches!(first_tok, "cd" | "z")) {
                let arg = argument.as_str();
                if !arg.is_empty() && arg != "-" && arg != "~" && !arg.starts_with("~/") {
                    // Explicit cross-host jump `host:/path` -> open interactive SSH right into that dir!
                    if let Some((host, rpath)) = arg.split_once(':').filter(|(host, path)| {
                        ssh_destination(host) && !path.is_empty()
                    })
                    {
                        let state_before = self.store.active_state().fork();
                        let prompt_snap = self.prompt.clone();
                        let remote_cmd = remote_cd(rpath);
                        let spawn = InteractiveSpawn {
                            program: "ssh".to_owned(),
                            args: vec!["-t".to_owned(), host.to_owned(), remote_cmd],
                            cwd: self.prompt.cwd.clone(),
                            env: session_env(&state_before),
                        };
                        self.spawn_pty_block(
                            None,
                            None,
                            trimmed.to_owned(),
                            prompt_snap,
                            state_before.fork(),
                            state_before,
                            now_ms(),
                            spawn,
                            term_cols,
                            term_rows,
                            cell_px,
                        );
                        return;
                    }
                    let local_candidate = if arg.starts_with('/') {
                        PathBuf::from(arg)
                    } else {
                        PathBuf::from(&self.prompt.cwd).join(arg)
                    };
                    if !local_candidate.is_dir() {
                        let local_host = self.editor.local_host.clone();
                        if let Some(best) = self
                            .editor
                            .zoxide
                            .query(arg, &local_host, now_ns(), 1)
                            .into_iter()
                            .next()
                        {
                            if best.is_local {
                                effective_cmd = format!("cd {}", local_path_literal(&best.path));
                            } else if ssh_destination(&best.host) {
                                let state_before = self.store.active_state().fork();
                                let prompt_snap = self.prompt.clone();
                                let remote_cmd = remote_cd(&best.path);
                                let spawn = InteractiveSpawn {
                                    program: "ssh".to_owned(),
                                    args: vec!["-t".to_owned(), best.host.clone(), remote_cmd],
                                    cwd: self.prompt.cwd.clone(),
                                    env: session_env(&state_before),
                                };
                                self.spawn_pty_block(
                                    None,
                                    None,
                                    format!("cd {}", shell_literal(&format!("{}:{}", best.host, best.path))),
                                    prompt_snap,
                                    state_before.fork(),
                                    state_before,
                                    now_ms(),
                                    spawn,
                                    term_cols,
                                    term_rows,
                                    cell_px,
                                );
                                return;
                            }
                        } else if let Some(found) = blaze_shell::zoxide::shallow_find_dir(
                            std::path::Path::new(&self.prompt.cwd),
                            arg,
                        ) {
                            if let Some(path) = found.to_str() {
                                effective_cmd = format!("cd {}", local_path_literal(path));
                            }
                        }
                    }
                }
            }
            let display_source = trimmed.to_owned();
            let trimmed = effective_cmd.as_str();
            let is_standalone_cd = (trimmed == "cd" || trimmed.starts_with("cd "))
                && !trimmed.contains('|')
                && !trimmed.contains(';')
                && !trimmed.contains("&&");

            let state_before = self.store.active_state().fork();
            let prompt_snap = self.prompt.clone();
            let started_ms = now_ms();
            // The bound of an external program nobody watches (a plain `Duration`: the config
            // handle is an `Rc` and stays on this thread).
            let capture_deadline = {
                let cfg = blaze_shell::config::load_cached(&self.home);
                if let Some(bad) = &cfg.external_capture_deadline_rejected {
                    eprintln!(
                        "blaze-shell: [external] capture_deadline_secs = {:?} in {} is not a whole number of seconds above 0; external programs nobody watches stop after the default {}s",
                        bad.as_str(),
                        blaze_shell::config::config_path(&self.home).display(),
                        cfg.external_capture_deadline_secs
                    );
                }
                core::time::Duration::from_secs(cfg.external_capture_deadline_secs)
            };

            // 4. Native `blaze-git` rich structured overrides (`git status`, `git branch`, `git stash list`)!
            let t_git = Instant::now();
            if let Some(git_val) = try_native_git_command(trimmed, &prompt_snap.cwd) {
                let elapsed = t_git.elapsed();
                let duration_ms = u64::try_from(elapsed.as_millis()).unwrap_or(u64::MAX);
                let duration_ns = u64::try_from(elapsed.as_nanos()).unwrap_or(u64::MAX);
                let mut state_after = state_before.fork();
                state_after.last_exit = 0;
                Self::bind_output_refs(&mut self.output_seq, &mut state_after, &git_val);
                let body = BlockBody::Value(git_val);
                let bid = self.store.record_block(
                    trimmed.to_owned(),
                    prompt_snap.clone(),
                    state_before,
                    state_after.fork(),
                    started_ms,
                    duration_ms,
                    0,
                    body,
                );
                if let Some(blk) = self.store.block_mut(bid) {
                    blk.duration_ns = duration_ns;
                }
                self.store.set_active_state(state_after);
                self.editor.record_history_entry(HistoryEntry {
                    command: trimmed.to_owned(),
                    host: prompt_snap.host,
                    cwd: prompt_snap.cwd,
                    git_branch: prompt_snap.git_branch,
                    duration_ms,
                    exit_code: 0,
                    timestamp_ns: now_ns(),
                    in_session: true,
                });
                self.refresh_prompt(0, duration_ms);
                self.auto_scroll_bottom = true;
                return;
            }

            // Non-blocking background execution for `rust { ... }` cells and external commands:
            // immediately record a live `Running` block and return control to the next prompt line!
            if let Some(bindings) = allow_async.then(|| async_bindings(trimmed, &state_before)).flatten() {
                let label = if trimmed.starts_with("rust") || trimmed.starts_with(":rs") {
                    "blaze run…".to_owned()
                } else {
                    "running…".to_owned()
                };
                let run = Arc::new(RunWatch::new(Instant::now()));
                let block_id = self.store.record_block(
                    trimmed.to_owned(),
                    prompt_snap.clone(),
                    state_before.fork(),
                    state_before.fork(),
                    started_ms,
                    0,
                    0,
                    BlockBody::Running { label, run: Arc::clone(&run) },
                );
                self.running_jobs = self.running_jobs.saturating_add(1);
                self.auto_scroll_bottom = true;

                let tx = self.job_tx.clone();
                let src_owned = trimmed.to_owned();
                let host = prompt_snap.host.clone();
                let cwd = state_before.cwd.as_ref().to_owned();
                let branch = prompt_snap.git_branch.clone();
                let env_owned = session_env(&state_before);
                let last_exit = state_before.last_exit;
                let prior_rust_cells: Vec<String> = state_before
                    .rust_cells
                    .iter()
                    .map(|c| c.code.as_ref().to_owned())
                    .collect();
                let worker = std::thread::Builder::new()
                    .name("blaze-shell-job".to_owned())
                    .spawn(move || {
                        let t0 = Instant::now();
                        let alloc = Alloc::global();
                        let env_refs: Vec<(&str, &str)> = env_owned
                            .iter()
                            .map(|(k, v)| (k.as_str(), v.as_str()))
                            .collect();
                        let mut st = EngineState::new(&cwd, &env_refs, alloc);
                        bindings.restore(&mut st);
                        st.last_exit = last_exit;
                        for cell_src in prior_rust_cells {
                            st.push_rust_cell(&cell_src);
                        }
                        let prior_count = st.rust_cells.len();
                        // The line's foreground program gets a terminal (`allow_interactive_pty`):
                        // the job hands it back and `poll_async_jobs` turns this block into a PTY
                        // block, so the program prints its own progress and runs until it ends or
                        // is cancelled. Captured stages stream into `run` (pid, last line, cancel).
                        let res = run_command_line(
                            &src_owned,
                            st,
                            RunOpts {
                                allow_interactive_pty: true,
                                watch: Some(&*run),
                                capture_deadline,
                            },
                        );
                        let elapsed = t0.elapsed();
                        let duration_ms = u64::try_from(elapsed.as_millis()).unwrap_or(u64::MAX);
                        let duration_ns = u64::try_from(elapsed.as_nanos()).unwrap_or(u64::MAX);
                        let new_rust_cells = res.outcome.state.rust_cells.iter()
                            .skip(prior_count)
                            .map(|cell| cell.code.as_ref().to_owned())
                            .collect();
                        let mut left = JOB_BYTES;
                        let (value, exit_code) = match SendValue::from_value(
                            &res.outcome.value, JOB_DEPTH, &mut left, false,
                        ) {
                            Some(value) => (value, res.outcome.exit_code),
                            None => (SendValue::Error {
                                kind: ErrorKind::Budget,
                                span: Span::ZERO,
                                message: "shell worker result exceeds transfer limits".to_owned(),
                                help: None,
                            }, 1),
                        };
                        // Closing the pane drops the receiver while this worker can still finish.
                        let _ = tx.send(AsyncJobDone {
                            block_id,
                            source: src_owned,
                            host,
                            cwd,
                            branch,
                            duration_ms,
                            duration_ns,
                            exit_code,
                            streamed_lines: res.streamed_lines,
                            rust_meta: res.rust_meta,
                            interactive_spawn: res.interactive_spawn,
                            external_ends: res.external_ends,
                            value,
                            new_rust_cells,
                        });
                    });
                if let Err(error) = worker {
                    self.running_jobs = self.running_jobs.saturating_sub(1);
                    self.fail_job(block_id, 1, &format!("failed to start shell worker: {error}"));
                }
                return;
            }

            let t0 = Instant::now();
            let res = run_command_line(
                trimmed,
                state_before.fork(),
                RunOpts {
                    allow_interactive_pty: is_interactive_tty_cmd(trimmed),
                    watch: None,
                    capture_deadline,
                },
            );
            let elapsed = t0.elapsed();
            let duration_ms = u64::try_from(elapsed.as_millis()).unwrap_or(u64::MAX);
            let duration_ns = u64::try_from(elapsed.as_nanos()).unwrap_or(u64::MAX);

            if let Some(spawn) = res.interactive_spawn {
                self.spawn_pty_block(
                    None,
                    None,
                    trimmed.to_owned(),
                    prompt_snap,
                    state_before,
                    res.outcome.state,
                    started_ms,
                    spawn,
                    term_cols,
                    term_rows,
                    cell_px,
                );
                return;
            }

            let exit_code = res.outcome.exit_code;
            let mut state_after = res.outcome.state;
            let new_cwd = state_after.cwd.as_ref().to_owned();
            // Automatically list the destination directory after a standalone `cd` succeeds
            // (so changing directories immediately shows the sleek compact `ls` grid!).
            let final_val = if is_standalone_cd
                && exit_code == 0
                && matches!(res.outcome.value, Value::Nothing)
            {
                let ls_res = run_command_line(
                    "ls",
                    state_after.fork(),
                    RunOpts { allow_interactive_pty: false, watch: None, capture_deadline },
                );
                if ls_res.outcome.exit_code == 0 {
                    ls_res.outcome.value
                } else {
                    res.outcome.value
                }
            } else {
                res.outcome.value
            };
            Self::bind_output_refs(&mut self.output_seq, &mut state_after, &final_val);
            let body = body_from_result(res.rust_meta, res.streamed_lines, final_val);

            let block_id = self.store.record_block(
                display_source.clone(),
                prompt_snap.clone(),
                state_before,
                state_after.fork(),
                started_ms,
                duration_ms,
                exit_code,
                body,
            );
            if let Some(blk) = self.store.block_mut(block_id) {
                blk.duration_ns = duration_ns;
                blk.external_end =
                    res.external_ends.into_iter().rev().find(ExternalEnd::needs_statement);
            }
            self.store.set_active_state(state_after);
            if new_cwd != prompt_snap.cwd {
                let lh = self.editor.local_host.clone();
                self.editor.zoxide.record_visit(&lh, &new_cwd, now_ns());
            }
            self.editor.record_history_entry(HistoryEntry {
                command: display_source,
                host: prompt_snap.host,
                cwd: prompt_snap.cwd,
                git_branch: prompt_snap.git_branch,
                duration_ms,
                exit_code,
                timestamp_ns: now_ns(),
                in_session: true,
            });

            if let Some(label) = res.forked_label {
                if self.store.fork_from_block(block_id, Some(&label)).is_none() {
                    eprintln!("blaze-shell: cannot fork from missing block {}", block_id.0);
                }
            }
            self.refresh_prompt(exit_code, duration_ms);
            if trimmed.starts_with("open ") && !trimmed.contains('|') && exit_code == 0 {
                self.scroll_to_block = Some(block_id);
                self.auto_scroll_bottom = false;
            } else {
                self.scroll_to_block = None;
                self.auto_scroll_bottom = true;
            }
        }

        /// Ctrl-C at an empty prompt: when this pane's newest block is a command still running,
        /// cancel its run (SIGINT, then SIGTERM, then SIGKILL to the running program's group;
        /// the output is kept). True when a cancel was sent.
        fn cancel_newest_running(&self) -> bool {
            let blocks = self.store.active_blocks();
            let Some(BlockBody::Running { run, .. }) = blocks.last().map(|b| &b.body) else {
                return false;
            };
            run.cancel();
            true
        }

        fn fail_job(&mut self, id: BlockId, code: i32, message: &str) {
            let Some(block) = self.store.block_mut(id) else {
                eprintln!("blaze-shell: missing failed job {}: {message}", id.0);
                return;
            };
            let err = blaze_sh::ShellError::new(ErrorKind::External, Span::ZERO, message, Alloc::global());
            block.body = BlockBody::Error { err };
            if self.store.finish_run(id, code, 0, |_| {}) {
                self.refresh_prompt(code, 0);
            }
        }

        fn poll_async_jobs(&mut self, cols: u16, rows: u16, cell_px: (u32, u32)) -> bool {
            let mut updated = false;
            while let Ok(done) = self.job_rx.try_recv() {
                self.running_jobs = self.running_jobs.saturating_sub(1);
                updated = true;

                let Some(block) = self.store.block(done.block_id) else {
                    eprintln!("blaze-shell: missing completed job {}", done.block_id.0);
                    continue;
                };
                let new_rust_cells = done.new_rust_cells;
                let append_cells = |state: &mut EngineState<'static>| {
                    for cell_code in &new_rust_cells {
                        state.push_rust_cell(cell_code);
                    }
                };
                if let Some(spawn) = done.interactive_spawn {
                    // Upgrade the existing `Running` block in-place to a live PTY (never duplicate!).
                    if matches!(&block.body, BlockBody::Running { run, .. } if run.view(Instant::now()).cancelling) {
                        self.fail_job(done.block_id, 130, "cancelled before terminal launch");
                        continue;
                    }
                    let state_before = block.state_before.fork();
                    let prompt_snap = block.prompt_snapshot.clone();
                    self.spawn_pty_block(
                        None,
                        Some(done.block_id),
                        done.source,
                        prompt_snap,
                        state_before.fork(),
                        state_before,
                        now_ms(),
                        spawn,
                        cols,
                        rows,
                        cell_px,
                    );
                    // Commit preceding cells to both snapshots only after a successful handoff.
                    if !new_rust_cells.is_empty()
                        && self.active_pty.as_ref().is_some_and(|pty| pty.block_id == done.block_id)
                    {
                        self.store.finish_run(done.block_id, done.exit_code, done.duration_ns, append_cells);
                    }
                    continue;
                }

                let alloc = Alloc::global();
                let exit_code = done.exit_code;
                let val = done.value.into_value(alloc);
                let val_for_ref = val.clone();
                let body = body_from_result(done.rust_meta, done.streamed_lines, val);
                // Allocate the same numbered reference in both snapshots.
                let seq = self.output_seq;
                let visible = self.store.finish_run(done.block_id, exit_code, done.duration_ns, |state| {
                    let mut next = seq;
                    Self::bind_output_refs(&mut next, state, &val_for_ref);
                    append_cells(state);
                });
                if !matches!(val_for_ref, Value::Nothing | Value::Error(_)) {
                    self.output_seq = self.output_seq.saturating_add(1);
                }
                if let Some(blk) = self.store.block_mut(done.block_id) {
                    blk.body = body;
                    blk.external_end =
                        done.external_ends.into_iter().rev().find(ExternalEnd::needs_statement);
                }
                self.editor.record_history_entry(HistoryEntry {
                    command: done.source,
                    host: done.host,
                    cwd: done.cwd,
                    git_branch: done.branch,
                    duration_ms: done.duration_ms,
                    exit_code,
                    timestamp_ns: now_ns(),
                    in_session: true,
                });
                if visible {
                    self.refresh_prompt(exit_code, done.duration_ms);
                }
            }
            updated
        }

        fn spawn_pty_block(
            &mut self,
            mut agent: Option<AgentRecord>,
            existing_block: Option<BlockId>,
            source: String,
            prompt_snap: PromptInfo,
            state_before: EngineState<'static>,
            state_after: EngineState<'static>,
            started_ms: u64,
            spawn: InteractiveSpawn,
            cols: u16,
            rows: u16,
            cell_px: (u32, u32),
        ) {
            let (cols, rows) = if self.pty_fullscreen {
                (cols, rows)
            } else {
                let max_inline = rows.saturating_sub(3).max(12);
                (
                    cols.saturating_sub(4).max(20),
                    (rows.saturating_mul(65) / 100).max(12).min(max_inline),
                )
            };
            let px = (
                cols.saturating_mul(u16::try_from(cell_px.0).unwrap_or(u16::MAX)),
                rows.saturating_mul(u16::try_from(cell_px.1).unwrap_or(u16::MAX)),
            );

            let alloc = Alloc::global();
            let prepared = ActivePty::require_vacant(&self.active_pty).and_then(|()| {
                if spawn.args.len() >= 65_536 {
                    return Err("PTY argument count exceeds 65,536".to_owned());
                }
                let argv_refs: Vec<&str> = core::iter::once(spawn.program.as_str())
                    .chain(spawn.args.iter().map(String::as_str))
                    .collect();
                let mut opts = VtOpts::new(cols, rows, 4 << 20);
                opts.xtversion = b"blaze-shell";
                opts.device.secondary = blaze_vt::reply::Da2::APP;
                opts.cell_px = Some(blaze_vt::input::mouse::Pixels {
                    width: cell_px.0,
                    height: cell_px.1,
                });
                let term = Terminal::new_in(opts, alloc)
                    .map_err(|e| format!("terminal allocation failed: {e}"))?;
                let pty = Pty::spawn_with_env(&argv_refs, &spawn.cwd, &spawn.env, cols, rows, px)
                    .map_err(|error| error.to_string())?;
                Ok((pty, term))
            });
            match prepared {
                Ok((pty, mut term)) => {
                    let child_pid = Some(pty.pid());
                    if let Some(record) = &mut agent {
                        record.pid = child_pid;
                    }
                    theme::apply_terminal_colors(term.colors_mut());
                    // The program inherits the cursor shape the line editor left the
                    // terminal in, as under Ghostty, where the shell's DECSCUSR (nushell's
                    // `cursor_shape.vi_insert: line`) persists into `claude`, which never
                    // sends one. Steady: the owner's Ghostty has `cursor-style-blink = false`.
                    term.feed(match self.editor.vim_cursor_shape() {
                        blaze_vim::CursorShape::Block => b"\x1b[2 q",
                        blaze_vim::CursorShape::Underline => b"\x1b[4 q",
                        blaze_vim::CursorShape::Beam => b"\x1b[6 q",
                    });
                    term.set_focused(true);
                    let body = BlockBody::Terminal {
                        term,
                        pid: child_pid,
                        running: true,
                        exit_code: None,
                    };
                    let existing = existing_block.and_then(|id| self.store.block_mut(id));
                    let block_id = if let Some(blk) = existing {
                        blk.body = body;
                        blk.state_after = state_after.fork();
                        blk.id
                    } else {
                        self.store.record_block(
                            source,
                            prompt_snap,
                            state_before,
                            state_after.fork(),
                            started_ms,
                            0,
                            0,
                            body,
                        )
                    };
                    if existing_block.is_none() {
                        self.store.set_active_state(state_after);
                    }
                    self.active_pty = Some(ActivePty {
                        block_id,
                        pty,
                        started: Instant::now(),
                        agent,
                    });
                    self.pty_focused = true;
                    self.pty_inline_rows_override = None;
                    self.auto_scroll_bottom = true;
                }
                Err(msg) => {
                    let code = blaze_sh::ExternalOutcome::SpawnFailed { errno: 0 }.exit_code();
                    let err = blaze_sh::ShellError::new(
                        blaze_sh::ErrorKind::External,
                        blaze_sh::Span::ZERO,
                        &format!("failed to spawn `{}` on PTY: {msg}", spawn.program),
                        alloc,
                    );
                    let id = if let Some(id) = existing_block {
                        let Some(block) = self.store.block_mut(id) else {
                            eprintln!("blaze-shell: missing PTY job {}: {msg}", id.0);
                            return;
                        };
                        block.body = BlockBody::Error { err };
                        id
                    } else {
                        self.store.record_block(
                            source,
                            prompt_snap,
                            state_before,
                            state_after,
                            started_ms,
                            0,
                            code,
                            BlockBody::Error { err },
                        )
                    };
                    if self.store.finish_run(id, code, 0, |_| {}) {
                        self.refresh_prompt(code, 0);
                    }
                    self.auto_scroll_bottom = true;
                }
            }
        }

        fn populate_demo(
            &mut self,
            cols: u16,
            rows: u16,
            cell_px: (u32, u32),
            scroll_bottom: bool,
            show_popup: bool,
            show_history: bool,
        ) {
            // Compute real live `blaze-git` Starship status synchronously before demo commands.
            self.prompt.refresh_git_sync();

            self.submit_command("pwd", cols, rows, cell_px, false);
            self.submit_command("ls", cols, rows, cell_px, false);
            self.submit_command("$_ | sort-by size -r | take 4", cols, rows, cell_px, false);
            self.submit_command("sys", cols, rows, cell_px, false);

            // Demonstrate O(1) CoW session fork in the top branch bar.
            self.store.fork_active_branch(Some("experiment"));
            if rust_cell::find_blaze_binary(None).is_some() {
                self.submit_command("rust { (1..=10).sum::<i64>() }", cols, rows, cell_px, false);
            }
            self.submit_command("ls | get nonexistent_col", cols, rows, cell_px, false);
            self.prompt.refresh_git_sync();

            if show_history {
                let cwd = self.prompt.cwd.clone();
                self.editor.start_reverse_search_in(&cwd);
                for ch in "ls".chars() {
                    self.editor.reverse_search_push(ch);
                }
            } else if show_popup {
                self.editor.set_text_initial("open Ca".to_owned());
                self.refresh_editor_assist(true);
            } else {
                self.editor.set_text_initial("$_ | where size".to_owned());
                self.refresh_editor_assist(false);
            }
            self.auto_scroll_bottom = scroll_bottom;
            self.scroll_y = 0.0;
        }

        fn launch_agent_session(
            &mut self,
            host: &str,
            is_remote: bool,
            cwd: &str,
            prompt_text: Option<String>,
            cols: u16,
            rows: u16,
            cell_px: (u32, u32),
        ) {
            let state_before = self.store.active_state().fork();
            let prompt_snap = self.prompt.clone();
            let (program, args, display_cmd) = if is_remote {
                if !ssh_destination(host) {
                    eprintln!("blaze-shell: invalid SSH destination");
                    return;
                }
                let remote_cmd = match &prompt_text {
                    Some(p) => {
                        let esc = p.replace('\'', "'\\''");
                        format!("claude -- '{esc}' || exec \"${{SHELL:-/bin/sh}}\" -l")
                    }
                    None => "claude || exec \"${SHELL:-/bin/sh}\" -l".to_owned(),
                };
                (
                    "ssh".to_owned(),
                    vec!["-t".to_owned(), host.to_owned(), remote_cmd],
                    match &prompt_text {
                        Some(p) => format!("agent --host {host} {}", shell_literal(p)),
                        None => format!("agent --host {host}"),
                    },
                )
            } else {
                let mut a = Vec::new();
                if let Some(p) = &prompt_text {
                    a.push("--".to_owned());
                    a.push(p.clone());
                }
                (
                    "claude".to_owned(),
                    a,
                    match &prompt_text {
                        Some(p) => format!("agent {}", shell_literal(p)),
                        None => "agent".to_owned(),
                    },
                )
            };
            self.agent_seq = self.agent_seq.saturating_add(1);
            let id_num = self.agent_seq;
            let short_cwd = blaze_shell::prompt::abbreviate_home(cwd, &self.home);
            let agent = AgentRecord {
                id: format!("agent-{id_num}"),
                host: host.to_owned(),
                is_remote,
                name: format!("agent #{id_num} ({host})"),
                kind_label: if is_remote {
                    "server".to_owned()
                } else {
                    "claude".to_owned()
                },
                prompt_summary: prompt_text
                    .clone()
                    .unwrap_or_else(|| format!("{short_cwd} · interactive")),
                metric_badge: "live".to_owned(),
                cwd: cwd.to_owned(),
                pid: None,
                status: AgentStatus::Running,
                pty_session_idx: Some(id_num - 1),
                preview_lines: vec![
                    format!("host:   {host}"),
                    format!("cwd:    {short_cwd}"),
                    format!("cmd:    {display_cmd}"),
                ],
                cmdline: display_cmd.clone(),
                ..AgentRecord::default()
            };
            let spawn_cwd = if !is_remote && std::path::Path::new(cwd).is_dir() {
                cwd.to_owned()
            } else {
                self.prompt.cwd.clone()
            };
            let spawn = InteractiveSpawn {
                program,
                args,
                cwd: spawn_cwd,
                env: session_env(&state_before),
            };
            self.spawn_pty_block(
                Some(agent),
                None,
                display_cmd,
                prompt_snap,
                state_before.fork(),
                state_before,
                now_ms(),
                spawn,
                cols,
                rows,
                cell_px,
            );
        }
    }

    fn body_from_result(
        rust_meta: Option<RustCellMeta>,
        streamed_lines: Vec<String>,
        value: Value<'static>,
    ) -> BlockBody {
        if let Some(meta) = rust_meta {
            if let Value::Error(e) = &value {
                BlockBody::Error { err: (**e).clone() }
            } else {
                BlockBody::RustCell {
                    code: meta.code,
                    compile_ms: meta.compile_ms,
                    run_ms: meta.run_ms,
                    stdout: meta.stdout,
                    value,
                }
            }
        } else if let Value::Error(e) = &value {
            BlockBody::Error { err: (**e).clone() }
        } else if !streamed_lines.is_empty() {
            BlockBody::StreamAndValue { lines: streamed_lines, value }
        } else {
            BlockBody::Value(value)
        }
    }

    fn now_ms() -> u64 {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| u64::try_from(d.as_millis()).unwrap_or(u64::MAX))
            .unwrap_or(0)
    }

    fn now_ns() -> i64 {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| i64::try_from(d.as_nanos()).unwrap_or(i64::MAX))
            .unwrap_or(0)
    }

    fn ui_units(value: f64) -> u32 {
        // At 2^52 the spacing between f64 values is exactly one. Adding the
        // truncated, bounded count therefore advances the bits by that count.
        const BASE: f64 = 4_503_599_627_370_496.0;
        let count = value.max(0.0).min(f64::from(u32::MAX)).trunc();
        u32::try_from((BASE + count).to_bits().saturating_sub(BASE.to_bits())).unwrap_or(u32::MAX)
    }

    fn ui_index(value: f32) -> usize {
        usize::try_from(ui_units(f64::from(value))).unwrap_or(usize::MAX)
    }

    fn wheel_steps(value: f64) -> i32 {
        let steps = i32::try_from(ui_units(value.abs()).min(65_536)).unwrap_or(65_536);
        if value.is_sign_negative() { -steps } else { steps }
    }

    // Bound both the initial terminal and subsequent resizes to at most 2 Mi cells.
    fn bounded_grid(w: f64, h: f64) -> (u16, u16) {
        (
            u16::try_from(ui_units(w)).unwrap_or(u16::MAX).min(2048),
            u16::try_from(ui_units(h)).unwrap_or(u16::MAX).min(1024),
        )
    }

    fn grid_for(size: NSSize, m: Metrics, scale: f64) -> (u16, u16) {
        // Account for horizontal padding + unified `TOP_BAR_H` so full-screen TUIs (`claude`, `vim`)
        // never clip below the bottom edge or collide with session tabs!
        let (cell_w, cell_h) = cell_px_of(m);
        let w = ((size.width - 28.0) * scale / f64::from(cell_w))
            .floor()
            .max(20.0);
        let h = ((size.height - f64::from(TOP_BAR_H) - 20.0) * scale / f64::from(cell_h))
            .floor()
            .max(8.0);
        bounded_grid(w, h)
    }

    /// Device pixels of one text cell, as a PTY's window size reports them.
    fn cell_px_of(m: Metrics) -> (u32, u32) {
        (
            u32::try_from(m.cell_w).unwrap_or(u32::MAX),
            u32::try_from(m.cell_h).unwrap_or(u32::MAX),
        )
    }

    fn zoom_pct_of(font_points: f64) -> u16 {
        u16::try_from(ui_units(((font_points / FONT_POINTS) * 100.0).round())).unwrap_or(u16::MAX)
    }

    /// A pane's text size after one zoom step: `1` larger, `-1` smaller, anything else the default.
    fn zoomed_font_points(font_points: f64, dir: i8) -> f64 {
        match dir {
            1 => (font_points + ZOOM_STEP_POINTS).min(MAX_FONT_POINTS),
            -1 => (font_points - ZOOM_STEP_POINTS).max(MIN_FONT_POINTS),
            _ => FONT_POINTS,
        }
    }

    /// The focused pane's text size: what key and pointer handling measure its text with.
    fn focused_font_points(
        wm: &TileManager<'static>,
        panes: &std::collections::BTreeMap<PaneId, ShellApp>,
    ) -> f64 {
        panes
            .get(&wm.focused_pane())
            .map_or(FONT_POINTS, |pane| pane.font_points)
    }

    /// The icon atlas resolution that keeps the most zoomed pane's icons sharp.
    fn icon_atlas_scale(panes: &std::collections::BTreeMap<PaneId, ShellApp>, scale: f64) -> f64 {
        let largest = panes.values().map(|p| p.font_points).fold(FONT_POINTS, f64::max);
        scale * (largest / FONT_POINTS)
    }

    fn grid_for_rect(rect: HitRect, m: Metrics, scale: f64) -> (u16, u16) {
        let rw = f64::from((rect.x1 - rect.x0).max(100.0));
        let rh = f64::from((rect.y1 - rect.y0).max(80.0));
        let (cell_w, cell_h) = cell_px_of(m);
        let w = ((rw - 24.0) * scale / f64::from(cell_w)).floor().max(20.0);
        let h = ((rh - 16.0) * scale / f64::from(cell_h)).floor().max(6.0);
        bounded_grid(w, h)
    }

    fn sync_pty_sizes(
        panes: &mut std::collections::BTreeMap<PaneId, ShellApp>,
        tile_layout: &TileLayout<'_>,
        fonts: &mut FontBook,
        scale: f64,
    ) {
        for pl in &tile_layout.panes {
            let content_rect: HitRect = pl.rect.into();
            if let Some(pane) = panes.get_mut(&pl.pane) {
                let Some(ap) = &pane.active_pty else { continue };
                let m = fonts.metrics(pane.font_points);
                let (raw_cols, raw_rows) = grid_for_rect(content_rect, m, scale);
                let (cols, rows) = if pane.pty_fullscreen {
                    (raw_cols, raw_rows)
                } else {
                    let max_inline = raw_rows.saturating_sub(3).max(12);
                    let default_rows = (raw_rows.saturating_mul(65) / 100).max(12).min(max_inline);
                    let target_rows = pane
                        .pty_inline_rows_override
                        .map_or(default_rows, |r| r.clamp(8, max_inline));
                    (raw_cols.saturating_sub(4).max(20), target_rows)
                };
                let px = (
                    cols.saturating_mul(u16::try_from(m.cell_w).unwrap_or(u16::MAX)),
                    rows.saturating_mul(u16::try_from(m.cell_h).unwrap_or(u16::MAX)),
                );
                ap.pty.resize(cols, rows, px);
                if let Some(BlockBody::Terminal { term, .. }) =
                    pane.store.block_mut(ap.block_id).map(|blk| &mut blk.body)
                {
                    term.resize(cols, rows);
                }
            }
        }
    }

    /// Draw the find bar and its match highlights over the focused pane, measured and set in that
    /// pane's text size (`font_points`) so highlights sit on the text they match.
    fn apply_find_overlay_at(
        scene: &mut Scene,
        fb: &mut blaze_shell::find::FindBar,
        size: NSSize,
        fonts: &mut FontBook,
        font_points: f64,
        cursor_vis: bool,
        mouse_pt: Option<[f32; 2]>,
    ) -> Option<blaze_shell::find::FindMatch> {
        let font_set = fonts.set_id(font_points);
        let first_new_run = scene.overlay_text.len();
        let active_hit = blaze_shell::layout::apply_find_overlay(
            scene,
            fb,
            ui_coord(size.width),
            TOP_BAR_H,
            ui_coord(size.height),
            fonts.cell_metrics(font_points),
            cursor_vis,
            mouse_pt,
        );
        for run in scene.overlay_text.iter_mut().skip(first_new_run) {
            run.font = font_set;
        }
        active_hit
    }

    fn offset_selection(selection: TextSelection, dx: f32, dy: f32) -> TextSelection {
        let [ax, ay] = selection.anchor;
        let [hx, hy] = selection.head;
        TextSelection { anchor: [ax + dx, ay + dy], head: [hx + dx, hy + dy] }
    }

    fn build_window_scene(
        wm: &TileManager<'static>,
        panes: &mut std::collections::BTreeMap<PaneId, ShellApp>,
        vw: f32,
        vh: f32,
        fonts: &mut FontBook,
        cursor_vis: bool,
        frame_now: i64,
        active_drag: Option<&ActiveDrag>,
        active_trail: Option<CursorTrail>,
        output_selection: Option<TextSelection>,
        active_popover: Option<&ActivePopover>,
        mouse_pos: Option<[f32; 2]>,
        output_nav: Option<OutputNav>,
        dragging_split: Option<SplitHandle>,
        command_palette: Option<&CommandPalette>,
        chrome: Chrome,
    ) -> (Scene, TileLayout<'static>) {
        let work_area = chrome.content(vw, vh);
        let visible = chrome.content_visible(vw, vh);
        let card_radius = chrome.card_radius();
        let tile_layout = wm.layout(work_area.into(), TILE_GAP);
        let mut master = Scene::new();

        // The opaque content card; around it (and through the sidebar) the window's blurred
        // backdrop shows.
        let card_clip = master.push_clip(visible.x0, visible.y0, visible.x1, visible.y1, 0.0);
        master.round_rect(
            work_area.x0,
            work_area.y0,
            work_area.x1,
            work_area.y1,
            card_radius,
            theme::BG_CANVAS,
            0.0,
            [0.0; 4],
            card_clip,
        );

        // 1. Lay out and composite every visible pane in the active workspace tab!
        for pl in &tile_layout.panes {
            let Some(pane) = panes.get_mut(&pl.pane) else {
                continue;
            };
            let content_rect: HitRect = pl.rect.into();
            let pw = (content_rect.x1 - content_rect.x0).max(120.0);
            let ph = (content_rect.y1 - content_rect.y0).max(80.0);
            let sub_vh = ph + TOP_BAR_H;
            let pane_cursor_vis = cursor_vis && pl.focused;
            // Each pane is laid out and drawn at its own text size.
            let font_set = fonts.set_id(pane.font_points);
            let metrics = fonts.cell_metrics(pane.font_points);
            let zoom_pct = zoom_pct_of(pane.font_points);

            // Translate active window-space popover & mouse pos into pane-local space for the focused pane.
            let local_dx = content_rect.x0;
            let local_dy = content_rect.y0 - TOP_BAR_H;
            let local_popover = if pl.focused {
                active_popover.map(|p| ActivePopover {
                    anchor: HitRect::new(
                        p.anchor.x0 - local_dx,
                        p.anchor.y0 - local_dy,
                        p.anchor.x1 - local_dx,
                        p.anchor.y1 - local_dy,
                    ),
                    kind: p.kind.clone(),
                    pinned: p.pinned,
                })
            } else {
                None
            };
            let local_mouse = mouse_pos.map(|[mx, my]| [mx - local_dx, my - local_dy]);
            let local_drag = if pl.focused {
                active_drag.map(|d| ActiveDrag {
                    x: d.x - local_dx,
                    y: d.y - local_dy,
                    over_composer: d.over_composer,
                    payload: d.payload.clone(),
                })
            } else {
                None
            };
            let local_trail = if pl.focused {
                active_trail.map(|t| {
                    let [x0, y0, x1, y1] = t.prev_rect;
                    CursorTrail {
                        prev_rect: [x0 - local_dx, y0 - local_dy, x1 - local_dx, y1 - local_dy],
                        progress: t.progress,
                    }
                })
            } else {
                None
            };

            let sub = if let Some(yazi) = &mut pane.yazi {
                layout_yazi_pane(yazi, &pane.store, &pane.prompt, pw, sub_vh, metrics, zoom_pct)
            } else if let Some(hub) = &mut pane.agent_hub {
                layout_agent_hub_pane(hub, &pane.store, &pane.prompt, pw, sub_vh, metrics, zoom_pct)
            } else if let Some((sid, BlockBody::SysMon(state))) = pane.active_sysmon
                .filter(|_| pane.sysmon_fullscreen)
                .and_then(|sid| pane.store.block(sid).map(|blk| (sid, &blk.body)))
            {
                let mut sc = Scene::new();
                let avail_h = (sub_vh - TOP_BAR_H - 12.0).max(200.0);
                blaze_shell::sysmon_view::layout_sysmon_block(
                    &mut sc,
                    sid,
                    state,
                    8.0,
                    TOP_BAR_H + 6.0,
                    (pw - 8.0).max(260.0),
                    Some(avail_h),
                    metrics,
                    0,
                    true,
                );
                sc
            } else if let Some(BlockBody::Terminal { term, .. }) =
                (pane.pty_fullscreen && pane.store.is_alternate_screen())
                    .then(|| pane.store.active_running_terminal())
                    .flatten()
                    .and_then(|tid| pane.store.block(tid))
                    .map(|blk| &blk.body)
            {
                layout_fullscreen_terminal_pane(
                    term,
                    &pane.store,
                    &pane.prompt,
                    pw,
                    sub_vh,
                    metrics,
                    pane_cursor_vis,
                    zoom_pct,
                )
            } else {
                let screen_sel = |sy: f32| {
                    if !pl.focused {
                        return None;
                    }
                    output_selection.map(|s| offset_selection(s, -local_dx, -sy - local_dy))
                };
                let first = build_pane_scene(&LayoutInput {
                    store: &pane.store,
                    editor: &pane.editor,
                    prompt: &pane.prompt,
                    viewport_w: pw,
                    viewport_h: sub_vh,
                    metrics,
                    scroll_y: pane.scroll_y,
                    cursor_visible: pane_cursor_vis,
                    pty_focused: pane_cursor_vis && pane.pty_accepts_input(),
                    now_ns: frame_now,
                    zoom_pct,
                    inline_titlebar: false,
                    drag: local_drag.as_ref(),
                    cursor_trail: local_trail,
                    text_selection: screen_sel(pane.scroll_y),
                    active_popover: local_popover.as_ref(),
                    mouse_pos: local_mouse,
                    output_nav: if pl.focused { output_nav } else { None },
                });
                let max_s = (first.total_content_height - first.scroll_viewport_height).max(0.0);
                let target_scroll = if let Some(bid) = pane.scroll_to_block.take() {
                    if let Some(&(_, by)) = first.block_tops.iter().find(|(id, _)| *id == bid) {
                        (by - 8.0).clamp(0.0, max_s)
                    } else {
                        max_s
                    }
                } else if pane.auto_scroll_bottom {
                    pane.auto_scroll_bottom = false;
                    max_s
                } else {
                    pane.scroll_y.clamp(0.0, max_s)
                };
                if (target_scroll - pane.scroll_y).abs() > 0.5 {
                    pane.scroll_y = target_scroll;
                    build_pane_scene(&LayoutInput {
                        store: &pane.store,
                        editor: &pane.editor,
                        prompt: &pane.prompt,
                        viewport_w: pw,
                        viewport_h: sub_vh,
                        metrics,
                        scroll_y: pane.scroll_y,
                        cursor_visible: pane_cursor_vis,
                        pty_focused: pane_cursor_vis && pane.pty_accepts_input(),
                        now_ns: frame_now,
                        zoom_pct,
                        inline_titlebar: false,
                        drag: local_drag.as_ref(),
                        cursor_trail: local_trail,
                        text_selection: screen_sel(pane.scroll_y),
                        active_popover: local_popover.as_ref(),
                        mouse_pos: local_mouse,
                        output_nav: if pl.focused { output_nav } else { None },
                    })
                } else {
                    first
                }
            };

            // Remember each pane's own content height / viewport height for hover-scrolling!
            pane.last_scene.total_content_height = sub.total_content_height;
            pane.last_scene.scroll_viewport_height = sub.scroll_viewport_height;

            master.composite_pane(sub, font_set, content_rect, TOP_BAR_H, pl.focused, vw, vh, visible, card_radius);
        }

        // 2. Crisp hairline split dividers between tiled panes.
        if !tile_layout.handles.is_empty() {
            draw_split_dividers(&mut master, &tile_layout.handles, dragging_split.map(|h| h.split), card_clip);
        }

        // 3. Unified window-level titlebar with workspace tabs (`Cmd+1..9`), `+` (`Cmd+T`),
        //    zoomed badge, split buttons (`Cmd+D` / `Cmd+Shift+D`), and new window (`Cmd+N`).
        let focused_id = wm.focused_pane();
        // Window chrome keeps the default size; the zoom pill reports the focused pane's.
        let metrics = fonts.cell_metrics(FONT_POINTS);
        let zoom_pct = panes.get(&focused_id).map_or(100, |p| zoom_pct_of(p.font_points));
        let tab_items: Vec<TabBarItem<'_>> = wm
            .tabs()
            .iter()
            .enumerate()
            .map(|(i, tab)| {
                let p = panes.get(&tab.focused);
                let title = p.map_or("shell", |s| {
                    s.prompt
                        .project_label_override
                        .as_deref()
                        .unwrap_or(s.prompt.dir_short.as_str())
                });
                let symbol = p.and_then(|s| s.prompt.project_symbol.as_deref());
                let process_tag = p.and_then(|s| s.process_tag());
                let branches = p.map_or_else(Vec::new, |s| collect_branch_tree(&s.store));
                TabBarItem {
                    id: tab.id,
                    slot: i + 1,
                    symbol,
                    title,
                    active: i == wm.active_tab_index(),
                    pane_count: tab.root.leaf_count(),
                    zoomed: tab.zoomed,
                    process_tag,
                    branches,
                }
            })
            .collect();
        // The workspace sidebar is the window's only chrome (no toolbar).
        layout_workspace_sidebar(
            &mut master,
            &tab_items,
            &chrome,
            SidebarStatus {
                focused_pane: focused_id,
                is_zoomed: tile_layout.is_zoomed,
                pane_count_in_tab: tile_layout.pane_count_in_tab,
                zoom_pct,
            },
            vh,
            metrics,
            mouse_pos,
        );

        // 4. Optional `Cmd+Shift+P` Command Palette rendered above everything.
        if let Some(pal) = command_palette {
            layout_command_palette(&mut master, pal, vw, vh, metrics);
        }

        // 5. Safari/Chrome-style subtle bottom-left URL preview pill when hovering a clickable link.
        if let Some(HitAction::OpenLink { href, .. }) = mouse_pos
            .filter(|_| command_palette.is_none())
            .and_then(|[mx, my]| master.hit_test(mx, my))
        {
            let max_chars = ui_index((vw * 0.55) / metrics.measure("n", TextFace::UiSmall).max(5.0))
                .clamp(24, 96);
            let shown = blaze_shell::view::truncate_chars(&href, max_chars);
            let tw = metrics.measure(&shown, TextFace::UiSmall);
            let pw = (tw + 18.0).min(vw - 24.0);
            let ph = metrics.line_h(TextFace::UiSmall) + 8.0;
            let px0 = visible.x0 + 10.0;
            let py0 = (visible.y1 - ph - 8.0).max(visible.y0 + 8.0);
            master.overlay_round_rect(
                px0,
                py0,
                px0 + pw,
                py0 + ph,
                5.0,
                theme::with_alpha(theme::BG_POPUP, 0.94),
                1.0,
                theme::LINE,
                0,
            );
            master.overlay_text.push(blaze_shell::view::TextRun {
                font: blaze_shell::view::FontSetId::WINDOW,
                x: px0 + 9.0,
                y: py0 + 4.0,
                text: shown,
                color: theme::INK_2,
                bold: false,
                italic: false,
                face: TextFace::UiSmall,
                clip_id: 0,
            });
        }

        (master, tile_layout)
    }

    fn auto_split_axis(tile_layout: &TileLayout<'_>) -> SplitAxis {
        match tile_layout.panes.iter().find(|p| p.focused) {
            Some(p) => split_axis_for_pane(tile_layout, p.pane),
            None => SplitAxis::Vertical,
        }
    }

    /// Split along `pane`'s longer side (BSP spiral), as `Cmd+N` does for the focused pane.
    fn split_axis_for_pane(tile_layout: &TileLayout<'_>, pane: PaneId) -> SplitAxis {
        tile_layout
            .panes
            .iter()
            .find(|p| p.pane == pane)
            .map_or(SplitAxis::Vertical, |p| {
                if (p.rect.x1 - p.rect.x0) >= (p.rect.y1 - p.rect.y0) {
                    SplitAxis::Vertical
                } else {
                    SplitAxis::Horizontal
                }
            })
    }

    /// Why an alternate-screen program could not be moved into its own pane (it stays inline).
    #[derive(Debug)]
    enum AltScreenMoveError {
        /// The origin pane is not in the active workspace tab, so it cannot be split now.
        OriginNotInActiveTab,
        /// `TileManager::split_focused` did not split the origin pane.
        SplitFailed,
        /// The origin pane has no running PTY, or its block is not a running terminal.
        NoRunningTerminal,
    }

    impl core::fmt::Display for AltScreenMoveError {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.write_str(match self {
                Self::OriginNotInActiveTab => "the pane is not in the active workspace tab",
                Self::SplitFailed => "splitting the pane did not produce a new pane",
                Self::NoRunningTerminal => "the pane has no running terminal block",
            })
        }
    }

    /// Move the alternate-screen program running in pane `origin` into a new pane split off it:
    /// the PTY and its terminal block go to the new pane's store (nothing is re-spawned), the new
    /// pane shows it full-size and takes focus, and `origin` keeps its scrollback with a note on
    /// the block and gets its prompt back. On error nothing has changed.
    fn move_alt_screen_to_new_pane(
        origin: PaneId,
        wm: &mut TileManager<'static>,
        tile_layout: &TileLayout<'_>,
        panes: &mut std::collections::BTreeMap<PaneId, ShellApp>,
    ) -> Result<PaneId, AltScreenMoveError> {
        if !wm.active_tab_panes().iter().any(|&p| p == origin) {
            return Err(AltScreenMoveError::OriginNotInActiveTab);
        }
        let Some(src) = panes.get_mut(&origin) else {
            return Err(AltScreenMoveError::NoRunningTerminal);
        };
        let Some(block_id) = src.active_pty.as_ref().map(|ap| ap.block_id) else {
            return Err(AltScreenMoveError::NoRunningTerminal);
        };
        if !matches!(
            src.store.block(block_id).map(|b| &b.body),
            Some(BlockBody::Terminal { running: true, .. })
        ) {
            return Err(AltScreenMoveError::NoRunningTerminal);
        }
        let cwd = src.cwd().to_owned();
        let axis = split_axis_for_pane(tile_layout, origin);
        let prev_focus = wm.focused_pane();
        wm.focus_pane(origin);
        let new_pid = wm.split_focused(axis);
        if new_pid == origin || wm.focused_pane() != new_pid {
            wm.focus_pane(prev_focus);
            return Err(AltScreenMoveError::SplitFailed);
        }

        let handoff = src.active_pty.take().and_then(|ap| {
            if let Some(terminal) = src.store.take_running_terminal(
                block_id, "↗ moved to its own pane (alternate screen)",
            ) {
                Some((ap, terminal))
            } else {
                src.active_pty = Some(ap);
                None
            }
        });
        let Some((ap, handoff)) = handoff else {
            if !matches!(wm.close_pane(new_pid), CloseOutcome::PaneClosed { .. }) {
                eprintln!("blaze-shell: cannot undo split of pane {}", origin.0);
            }
            wm.focus_pane(prev_focus);
            return Err(AltScreenMoveError::NoRunningTerminal);
        };
        src.pty_fullscreen = false;
        src.pty_focused = false;
        src.pty_inline_rows_override = None;
        src.alt_screen_settled = None;
        src.refresh_prompt(src.prompt.last_exit, src.prompt.last_duration_ms);
        src.auto_scroll_bottom = true;

        let mut dst = ShellApp::new_in(Some(&cwd));
        // The program keeps the text size it was started at.
        dst.font_points = src.font_points;
        let new_block = dst.store.adopt_terminal(handoff);
        dst.active_pty = Some(ActivePty {
            block_id: new_block,
            ..ap
        });
        dst.pty_fullscreen = true;
        dst.pty_focused = true;
        dst.dedicated_tui = Some(origin);
        dst.alt_screen_settled = Some(new_block);
        panes.insert(new_pid, dst);
        Ok(new_pid)
    }

    /// Close dedicated alternate-screen panes whose program has exited, through the same
    /// `close_pane` path as `Cmd+W`, and hand focus back to each one's origin pane if it is still
    /// open. A pane in a background workspace tab closes when its tab is active again; the last
    /// pane of the window is kept (its prompt is live) instead of quitting.
    fn close_finished_dedicated_panes(
        wm: &mut TileManager<'static>,
        panes: &mut std::collections::BTreeMap<PaneId, ShellApp>,
    ) -> bool {
        if !panes.values().any(|p| p.dedicated_tui.is_some() && p.active_pty.is_none()) {
            return false;
        }
        let active = wm.active_tab_panes();
        let finished: Vec<(PaneId, PaneId)> = panes
            .iter()
            .filter(|(pid, p)| {
                p.dedicated_tui.is_some() && p.active_pty.is_none() && active.iter().any(|a| a == *pid)
            })
            .filter_map(|(&pid, p)| p.dedicated_tui.map(|origin| (pid, origin)))
            .collect();
        let mut changed = false;
        for (pid, origin) in finished {
            match wm.close_pane(pid) {
                CloseOutcome::PaneClosed { closed, .. } => {
                    if let Some(mut p) = panes.remove(&closed) {
                        if let Some(ap) = p.active_pty.take() {
                            ap.pty.hangup();
                        }
                    }
                    if panes.contains_key(&origin) {
                        wm.focus_pane(origin);
                    }
                    changed = true;
                }
                CloseOutcome::TabClosed { closed_panes, .. } => {
                    for cp in closed_panes {
                        if let Some(mut p) = panes.remove(&cp) {
                            if let Some(ap) = p.active_pty.take() {
                                ap.pty.hangup();
                            }
                        }
                    }
                    if panes.contains_key(&origin) {
                        wm.focus_pane_anywhere(origin);
                    }
                    changed = true;
                }
                CloseOutcome::LastPaneInLastTab => {
                    if let Some(p) = panes.get_mut(&pid) {
                        p.dedicated_tui = None;
                    }
                    changed = true;
                }
                CloseOutcome::NotFound => {
                    eprintln!(
                        "blaze-shell: closing the finished alternate-screen pane {}: it is not in the active workspace; left open",
                        pid.0
                    );
                    if let Some(p) = panes.get_mut(&pid) {
                        p.dedicated_tui = None;
                    }
                }
            }
        }
        changed
    }

    fn run_palette_action(
        action: PaletteAction,
        wm: &mut TileManager<'static>,
        tile_layout: &TileLayout<'_>,
        panes: &mut std::collections::BTreeMap<PaneId, ShellApp>,
        zoom_changed: &mut bool,
        pty_sizes_dirty: &mut bool,
        sidebar: &mut SidebarMotion,
        now_s: f64,
        quit: &mut bool,
    ) {
        let cwd = panes
            .get(&wm.focused_pane())
            .map(|p| p.cwd().to_owned())
            .unwrap_or_else(|| "/".to_owned());
        match action {
            PaletteAction::NewTab => {
                let (_, new_pid) = wm.new_tab();
                panes.insert(new_pid, ShellApp::new_in(Some(&cwd)));
                *pty_sizes_dirty = true;
            }
            PaletteAction::ToggleSidebar => {
                sidebar.toggle_dock(now_s);
                *pty_sizes_dirty = true;
            }
            PaletteAction::NewTiledPane => {
                let new_pid = wm.split_focused(auto_split_axis(tile_layout));
                panes.insert(new_pid, ShellApp::new_in(Some(&cwd)));
                *pty_sizes_dirty = true;
            }
            PaletteAction::NewWindow => spawn_new_window(&cwd),
            PaletteAction::SplitVertical => {
                let new_pid = wm.split_focused(SplitAxis::Vertical);
                panes.insert(new_pid, ShellApp::new_in(Some(&cwd)));
                *pty_sizes_dirty = true;
            }
            PaletteAction::SplitHorizontal => {
                let new_pid = wm.split_focused(SplitAxis::Horizontal);
                panes.insert(new_pid, ShellApp::new_in(Some(&cwd)));
                *pty_sizes_dirty = true;
            }
            PaletteAction::ToggleZoom => {
                if wm.toggle_zoom() {
                    *pty_sizes_dirty = true;
                }
            }
            PaletteAction::EqualizeSplits => {
                wm.equalize_splits();
                *pty_sizes_dirty = true;
            }
            PaletteAction::ClosePane => match wm.close_focused() {
                CloseOutcome::PaneClosed { closed, .. } => {
                    if let Some(mut p) = panes.remove(&closed) {
                        if let Some(ap) = p.active_pty.take() {
                            ap.pty.hangup();
                        }
                    }
                    *pty_sizes_dirty = true;
                }
                CloseOutcome::TabClosed { closed_panes, .. } => {
                    for pid in closed_panes {
                        if let Some(mut p) = panes.remove(&pid) {
                            if let Some(ap) = p.active_pty.take() {
                                ap.pty.hangup();
                            }
                        }
                    }
                    *pty_sizes_dirty = true;
                }
                CloseOutcome::LastPaneInLastTab => *quit = true,
                CloseOutcome::NotFound => {
                    eprintln!("blaze-shell: close pane: the focused pane is not in the active workspace; nothing closed");
                }
            },
            PaletteAction::ForkBranch => {
                if let Some(p) = panes.get_mut(&wm.focused_pane()) {
                    p.fork_branch();
                }
            }
            PaletteAction::OpenYazi => {
                if let Some(p) = panes.get_mut(&wm.focused_pane()) {
                    let dir = std::path::PathBuf::from(p.cwd());
                    p.yazi = Some(YaziState::open(&dir));
                    p.agent_hub = None;
                }
            }
            PaletteAction::OpenAgentHub => {
                if let Some(p) = panes.get_mut(&wm.focused_pane()) {
                    let host = p.editor.local_host.clone();
                    let home = p.home.clone();
                    let c = p.cwd().to_owned();
                    p.agent_hub = Some(AgentHub::open(
                        &host, &home, &c, ActivePty::managed_agents(&p.active_pty),
                    ));
                    p.yazi = None;
                }
            }
            PaletteAction::OpenHistory => {
                if let Some(p) = panes.get_mut(&wm.focused_pane()) {
                    let c = p.cwd().to_owned();
                    p.editor.start_reverse_search_in(&c);
                }
            }
            PaletteAction::ClearScreen => {
                if let Some(p) = panes.get_mut(&wm.focused_pane()) {
                    p.store.clear_active_branch();
                    p.scroll_y = 0.0;
                }
            }
            PaletteAction::ZoomIn | PaletteAction::ZoomOut | PaletteAction::ResetZoom => {
                let dir = if matches!(action, PaletteAction::ZoomIn) {
                    1
                } else if matches!(action, PaletteAction::ZoomOut) {
                    -1
                } else {
                    0
                };
                if let Some(p) = panes.get_mut(&wm.focused_pane()) {
                    p.font_points = zoomed_font_points(p.font_points, dir);
                    *zoom_changed = true;
                }
            }
        }
    }

    /// Install standard macOS Application and Window menus so system shortcuts
    /// (`Cmd+H` Hide, `Cmd+Opt+H` Hide Others, `Cmd+M` Minimize, `Cmd+Q` Quit,
    /// `Cmd+`` ` window cycling) behave like a first-class native macOS app.
    fn install_macos_menu(app: &NSApplication, mtm: MainThreadMarker) {
        let menubar = NSMenu::new(mtm);

        // 1. Application menu ("blaze-shell").
        let app_menu_item = NSMenuItem::new(mtm);
        let app_menu = NSMenu::initWithTitle(NSMenu::alloc(mtm), &NSString::from_str("blaze-shell"));
        // SAFETY: standard AppKit responder selectors (`hide:`, `hideOtherApplications:`,
        // `unhideAllApplications:`, `terminate:`) are valid Objective-C selectors on NSApplication.
        unsafe {
            let hide_item = NSMenuItem::initWithTitle_action_keyEquivalent(
                NSMenuItem::alloc(mtm),
                &NSString::from_str("Hide blaze-shell"),
                Some(sel!(hide:)),
                &NSString::from_str("h"),
            );
            app_menu.addItem(&hide_item);

            let hide_others = NSMenuItem::initWithTitle_action_keyEquivalent(
                NSMenuItem::alloc(mtm),
                &NSString::from_str("Hide Others"),
                Some(sel!(hideOtherApplications:)),
                &NSString::from_str("h"),
            );
            hide_others.setKeyEquivalentModifierMask(
                NSEventModifierFlags::Command | NSEventModifierFlags::Option,
            );
            app_menu.addItem(&hide_others);

            let show_all = NSMenuItem::initWithTitle_action_keyEquivalent(
                NSMenuItem::alloc(mtm),
                &NSString::from_str("Show All"),
                Some(sel!(unhideAllApplications:)),
                &NSString::from_str(""),
            );
            app_menu.addItem(&show_all);

            app_menu.addItem(&NSMenuItem::separatorItem(mtm));

            let quit_item = NSMenuItem::initWithTitle_action_keyEquivalent(
                NSMenuItem::alloc(mtm),
                &NSString::from_str("Quit blaze-shell"),
                Some(sel!(terminate:)),
                &NSString::from_str("q"),
            );
            app_menu.addItem(&quit_item);
        }
        app_menu_item.setSubmenu(Some(&app_menu));
        menubar.addItem(&app_menu_item);

        // 2. Window menu ("Window").
        let win_menu_item = NSMenuItem::new(mtm);
        let win_menu = NSMenu::initWithTitle(NSMenu::alloc(mtm), &NSString::from_str("Window"));
        // SAFETY: standard AppKit NSWindow/NSApplication selectors.
        unsafe {
            let min_item = NSMenuItem::initWithTitle_action_keyEquivalent(
                NSMenuItem::alloc(mtm),
                &NSString::from_str("Minimize"),
                Some(sel!(performMiniaturize:)),
                &NSString::from_str("m"),
            );
            win_menu.addItem(&min_item);

            let zoom_item = NSMenuItem::initWithTitle_action_keyEquivalent(
                NSMenuItem::alloc(mtm),
                &NSString::from_str("Zoom"),
                Some(sel!(performZoom:)),
                &NSString::from_str(""),
            );
            win_menu.addItem(&zoom_item);

            win_menu.addItem(&NSMenuItem::separatorItem(mtm));

            let front_item = NSMenuItem::initWithTitle_action_keyEquivalent(
                NSMenuItem::alloc(mtm),
                &NSString::from_str("Bring All to Front"),
                Some(sel!(arrangeInFront:)),
                &NSString::from_str(""),
            );
            win_menu.addItem(&front_item);
        }
        win_menu_item.setSubmenu(Some(&win_menu));
        menubar.addItem(&win_menu_item);

        app.setMainMenu(Some(&menubar));
        app.setWindowsMenu(Some(&win_menu));
    }

    enum ResizeEvent {
        WillStartLiveResize,
        FrameSize { size: NSSize, live: bool },
        DidEndLiveResize,
    }

    thread_local! {
        static RESIZE_HOOK: RefCell<Option<*mut dyn FnMut(ResizeEvent)>> = const { RefCell::new(None) };
    }

    fn dispatch_resize_event(ev: ResizeEvent) {
        let ptr = RESIZE_HOOK.with(|c| c.borrow_mut().take());
        if let Some(p) = ptr {
            // SAFETY: `p` is installed on the main thread for the dynamic extent of an AppKit
            // modal call via `with_resize_hook` and restored before returning; taking prevents
            // re-entrant double-borrows if AppKit nests another layout call.
            unsafe { (*p)(ev) };
            RESIZE_HOOK.with(|c| *c.borrow_mut() = Some(p));
        }
    }

    fn with_resize_hook<R>(f: &mut dyn FnMut(ResizeEvent), body: impl FnOnce() -> R) -> R {
        struct Reset(Option<*mut dyn FnMut(ResizeEvent)>);
        impl Drop for Reset {
            fn drop(&mut self) {
                RESIZE_HOOK.with(|c| *c.borrow_mut() = self.0);
            }
        }
        // SAFETY: `f` outlives `body()` and `Reset::drop` unconditionally clears the thread-local
        // hook before `f` can be invalidated (even across panics).
        let raw: *mut dyn FnMut(ResizeEvent) = unsafe { core::mem::transmute(f) };
        let prev = RESIZE_HOOK.with(|c| c.borrow_mut().replace(raw));
        let _guard = Reset(prev);
        body()
    }

    define_class!(
        // SAFETY: `NSView` subclass with empty ivars on the main thread only; forwards to super.
        #[unsafe(super(NSView, NSResponder, NSObject))]
        #[thread_kind = MainThreadOnly]
        #[name = "BlazeMetalView"]
        struct BlazeMetalView;

        // SAFETY: NSView inherits the full NSObject protocol implementation.
        unsafe impl NSObjectProtocol for BlazeMetalView {}

        impl BlazeMetalView {
            // SAFETY: NSView takes an NSSize by value and returns void.
            #[unsafe(method(setFrameSize:))]
            fn set_frame_size(&self, size: NSSize) {
                // SAFETY: NSView implements setFrameSize: with the same ABI.
                let _: () = unsafe { msg_send![super(self), setFrameSize: size] };
                dispatch_resize_event(ResizeEvent::FrameSize { size, live: self.inLiveResize() });
            }

            // SAFETY: NSView's notification takes no arguments and returns void.
            #[unsafe(method(viewWillStartLiveResize))]
            fn will_start_live_resize(&self) {
                // SAFETY: forwarding to superclass.
                let _: () = unsafe { msg_send![super(self), viewWillStartLiveResize] };
                dispatch_resize_event(ResizeEvent::WillStartLiveResize);
            }

            // SAFETY: NSView's notification takes no arguments and returns void.
            #[unsafe(method(viewDidEndLiveResize))]
            fn did_end_live_resize(&self) {
                // SAFETY: forwarding to superclass.
                let _: () = unsafe { msg_send![super(self), viewDidEndLiveResize] };
                dispatch_resize_event(ResizeEvent::DidEndLiveResize);
            }

            // SAFETY: NSView accepts a nullable NSEvent and returns BOOL.
            #[unsafe(method(acceptsFirstMouse:))]
            fn accepts_first_mouse(&self, _event: Option<&NSEvent>) -> bool {
                true
            }
        }
    );

    impl BlazeMetalView {
        fn new(mtm: MainThreadMarker, frame: NSRect) -> Retained<Self> {
            let this = Self::alloc(mtm).set_ivars(());
            // SAFETY: calling `NSView`'s designated initializer `initWithFrame:` on main thread.
            unsafe { msg_send![super(this), initWithFrame: frame] }
        }
    }

    // Keep the rasterized buffers alive through drawing or offscreen PNG capture.
    fn with_frame<R>(
        scene: &Scene,
        size: NSSize,
        scale: f64,
        anim_epoch: Option<Instant>,
        renderer: &Renderer,
        atlases: (&mut FontBook, &mut IconAtlas, &mut ImageAtlas),
        draw: impl FnOnce(&FrameDraw<'_>) -> R,
    ) -> (R, bool) {
        let (fonts, icon_atlas, image_atlas) = atlases;

        let vh = ui_coord(size.height);
        let glyphs = fonts.rasterize_runs(&scene.text_runs, vh);
        let overlay_glyphs = fonts.rasterize_runs(&scene.overlay_text, vh);
        fonts.drain_pending_into(|slot, texels| renderer.upload(slot, texels));
        let mut icons = icon_atlas.rasterize_quads(&scene.icon_quads);
        icon_atlas.rasterize_emoji_quads_into(&scene.emoji_quads, &mut icons);
        icon_atlas.rasterize_custom_symbol_quads_into(&scene.custom_symbols, &mut icons);
        let overlay_icons = icon_atlas.rasterize_quads(&scene.overlay_icons);
        for (slot, rgba) in icon_atlas.pending.drain(..) {
            renderer.upload_icon(slot, &rgba);
        }
        let anim_ms = anim_epoch.map_or(0, |epoch| {
            u64::try_from(epoch.elapsed().as_millis()).unwrap_or(u64::MAX)
        });
        let (images, any_anim) = image_atlas.rasterize_quads(&scene.image_quads, anim_ms, vh);
        let (overlay_images, any_ov_anim) =
            image_atlas.rasterize_quads(&scene.overlay_images, anim_ms, vh);
        image_atlas.drain_pending_into(|slot, rgba| renderer.upload_image(slot, rgba));

        let vp = ViewportUniform {
            size: [ui_coord(size.width), ui_coord(size.height)],
            dpr: ui_coord(scale),
            time: 0.0,
        };
        let frame = FrameDraw {
            vp,
            clear: scene.clear_color,
            clips: &scene.clips,
            rects: &scene.rects,
            glyphs: &glyphs,
            icons: &icons,
            images: &images,
            over_rects: &scene.over_rects,
            overlay_rects: &scene.overlay_rects,
            overlay_icons: &overlay_icons,
            overlay_images: &overlay_images,
            overlay_glyphs: &overlay_glyphs,
        };
        (draw(&frame), any_anim || any_ov_anim)
    }

    fn clear_draw_data(scene: &mut Scene) {
        // Keep `text_runs`, hit regions, drag sources & composer geometry in `composite_scene`
        // for instant mouse hover, output text selection, and `Cmd+C` extraction!
        scene.rects.clear();
        scene.icon_quads.clear();
        scene.emoji_quads.clear();
        scene.custom_symbols.clear();
        scene.image_quads.clear();
        scene.over_rects.clear();
        scene.overlay_rects.clear();
        scene.overlay_icons.clear();
        scene.overlay_images.clear();
        scene.overlay_text.clear();
    }

    fn remember_sidebar_owners(owners: &mut Vec<(TabId, PaneId)>, wm: &TileManager<'_>) {
        owners.clear();
        owners.extend(wm.tabs().iter().map(|tab| (tab.id, tab.focused)));
    }

    #[test]
    fn sidebar_branch_hit_stays_with_its_rendered_pane() {
        let (mut wm, tab, first) = TileManager::new(Alloc::global());
        let mut owners = Vec::new();
        remember_sidebar_owners(&mut owners, &wm);
        let second = wm.split_focused(SplitAxis::Horizontal);
        assert!(!owners.contains(&(tab, second)));
        assert!(owners.contains(&(tab, first)));
        remember_sidebar_owners(&mut owners, &wm);
        assert_eq!(owners, vec![(tab, second)]);
    }

    // Match the renderer's 128 MiB BGRA frame budget on the onscreen Metal layer.
    // The viewport stays in logical points even when the backing texture is smaller.
    fn drawable_size(size: NSSize, scale: f64) -> NSSize {
        let w = (size.width * scale).round().max(1.0).min(16_384.0);
        let h = (size.height * scale).round().max(1.0).min(16_384.0);
        let factor = (33_554_432.0 / (w * h)).sqrt().min(1.0);
        NSSize::new((w * factor).floor().max(1.0), (h * factor).floor().max(1.0))
    }

    /// Reflow and present the resized scene inside the active CoreAnimation transaction.
    fn with_window_resize(
        window: &NSWindow,
        layer: &CAMetalLayer,
        renderer: &Renderer,
        wm: &TileManager<'static>,
        panes: &mut std::collections::BTreeMap<PaneId, ShellApp>,
        fonts: &mut FontBook,
        icon_atlas: &mut IconAtlas,
        image_atlas: &mut ImageAtlas,
        size: &mut NSSize,
        scale: &mut f64,
        anim_epoch: Instant,
        has_animated_images: &mut bool,
        tile_layout: &mut TileLayout<'static>,
        composite_scene: &mut Scene,
        sidebar_owners: &mut Vec<(TabId, PaneId)>,
        pty_sizes_dirty: &mut bool,
        dirty: &mut bool,
        last_pty_sync: &mut Instant,
        chrome: Chrome,
        dispatch: impl FnOnce(),
    ) {
        with_resize_hook(&mut |ev| match ev {
            ResizeEvent::WillStartLiveResize => {
                layer.setPresentsWithTransaction(true);
            }
            ResizeEvent::DidEndLiveResize => {
                layer.setPresentsWithTransaction(false);
                *pty_sizes_dirty = true;
                *dirty = true;
            }
            ResizeEvent::FrameSize { size: new_size, live } => {
                if new_size.width < 40.0 || new_size.height < 40.0 || !window.isVisible() {
                    return;
                }
                let new_scale = window.backingScaleFactor().max(1.0);
                if (new_scale - *scale).abs() > f64::EPSILON {
                    *scale = new_scale;
                    *fonts = FontBook::new(FONT_POINTS, *scale);
                    icon_atlas.rescale(icon_atlas_scale(panes, *scale));
                    image_atlas.set_scale(*scale);
                }
                *size = new_size;
                CATransaction::begin();
                CATransaction::setDisableActions(true);
                layer.setContentsScale(*scale);
                layer.setDrawableSize(drawable_size(*size, *scale));
                CATransaction::commit();

                if !live {
                    layer.setPresentsWithTransaction(true);
                }

                let cursor_vis = window.isKeyWindow();
                let (mut scene, next_tl) = build_window_scene(
                    wm,
                    panes,
                    ui_coord(size.width),
                    ui_coord(size.height),
                    fonts,
                    cursor_vis,
                    now_ns(),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    chrome,
                );
                *tile_layout = next_tl;

                if !live || last_pty_sync.elapsed().as_millis() >= 50 {
                    sync_pty_sizes(panes, tile_layout, fonts, *scale);
                    *last_pty_sync = Instant::now();
                    *pty_sizes_dirty = false;
                } else {
                    *pty_sizes_dirty = true;
                }
                *has_animated_images = with_frame(
                    &scene, *size, *scale, Some(anim_epoch), renderer,
                    (&mut *fonts, &mut *icon_atlas, &mut *image_atlas),
                    |frame| renderer.draw(layer, frame),
                ).1;
                if !live {
                    CATransaction::flush();
                    layer.setPresentsWithTransaction(false);
                }
                clear_draw_data(&mut scene);
                *composite_scene = scene;
                remember_sidebar_owners(sidebar_owners, wm);
                *dirty = false;
            }
        }, dispatch);
    }

    /// Where a window's startup time goes: with `BLAZE_SHELL_STARTUP_TRACE` set, each phase's own
    /// milliseconds and the running total (from the entry of `run`, so after dyld) go to stderr.
    struct StartupTrace {
        on: bool,
        start: Instant,
        last: Instant,
    }

    impl StartupTrace {
        fn begin() -> Self {
            let now = Instant::now();
            Self { on: std::env::var_os("BLAZE_SHELL_STARTUP_TRACE").is_some(), start: now, last: now }
        }

        /// The phase named `phase` ended now.
        fn mark(&mut self, phase: &str) {
            if !self.on {
                return;
            }
            let now = Instant::now();
            eprintln!(
                "blaze-shell startup: {phase:<22} {:>7.2} ms  (at {:>7.2} ms)",
                now.duration_since(self.last).as_secs_f64() * 1e3,
                now.duration_since(self.start).as_secs_f64() * 1e3,
            );
            self.last = now;
        }
    }

    #[derive(Default)]
    struct WorkspaceOverlays {
        popover: Option<ActivePopover>,
        selection: Option<TextSelection>,
        nav: Option<OutputNav>,
    }

    impl WorkspaceOverlays {
        fn workspace_changed(&mut self, pty_sizes_dirty: &mut bool, dirty: &mut bool) {
            *self = Self::default();
            *pty_sizes_dirty = true;
            *dirty = true;
        }
    }

    pub fn run(args: Vec<String>) {
        let Some(mtm) = MainThreadMarker::new() else {
            eprintln!("blaze-shell must run on the main thread");
            return;
        };
        let mut startup = StartupTrace::begin();
        let cli = parse_cli(args);

        // SAFETY: single-threaded startup before any worker thread is spawned.
        unsafe {
            std::env::set_var("TERM", "xterm-256color");
            std::env::set_var("COLORTERM", "truecolor");
            std::env::set_var("CLICOLOR", "1");
            std::env::set_var("TERM_PROGRAM", "blaze-shell");
        }

        // Publish the terminal environment before AppKit can start worker threads.
        let term_home = std::env::var("HOME").unwrap_or_else(|_| "/".to_owned());
        use blaze_shell::term_server::{ENV_TERM_API, ENV_TERM_SOCK, start_global_with_env};
        let term_server = start_global_with_env(&term_home, |socket| {
            // SAFETY: startup is single-threaded. This callback runs before the
            // listener starts, or after setup/spawn failure with no listener.
            unsafe {
                if let Some(path) = socket {
                    std::env::set_var(ENV_TERM_SOCK, path);
                    std::env::set_var(ENV_TERM_API, "1");
                } else {
                    std::env::remove_var(ENV_TERM_SOCK);
                    std::env::remove_var(ENV_TERM_API);
                }
            }
        });
        let mut last_term_rev = term_server.revision();
        startup.mark("term server");

        let app = NSApplication::sharedApplication(mtm);
        app.setActivationPolicy(if cli.screenshot.is_some() {
            NSApplicationActivationPolicy::Accessory
        } else {
            NSApplicationActivationPolicy::Regular
        });
        if cli.screenshot.is_none() {
            install_macos_menu(&app, mtm);
        }
        app.finishLaunching();
        startup.mark("appkit launch");

        let init_w = 1140.0;
        let init_h = 820.0;
        let rect = NSRect::new(NSPoint::new(160.0, 120.0), NSSize::new(init_w, init_h));
        let style = NSWindowStyleMask::Titled
            | NSWindowStyleMask::Closable
            | NSWindowStyleMask::Miniaturizable
            | NSWindowStyleMask::Resizable
            | NSWindowStyleMask::FullSizeContentView;
        // SAFETY: valid content rect, style mask, and buffered backing store on main thread.
        let window = unsafe {
            NSWindow::initWithContentRect_styleMask_backing_defer(
                NSWindow::alloc(mtm),
                rect,
                style,
                NSBackingStoreType::Buffered,
                false,
            )
        };
        // SAFETY: `window` stays alive for the duration of `run()`.
        unsafe { window.setReleasedWhenClosed(false) };
        window.setTitle(&NSString::from_str("blaze-shell"));
        window.setTitleVisibility(NSWindowTitleVisibility::Hidden);
        window.setTitlebarAppearsTransparent(true);
        window.setMovableByWindowBackground(false);
        window.setAcceptsMouseMovedEvents(true);
        // A see-through window: the sidebar and the margin around the content card show the
        // blurred desktop through an `NSVisualEffectView`; the content card itself is opaque.
        window.setOpaque(false);
        window.setBackgroundColor(Some(&objc2_app_kit::NSColor::clearColor()));
        // SAFETY: `NSAppearanceNameDarkAqua` is a valid static AppKit constant.
        let dark_name = unsafe { objc2_app_kit::NSAppearanceNameDarkAqua };
        if let Some(app_dark) = objc2_app_kit::NSAppearance::appearanceNamed(dark_name) {
            use objc2_app_kit::NSAppearanceCustomization as _;
            window.setAppearance(Some(&app_dark));
        }
        window.setMinSize(NSSize::new(420.0, 260.0));
        let view = BlazeMetalView::new(mtm, NSRect::new(NSPoint::new(0.0, 0.0), NSSize::new(init_w, init_h)));
        view.setAutoresizingMask(
            NSAutoresizingMaskOptions::ViewWidthSizable
                | NSAutoresizingMaskOptions::ViewHeightSizable,
        );
        let backdrop = objc2_app_kit::NSVisualEffectView::initWithFrame(
            objc2_app_kit::NSVisualEffectView::alloc(mtm),
            NSRect::new(NSPoint::new(0.0, 0.0), NSSize::new(init_w, init_h)),
        );
        backdrop.setMaterial(objc2_app_kit::NSVisualEffectMaterial::Sidebar);
        backdrop.setBlendingMode(objc2_app_kit::NSVisualEffectBlendingMode::BehindWindow);
        backdrop.setState(objc2_app_kit::NSVisualEffectState::Active);
        backdrop.setAutoresizingMask(
            NSAutoresizingMaskOptions::ViewWidthSizable
                | NSAutoresizingMaskOptions::ViewHeightSizable,
        );
        window.setContentView(Some(&backdrop));
        backdrop.addSubview(&view);
        window.makeFirstResponder(Some(&view));

        startup.mark("window and view");
        let Some(device) = MTLCreateSystemDefaultDevice() else {
            eprintln!("blaze-shell: no Metal GPU device");
            std::process::exit(1);
        };
        let renderer = Renderer::new(device);
        startup.mark("metal renderer");
        let layer = CAMetalLayer::new();
        layer.setDevice(Some(renderer.device()));
        layer.setPixelFormat(PIXEL_FORMAT);
        layer.setFramebufferOnly(true);
        // Disable implicit CoreAnimation stretch/fade actions and anchor contents top-left
        // (matching `den-native`) so window resizes never stretch old frames or flash white.
        CATransaction::begin();
        CATransaction::setDisableActions(true);
        // SAFETY: `kCAGravityTopLeft` is a valid QuartzCore static NSString constant.
        layer.setContentsGravity(unsafe { kCAGravityTopLeft });
        // Transparent where nothing is drawn, so the blurred backdrop shows through.
        layer.setOpaque(false);
        let ground = CGColor::new_srgb(0.0, 0.0, 0.0, 0.0);
        layer.setBackgroundColor(Some(&ground));
        CATransaction::commit();
        view.setLayer(Some(&layer));
        view.setWantsLayer(true);

        if cli.screenshot.is_none() {
            window.center();
            window.makeKeyAndOrderFront(None);
            app.activateIgnoringOtherApps(true);
        }

        startup.mark("show window");
        let mut scale = window.backingScaleFactor().max(1.0);
        let mut fonts = FontBook::new(FONT_POINTS, scale);
        // The process's heap, named once at the program's entry (D102); `main` taking `heap: Heap` is listed.
        let heap = blaze_own::Heap::process();
        let mut icon_atlas = IconAtlas::new(scale, heap.alloc());
        let mut image_atlas = ImageAtlas::new(scale);
        startup.mark("fonts and atlases");
        let mut size = view.bounds().size;
        layer.setContentsScale(scale);
        layer.setDrawableSize(drawable_size(size, scale));

        let (mut wm, _, first_pane_id) = TileManager::new(heap.alloc());
        let mut panes: std::collections::BTreeMap<PaneId, ShellApp> = std::collections::BTreeMap::new();
        let mut first_pane = ShellApp::new_in(cli.cwd.as_deref());
        startup.mark("first pane");
        let first_metrics = fonts.metrics(first_pane.font_points);
        let (init_cols, init_rows) = grid_for(size, first_metrics, scale);
        let cell_px = cell_px_of(first_metrics);
        let mut demo_popover: Option<ActivePopover> = None;
        if cli.demo {
            first_pane.populate_demo(
                init_cols,
                init_rows,
                cell_px,
                cli.scroll_bottom,
                cli.demo_popup,
                cli.demo_history,
            );
        }
        if let Some(ref startup_cmd) = cli.cmd {
            first_pane.submit_command(startup_cmd, init_cols, init_rows, cell_px, false);
            if let Some(sy) = cli.scroll_y {
                first_pane.scroll_y = sy.max(0.0);
                first_pane.auto_scroll_bottom = false;
                first_pane.scroll_to_block = None;
            } else if !cli.scroll_bottom {
                first_pane.scroll_y = 0.0;
                first_pane.auto_scroll_bottom = false;
                first_pane.scroll_to_block = None;
            }
        }
        let demo_cwd = first_pane.cwd().to_owned();
        panes.insert(first_pane_id, first_pane);

        if cli.demo_tiled {
            // Create a 3-pane SOTA BSP layout (left: shell + ls -l, top-right: yazi, bottom-right: git status)
            // plus a 2nd workspace tab so screenshots verify both tiling chrome and workspace tabs!
            let right_top_id = wm.split_focused(SplitAxis::Vertical);
            let mut right_top = ShellApp::new_in(Some(&demo_cwd));
            right_top.yazi = Some(YaziState::open(std::path::Path::new(&demo_cwd)));
            panes.insert(right_top_id, right_top);

            let right_bot_id = wm.split_focused(SplitAxis::Horizontal);
            let mut right_bot = ShellApp::new_in(Some(&demo_cwd));
            right_bot.submit_command("git status", init_cols / 2, init_rows / 2, cell_px, false);
            panes.insert(right_bot_id, right_bot);

            let (_, tab2_pane_id) = wm.new_tab();
            panes.insert(tab2_pane_id, ShellApp::new_in(Some(&demo_cwd)));
            if !wm.focus_pane_anywhere(first_pane_id) {
                eprintln!("blaze-shell: first demo pane is missing");
            }

            // Also preview the rich `site/` folder hover popover if present!
            let site_dir = std::path::Path::new(&demo_cwd).join("site");
            if site_dir.is_dir() {
                demo_popover = Some(ActivePopover {
                    anchor: HitRect::new(24.0, 210.0, 140.0, 232.0),
                    kind: load_hover_preview(&site_dir, "site/", Some("folder_macos"), 14),
                    pinned: true,
                });
            }
        }

        // Offscreen deterministic screenshot mode: render 1 frame (warming atlases) and exit.
        if let Some(shot_path) = cli.screenshot {
            let frame_now = now_ns();
            let (scene, _) = build_window_scene(
                &wm,
                &mut panes,
                ui_coord(size.width),
                ui_coord(size.height),
                &mut fonts,
                true,
                frame_now,
                None,
                None,
                None,
                demo_popover.as_ref(),
                None,
                None,
                None,
                None,
                if cli.sidebar {
                    Chrome::docked(ui_coord(size.width))
                } else {
                    Chrome::hidden(ui_coord(size.width))
                },
            );
            let pixels = drawable_size(size, scale);
            let w_px = usize::try_from(ui_units(pixels.width)).unwrap_or(16_384);
            let h_px = usize::try_from(ui_units(pixels.height)).unwrap_or(16_384);
            let (capture, _) = with_frame(
                &scene, size, scale, None, &renderer,
                (&mut fonts, &mut icon_atlas, &mut image_atlas),
                |frame| renderer.render_png(w_px, h_px, frame),
            );
            let png = match capture {
                Ok(png) => png,
                Err(e) => {
                    eprintln!("blaze-shell screenshot failed: {e}");
                    std::process::exit(1);
                }
            };
            if let Err(e) = std::fs::write(&shot_path, png) {
                eprintln!("blaze-shell screenshot failed: write png `{}`: {e}", shot_path.display());
                std::process::exit(1);
            }
            return;
        }

        let mut pty_buf = vec![0u8; 1 << 16];
        let mut keybuf = [0u8; 128];
        let mut dirty = true;
        let mut was_key_window = window.isKeyWindow();
        let mut pty_sizes_dirty = false;
        let mut composite_scene = Scene::new();
        let mut sidebar_owners = Vec::new();
        let mut tile_layout = TileLayout::empty(heap.alloc());
        let mut dragging_split: Option<SplitHandle> = None;
        let mut dragging_agent_sidebar = false;
        let mut dragging_table_col: Option<(BlockId, usize, f32)> = None;
        let mut last_cli_spec_rev = blaze_shell::cli_spec_driver::spec_revision();
        let mut last_dust_rev = blaze_shell::dust_driver::dust_revision();
        let mut last_git_meta_rev = blaze_shell::git_meta_driver::git_meta_revision();
        let mut last_remote_rev = blaze_shell::remote_driver::remote_complete_revision();
        let mut last_app_icon_rev = blaze_shell::sysmon_driver::app_icon_revision();
        let mut last_agent_probe_rev = blaze_shell::agent_probe::probe_revision();
        let mut last_folder_proc_rev = blaze_shell::sysmon_driver::folder_proc_revision();
        let mut last_folder_poll = Instant::now() - core::time::Duration::from_secs(5);
        let mut command_palette: Option<CommandPalette> = None;
        let mut find_bar: Option<blaze_shell::find::FindBar> = None;
        let mut find_needs_scroll = false;
        let mut last_cursor_rect: Option<[f32; 4]> = None;
        let mut trail_prev: Option<[f32; 4]> = None;
        let mut trail_start: Option<Instant> = None;
        let mut last_running_tick = Instant::now();
        let mut last_anim_tick = Instant::now();
        let mut has_animated_images = false;
        let anim_epoch = Instant::now();
        let mut pending_drag: Option<PendingDrag> = None;
        let mut selecting_composer = false;
        let mut selecting_output = false;
        let mut overlays = WorkspaceOverlays::default();
        let mut popup_engaged = false;
        let mut zoom_changed = false;
        let mut cur_cursor: Option<CursorKind> = None;
        let mut last_mouse: Option<(f32, f32)> = None;
        let mut last_hovered_link: Option<String> = None;
        let mut was_hidden = false;
        let mut last_pty_sync = Instant::now();
        // Trackpad travel over a terminal pane not yet sent to its program as a wheel step:
        // `(pane, logical pixels)`, positive when scrolling up.
        let mut pty_wheel_px: Option<(PaneId, f32)> = None;
        let mut first_frame_drawn = false;
        let mut sidebar = if cli.sidebar {
            SidebarMotion::docked_at_rest()
        } else {
            SidebarMotion::hidden()
        };
        // Set at the top of every loop iteration, before any event reads it.
        let mut chrome: Chrome;
        let mut traffic_lights_shown: Option<bool> = None;

        loop {
            let mut quit = false;
            // Sidebar geometry for this iteration's events and frame; the traffic lights live
            // in the sidebar, so they show only while it does.
            let now_s = anim_epoch.elapsed().as_secs_f64();
            chrome = sidebar.chrome(ui_coord(size.width), now_s);
            if sidebar.moving(now_s) {
                dirty = true;
            }
            let lights = chrome.traffic_lights_visible();
            autoreleasepool(|_| {
                if traffic_lights_shown != Some(lights) {
                    set_traffic_lights_visible(&window, lights);
                    traffic_lights_shown = Some(lights);
                }
                // SAFETY: `NSDefaultRunLoopMode` is a valid Foundation static string.
                let mode = unsafe { NSDefaultRunLoopMode };
                let until = NSDate::dateWithTimeIntervalSinceNow(crate::event_poll_timeout_secs(
                    dirty,
                    was_hidden,
                ));
                let mut events: Vec<Retained<NSEvent>> = Vec::with_capacity(8);
                with_window_resize(
                    &window, &layer, &renderer, &wm, &mut panes, &mut fonts,
                    &mut icon_atlas, &mut image_atlas, &mut size, &mut scale, anim_epoch,
                    &mut has_animated_images, &mut tile_layout, &mut composite_scene,
                    &mut sidebar_owners, &mut pty_sizes_dirty, &mut dirty, &mut last_pty_sync, chrome,
                    || {
                        if let Some(first) = app.nextEventMatchingMask_untilDate_inMode_dequeue(
                            NSEventMask::Any,
                            Some(&until),
                            mode,
                            true,
                        ) {
                            events.push(first);
                            // Leave excess events queued in AppKit for the next frame.
                            while events.len() < 1024 {
                                let Some(more) = app.nextEventMatchingMask_untilDate_inMode_dequeue(
                                    NSEventMask::Any,
                                    None,
                                    mode,
                                    true,
                                ) else { break };
                                events.push(more);
                            }
                        }
                    },
                );
                for ev in events {
                    match ev.r#type() {
                        NSEventType::KeyDown if window.isKeyWindow() => {
                            let flags = ev.modifierFlags();
                            let key = keys::key_of(ev.keyCode());
                            let shift = flags.contains(NSEventModifierFlags::Shift);
                            let ctrl = flags.contains(NSEventModifierFlags::Control);
                            let alt = flags.contains(NSEventModifierFlags::Option);
                            let chars = ev
                                .charactersIgnoringModifiers()
                                .map(|s| s.to_string())
                                .unwrap_or_default();
                            let lower = chars.to_ascii_lowercase();

                            // Native macOS application & window shortcuts ALWAYS win (never swallowed
                            // by the composer, Command Palette, Yazi, or active PTY).
                            if flags.contains(NSEventModifierFlags::Command) {
                                if !ctrl && !alt && !shift && (key == Key::KeyH || lower == "h") {
                                    app.hide(None);
                                    continue;
                                }
                                if !ctrl && !alt && !shift && (key == Key::KeyM || lower == "m") {
                                    window.miniaturize(None);
                                    continue;
                                }
                                if !ctrl && !alt && shift && (key == Key::KeyF || lower == "f") {
                                    if let Some(pane) = panes.get_mut(&wm.focused_pane()) {
                                        if pane.active_sysmon.is_some() {
                                            pane.sysmon_fullscreen = !pane.sysmon_fullscreen;
                                            dirty = true;
                                        } else if pane.active_pty.is_some() {
                                            pane.pty_fullscreen = !pane.pty_fullscreen;
                                            if pane.pty_fullscreen {
                                                pane.set_pty_focus(true);
                                            }
                                            pty_sizes_dirty = true;
                                            dirty = true;
                                        }
                                    }
                                    continue;
                                }
                                if ctrl && !alt && !shift && (key == Key::KeyF || lower == "f") {
                                    window.toggleFullScreen(None);
                                    continue;
                                }
                                if !ctrl && !alt && !shift && (key == Key::KeyQ || lower == "q") {
                                    quit = true;
                                    continue;
                                }
                            }

                            // 0. `Cmd+F` / `Cmd+G` / `Cmd+Shift+G` / `Cmd+E`: native Find in Scrollback & Output!
                            if flags.contains(NSEventModifierFlags::Command) && !ctrl && !alt {
                                if !shift && (key == Key::KeyF || lower == "f") {
                                    let initial = overlays.selection.and_then(|doc_sel| {
                                        let sy = panes
                                            .get(&wm.focused_pane())
                                            .map_or(0.0, |p| p.scroll_y);
                                        let screen_sel = offset_selection(doc_sel, 0.0, -sy);
                                        let (_, txt) = compute_text_selection(
                                            &composite_scene.text_runs,
                                            fonts.cell_metrics(focused_font_points(&wm, &panes)),
                                            screen_sel,
                                            TOP_BAR_H,
                                        );
                                        let t = txt.trim();
                                        (!t.is_empty() && !t.contains('\n')).then(|| t.to_owned())
                                    });
                                    command_palette = None;
                                    overlays.popover = None;
                                    if let Some(fb) = &mut find_bar {
                                        if let Some(init) = initial {
                                            *fb = blaze_shell::find::FindBar::new(Some(&init));
                                            find_needs_scroll = true;
                                        }
                                    } else {
                                        find_bar = Some(blaze_shell::find::FindBar::new(initial.as_deref()));
                                        find_needs_scroll = true;
                                    }
                                    dirty = true;
                                    continue;
                                }
                                if !shift && (key == Key::KeyE || lower == "e") {
                                    if let Some(doc_sel) = overlays.selection {
                                        let sy = panes
                                            .get(&wm.focused_pane())
                                            .map_or(0.0, |p| p.scroll_y);
                                        let screen_sel = offset_selection(doc_sel, 0.0, -sy);
                                        let (_, txt) = compute_text_selection(
                                            &composite_scene.text_runs,
                                            fonts.cell_metrics(focused_font_points(&wm, &panes)),
                                            screen_sel,
                                            TOP_BAR_H,
                                        );
                                        let t = txt.trim();
                                        if !t.is_empty() && !t.contains('\n') {
                                            find_bar = Some(blaze_shell::find::FindBar::new(Some(t)));
                                            find_needs_scroll = true;
                                            dirty = true;
                                            continue;
                                        }
                                    }
                                }
                                if key == Key::KeyG || lower == "g" {
                                    if let Some(fb) = &mut find_bar {
                                        if shift {
                                            fb.prev_match();
                                        } else {
                                            fb.next_match();
                                        }
                                        find_needs_scroll = true;
                                        dirty = true;
                                        continue;
                                    }
                                }
                            }

                            // 0a. Route keys into the floating `Cmd+F` Find Bar when open.
                            if let Some(fb) = &mut find_bar {
                                if key == Key::Escape {
                                    find_bar = None;
                                    dirty = true;
                                    continue;
                                }
                                if !flags.contains(NSEventModifierFlags::Command)
                                    || key == Key::Backspace
                                    || key == Key::KeyV
                                    || key == Key::ArrowLeft
                                    || key == Key::ArrowRight
                                {
                                    if matches!(key, Key::Enter | Key::NumpadEnter) {
                                        if shift {
                                            fb.prev_match();
                                        } else {
                                            fb.next_match();
                                        }
                                        find_needs_scroll = true;
                                        dirty = true;
                                        continue;
                                    } else if key == Key::Backspace {
                                        if flags.contains(NSEventModifierFlags::Command) {
                                            fb.kill_to_start();
                                        } else if alt {
                                            fb.delete_word_back();
                                        } else {
                                            fb.backspace();
                                        }
                                        find_needs_scroll = true;
                                        dirty = true;
                                        continue;
                                    } else if key == Key::Delete {
                                        fb.delete_forward();
                                        find_needs_scroll = true;
                                        dirty = true;
                                        continue;
                                    } else if key == Key::ArrowLeft {
                                        if flags.contains(NSEventModifierFlags::Command) {
                                            fb.move_home();
                                        } else {
                                            fb.move_left();
                                        }
                                        dirty = true;
                                        continue;
                                    } else if key == Key::ArrowRight {
                                        if flags.contains(NSEventModifierFlags::Command) {
                                            fb.move_end();
                                        } else {
                                            fb.move_right();
                                        }
                                        dirty = true;
                                        continue;
                                    } else if key == Key::Home {
                                        fb.move_home();
                                        dirty = true;
                                        continue;
                                    } else if key == Key::End {
                                        fb.move_end();
                                        dirty = true;
                                        continue;
                                    } else if alt && !ctrl && !flags.contains(NSEventModifierFlags::Command) && (key == Key::KeyC || lower == "c") {
                                        fb.toggle_case();
                                        find_needs_scroll = true;
                                        dirty = true;
                                        continue;
                                    } else if flags.contains(NSEventModifierFlags::Command) && key == Key::KeyV {
                                        let pb = NSPasteboard::generalPasteboard();
                                        // SAFETY: valid static AppKit pasteboard type.
                                        let t = unsafe { NSPasteboardTypeString };
                                        if let Some(s) = pb.stringForType(t) {
                                            fb.insert_str(&s.to_string());
                                            find_needs_scroll = true;
                                            dirty = true;
                                        }
                                        continue;
                                    } else if !flags.contains(NSEventModifierFlags::Command) && !ctrl && !alt {
                                        let text = keys::text_of(&ev);
                                        if !text.is_empty() && !text.chars().all(|c| c.is_control()) {
                                            fb.insert_str(&text);
                                            find_needs_scroll = true;
                                            dirty = true;
                                            continue;
                                        }
                                    }
                                }
                            }

                            // 0b. `Cmd+Shift+P`: toggle Command Palette, and route keys into it when open.
                            if flags.contains(NSEventModifierFlags::Command) && shift && !ctrl && !alt && key == Key::KeyP {
                                command_palette = if command_palette.is_some() {
                                    None
                                } else {
                                    overlays.popover = None;
                                    Some(CommandPalette::open())
                                };
                                dirty = true;
                                continue;
                            }
                            if let Some(pal) = &mut command_palette {
                                if key == Key::Escape {
                                    command_palette = None;
                                } else if matches!(key, Key::Enter | Key::NumpadEnter) {
                                    if let Some(act) = pal.selected_action() {
                                        command_palette = None;
                                        run_palette_action(
                                            act,
                                            &mut wm,
                                            &tile_layout,
                                            &mut panes,
                                            &mut zoom_changed,
                                            &mut pty_sizes_dirty,
                                            &mut sidebar,
                                            now_s,
                                            &mut quit,
                                        );
                                    } else {
                                        command_palette = None;
                                    }
                                } else if key == Key::ArrowUp || (ctrl && key == Key::KeyP) {
                                    pal.move_up();
                                } else if key == Key::ArrowDown || (ctrl && key == Key::KeyN) {
                                    pal.move_down();
                                } else if key == Key::Backspace {
                                    pal.backspace();
                                } else if !flags.contains(NSEventModifierFlags::Command) && !ctrl && !alt {
                                    let text = keys::text_of(&ev);
                                    for ch in text.chars() {
                                        if !ch.is_control() {
                                            pal.push_char(ch);
                                        }
                                    }
                                }
                                dirty = true;
                                continue;
                            }

                            // Global tiling & workspace shortcuts (`Cmd+N`, `Cmd+T`, `Cmd+1..9`, `Cmd+D`,
                            // `Cmd+Shift+D`, `Cmd+W`, `Cmd+Opt+Arrow/HJKL`, `Cmd+[/]`, `Cmd+Shift+[/]`,
                            // `Cmd+Shift+Enter` zoom, `Cmd+Ctrl+Arrow` resize, `Ctrl+Tab` cycle tab).
                            if ctrl && !flags.contains(NSEventModifierFlags::Command) && key == Key::Tab {
                                let delta = if shift { -1 } else { 1 };
                                if wm.cycle_tab(delta).is_some() {
                                    overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                }
                                continue;
                            }

                            if flags.contains(NSEventModifierFlags::Command) {
                                // 1. `Cmd+N`: auto-tile a new pane internally along the focused pane's
                                //    longer axis (BSP spiral); `Cmd+Shift+N` spawns a separate OS window.
                                if key == Key::KeyN && !ctrl && !alt {
                                    let cwd = panes
                                        .get(&wm.focused_pane())
                                        .map(|p| p.cwd().to_owned())
                                        .unwrap_or_else(|| "/".to_owned());
                                    if shift {
                                        spawn_new_window(&cwd);
                                    } else {
                                        let new_pid = wm.split_focused(auto_split_axis(&tile_layout));
                                        panes.insert(new_pid, ShellApp::new_in(Some(&cwd)));
                                        overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                    }
                                    continue;
                                }
                                // 2. `Cmd+S`: toggle collapsible left workspace & fork-hierarchy sidebar.
                                if (key == Key::KeyS || lower == "s") && !ctrl && !alt && !shift {
                                    sidebar.toggle_dock(now_s);
                                    overlays.popover = None;
                                    pty_sizes_dirty = true;
                                    dirty = true;
                                    continue;
                                }
                                // 2b. `Cmd+T`: new workspace tab inheriting focused pane's cwd.
                                if key == Key::KeyT && !ctrl && !alt {
                                    let cwd = panes
                                        .get(&wm.focused_pane())
                                        .map(|p| p.cwd().to_owned())
                                        .unwrap_or_else(|| "/".to_owned());
                                    let (_, new_pid) = wm.new_tab();
                                    panes.insert(new_pid, ShellApp::new_in(Some(&cwd)));
                                    overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                    continue;
                                }
                                // 3. `Cmd+1..9`: switch directly to workspace tab # (9 = last tab).
                                let unmodified_slot = digit_slot(key).filter(|_| !ctrl && !alt && !shift);
                                if let Some(slot) = unmodified_slot {
                                    if wm.select_tab_slot(slot).is_some() {
                                        overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                    }
                                    continue;
                                }
                                // 4. `Cmd+D` (vertical side-by-side) / `Cmd+Shift+D` (horizontal top/bottom).
                                if key == Key::KeyD && !ctrl && !alt {
                                    let axis = if shift {
                                        SplitAxis::Horizontal
                                    } else {
                                        SplitAxis::Vertical
                                    };
                                    let cwd = panes
                                        .get(&wm.focused_pane())
                                        .map(|p| p.cwd().to_owned())
                                        .unwrap_or_else(|| "/".to_owned());
                                    let new_pid = wm.split_focused(axis);
                                    panes.insert(new_pid, ShellApp::new_in(Some(&cwd)));
                                    overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                    continue;
                                }
                                // 5. `Cmd+W`: close focused pane -> collapse split -> close tab -> quit if last.
                                if key == Key::KeyW && !ctrl && !alt {
                                    match wm.close_focused() {
                                        CloseOutcome::PaneClosed { closed, .. } => {
                                            if let Some(mut p) = panes.remove(&closed) {
                                                if let Some(ap) = p.active_pty.take() {
                                                    ap.pty.hangup();
                                                }
                                            }
                                            overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                        }
                                        CloseOutcome::TabClosed { closed_panes, .. } => {
                                            for pid in closed_panes {
                                                if let Some(mut p) = panes.remove(&pid) {
                                                    if let Some(ap) = p.active_pty.take() {
                                                        ap.pty.hangup();
                                                    }
                                                }
                                            }
                                            overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                        }
                                        CloseOutcome::LastPaneInLastTab => {
                                            quit = true;
                                        }
                                        CloseOutcome::NotFound => {
                                            eprintln!(
                                                "blaze-shell: Cmd+W: the focused pane is not in the active workspace; nothing closed"
                                            );
                                        }
                                    }
                                    continue;
                                }
                                // 6. `Cmd+Shift+Enter`: zoom / unzoom focused pane.
                                if shift && !ctrl && !alt && matches!(key, Key::Enter | Key::NumpadEnter) {
                                    if wm.toggle_zoom() {
                                        overlays.popover = None;
                                        overlays.selection = None;
                                        pty_sizes_dirty = true;
                                        dirty = true;
                                    }
                                    continue;
                                }
                                // 7. `Cmd+Opt+Arrow` or `Cmd+Opt+H/J/K/L`: spatial directional pane focus.
                                if alt && !ctrl {
                                    if let Some(d) = focus_direction(key) {
                                        let area = chrome.content(ui_coord(size.width), ui_coord(size.height));
                                        if wm.focus_direction(d, area.into(), TILE_GAP).is_some() {
                                            overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                        }
                                        continue;
                                    }
                                }
                                // 8. `Cmd+Ctrl+Arrow` (resize split) & `Cmd+Ctrl+=` (equalize splits).
                                if ctrl && !alt {
                                    if let Some(d) = focus_direction(key) {
                                        if wm.nudge_focused_split(d, 0.05) {
                                            pty_sizes_dirty = true;
                                            dirty = true;
                                        }
                                        continue;
                                    }
                                    if key == Key::Equal {
                                        wm.equalize_splits();
                                        pty_sizes_dirty = true;
                                        dirty = true;
                                        continue;
                                    }
                                }
                                // 9. `Cmd+Shift+[` / `Cmd+Shift+]` (cycle tabs) & `Cmd+[` / `Cmd+]` (cycle panes).
                                if !ctrl && !alt && matches!(key, Key::BracketLeft | Key::BracketRight) {
                                    let delta = if key == Key::BracketLeft { -1 } else { 1 };
                                    let changed = if shift {
                                        wm.cycle_tab(delta).is_some()
                                    } else {
                                        wm.cycle_pane(delta).is_some()
                                    };
                                    if changed {
                                        overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                    }
                                    continue;
                                }
                                // 10. `Cmd+Shift+E`: equalize splits cleanly.
                                if shift && !ctrl && !alt && key == Key::KeyE {
                                    wm.equalize_splits();
                                    pty_sizes_dirty = true;
                                    dirty = true;
                                    continue;
                                }

                                // Font zoom (`Cmd+=`/`Cmd++`, `Cmd+-`, `Cmd+0`) ALWAYS zooms text size
                                // (including inside an inline alternate-screen PTY and in split tabs).
                                // Optional box/pane resize lives on `Cmd+Opt+=`/`-`/`0`.
                                let resize_dir: Option<i8> = if matches!(lower.as_str(), "=" | "+")
                                    || matches!(key, Key::Equal | Key::NumpadAdd)
                                {
                                    Some(1)
                                } else if lower == "-" || matches!(key, Key::Minus | Key::NumpadSubtract) {
                                    Some(-1)
                                } else if lower == "0" || matches!(key, Key::Digit0 | Key::Numpad0) {
                                    Some(0)
                                } else {
                                    None
                                };
                                if let Some(dir) = resize_dir {
                                    let focused_pid = wm.focused_pane();
                                    let inline_pty_resize = alt
                                        && panes.get(&focused_pid).is_some_and(|p| {
                                            p.active_pty.is_some() && !p.pty_fullscreen && p.pty_focused
                                        });
                                    let split_pane_resize = alt
                                        && wm.active_tab().root.leaf_count() > 1
                                        && !wm.active_tab().zoomed;

                                    if inline_pty_resize {
                                        if let Some(pane) = panes.get_mut(&focused_pid) {
                                            let pane_rect: HitRect = tile_layout
                                                .panes
                                                .iter()
                                                .find(|pl| pl.pane == focused_pid)
                                                .map(|pl| pl.rect.into())
                                                .unwrap_or_else(|| {
                                                    HitRect::new(
                                                        0.0,
                                                        TOP_BAR_H,
                                                        ui_coord(size.width),
                                                        ui_coord(size.height),
                                                    )
                                                });
                                            let (_, raw_rows) = grid_for_rect(pane_rect, fonts.metrics(pane.font_points), scale);
                                            let max_inline = raw_rows.saturating_sub(3).max(12);
                                            let default_rows =
                                                (raw_rows.saturating_mul(65) / 100).max(12).min(max_inline);
                                            let cur = pane.pty_inline_rows_override.unwrap_or(default_rows);
                                            pane.pty_inline_rows_override = match dir {
                                                1 => Some(cur.saturating_add(5).min(max_inline)),
                                                -1 => Some(cur.saturating_sub(5).max(8)),
                                                _ => None,
                                            };
                                            pty_sizes_dirty = true;
                                            dirty = true;
                                        }
                                    } else if split_pane_resize {
                                        match dir {
                                            1 => {
                                                wm.resize_focused_pane(0.06);
                                            }
                                            -1 => {
                                                wm.resize_focused_pane(-0.06);
                                            }
                                            _ => {
                                                wm.equalize_splits();
                                            }
                                        }
                                        pty_sizes_dirty = true;
                                        dirty = true;
                                    } else {
                                        // Zoom only the focused pane's text.
                                        let Some(pane) = panes.get_mut(&wm.focused_pane()) else { continue };
                                        pane.font_points = zoomed_font_points(pane.font_points, dir);
                                        zoom_changed = true;
                                        dirty = true;
                                    }
                                    continue;
                                }
                                if lower == "q" {
                                    quit = true;
                                    continue;
                                }
                            }

                            let Some(shell) = panes.get_mut(&wm.focused_pane()) else { continue };

                            // Per-pane macOS Command shortcuts (`Cmd+Escape`, `Cmd+K/B/A/C/X/V/Z` & line navigation).
                            if flags.contains(NSEventModifierFlags::Command) {
                                // `Cmd+Escape`: pop keyboard focus out of an inline PTY into the shell composer.
                                if !ctrl
                                    && !alt
                                    && !shift
                                    && key == Key::Escape
                                    && shell.active_pty.is_some()
                                    && !shell.pty_fullscreen
                                    && shell.pty_focused
                                {
                                    shell.set_pty_focus(false);
                                    dirty = true;
                                    continue;
                                }
                                // Navigation & editing inside the composer when no PTY accepts input.
                                if !shell.pty_accepts_input() {
                                    match key {
                                        Key::ArrowLeft => {
                                            shell.editor.move_home(shift);
                                            shell.refresh_editor_assist(false);
                                            dirty = true;
                                            continue;
                                        }
                                        Key::ArrowRight => {
                                            shell.editor.move_end(shift);
                                            shell.refresh_editor_assist(false);
                                            dirty = true;
                                            continue;
                                        }
                                        Key::Backspace => {
                                            shell.editor.kill_to_line_start();
                                            popup_engaged = false;
                                            shell.refresh_editor_assist(false);
                                            dirty = true;
                                            continue;
                                        }
                                        non_shortcut_keys!() | Key::BracketLeft | Key::KeyA
                                        | Key::KeyB | Key::KeyC | Key::KeyE | Key::KeyF | Key::KeyK
                                        | Key::KeyL | Key::KeyN | Key::KeyP | Key::KeyR | Key::KeyU
                                        | Key::KeyW | Key::Enter | Key::Space | Key::Tab | Key::Delete
                                        | Key::End | Key::Home | Key::PageDown | Key::PageUp
                                        | Key::ArrowDown | Key::ArrowUp | Key::NumpadEnter
                                        | Key::Escape => {}
                                    }
                                } else if let Some(ap) = &shell.active_pty {
                                    // Standard macOS terminal Command line-editing shortcuts inside PTYs
                                    // (Claude Code, zsh, vim, etc.): Cmd+Backspace -> Ctrl+U,
                                    // Cmd+Left -> Ctrl+A, Cmd+Right -> Ctrl+E.
                                    match key {
                                        Key::Backspace => {
                                            ap.pty.write_all(b"\x15");
                                            continue;
                                        }
                                        Key::ArrowLeft => {
                                            ap.pty.write_all(b"\x01");
                                            continue;
                                        }
                                        Key::ArrowRight => {
                                            ap.pty.write_all(b"\x05");
                                            continue;
                                        }
                                        non_shortcut_keys!() | Key::BracketLeft | Key::KeyA
                                        | Key::KeyB | Key::KeyC | Key::KeyE | Key::KeyF | Key::KeyK
                                        | Key::KeyL | Key::KeyN | Key::KeyP | Key::KeyR | Key::KeyU
                                        | Key::KeyW | Key::Enter | Key::Space | Key::Tab | Key::Delete
                                        | Key::End | Key::Home | Key::PageDown | Key::PageUp
                                        | Key::ArrowDown | Key::ArrowUp | Key::NumpadEnter
                                        | Key::Escape => {}
                                    }
                                }

                                match lower.as_str() {
                                    "k" if !shell.pty_fullscreen => {
                                        shell.store.clear_active_branch();
                                        shell.scroll_y = 0.0;
                                        shell.auto_scroll_bottom = true;
                                        overlays.selection = None;
                                        dirty = true;
                                        continue;
                                    }
                                    "b" if !shell.pty_accepts_input() => {
                                        shell.fork_branch();
                                        dirty = true;
                                        continue;
                                    }
                                    "z" if !shell.pty_accepts_input() => {
                                        if shift {
                                            shell.editor.redo();
                                        } else {
                                            shell.editor.undo();
                                        }
                                        popup_engaged = false;
                                        shell.refresh_editor_assist(false);
                                        dirty = true;
                                        continue;
                                    }
                                    "a" if !shell.pty_accepts_input() => {
                                        overlays.selection = None;
                                        shell.editor.select_all();
                                        dirty = true;
                                        continue;
                                    }
                                    "x" if !shell.pty_accepts_input() => {
                                        if let Some(cut) = shell.editor.cut_selection() {
                                            copy_to_pasteboard(&cut);
                                            popup_engaged = false;
                                            shell.refresh_editor_assist(false);
                                            dirty = true;
                                        }
                                        continue;
                                    }
                                    "c" => {
                                        // Copy selected output/scrollback text first, else composer selection, else full line!
                                        if let Some(doc_sel) = overlays.selection {
                                            let screen_sel = offset_selection(doc_sel, 0.0, -shell.scroll_y);
                                            let (_, selected) = compute_text_selection(
                                                &composite_scene.text_runs,
                                                fonts.cell_metrics(shell.font_points),
                                                screen_sel,
                                                TOP_BAR_H,
                                            );
                                            if !selected.is_empty() {
                                                copy_to_pasteboard(&selected);
                                                continue;
                                            }
                                        }
                                        if !shell.pty_accepts_input() {
                                            let copy_text = shell
                                                .editor
                                                .selected_text()
                                                .map(str::to_owned)
                                                .unwrap_or_else(|| shell.editor.text.clone());
                                            copy_to_pasteboard(&copy_text);
                                        }
                                        continue;
                                    }
                                    "v" => {
                                        let pb = NSPasteboard::generalPasteboard();
                                        // SAFETY: valid static AppKit pasteboard type.
                                        let t = unsafe { NSPasteboardTypeString };
                                        if let Some(s) = pb.stringForType(t) {
                                            let pasted = s.to_string();
                                            if let Some(ap) = shell.active_pty.as_ref().filter(|_| shell.pty_accepts_input()) {
                                                if let Some(BlockBody::Terminal { term, .. }) =
                                                    shell.store.block(ap.block_id).map(|blk| &blk.body)
                                                {
                                                    let mut data = pasted.into_bytes();
                                                    let p = blaze_vt::input::paste::encode(
                                                        &mut data,
                                                        term.paste_opts(),
                                                    );
                                                    let mut out = Vec::new();
                                                    out.extend_from_slice(p.prefix);
                                                    out.extend_from_slice(p.data);
                                                    out.extend_from_slice(p.suffix);
                                                    ap.pty.write_all(&out);
                                                }
                                            } else {
                                                shell.editor.insert_str(&pasted);
                                                popup_engaged = false;
                                                shell.refresh_editor_assist(false);
                                                dirty = true;
                                            }
                                        }
                                        continue;
                                    }
                                    _ => {
                                        // Forward unhandled `Cmd+*` shortcuts (e.g. `Cmd+\``,
                                        // `Cmd+Ctrl+Space`, menu/window manager keys) to AppKit
                                        // instead of swallowing them or leaking stray characters
                                        // into the composer, Yazi, or PTY.
                                        app.sendEvent(&ev);
                                        continue;
                                    }
                                }
                            }

                            // 0a-sysmon. Native Activity & GPU Monitor (`top` / `btop` / `sysmon`) keyboard handling.
                            if let Some(sid) = shell.active_sysmon {
                                let vis_rows = if shell.sysmon_fullscreen {
                                    blaze_shell::sysmon_view::visible_rows_for_height(
                                        Some((ui_coord(size.height) - TOP_BAR_H - 12.0).max(200.0)),
                                        true,
                                        false,
                                    )
                                } else {
                                    blaze_shell::sysmon_view::INLINE_VISIBLE_ROWS
                                };
                                let mut close_sysmon = false;
                                if let Some(BlockBody::SysMon(sm)) = shell.store.block_mut(sid)
                                    .filter(|blk| blk.is_pinned_live())
                                    .map(|blk| &mut blk.body)
                                {
                                    let handled = if sm.confirm_kill.is_some() {
                                        match key {
                                            Key::Escape => {
                                                sm.cancel_kill();
                                                true
                                            }
                                            Key::Enter | Key::NumpadEnter => {
                                                sm.confirm_kill_selected(false);
                                                true
                                            }
                                            non_shortcut_keys!() | Key::BracketLeft | Key::KeyA
                                            | Key::KeyB | Key::KeyC | Key::KeyE | Key::KeyF | Key::KeyK
                                            | Key::KeyL | Key::KeyN | Key::KeyP | Key::KeyR | Key::KeyU
                                            | Key::KeyW | Key::Backspace | Key::Space | Key::Tab
                                            | Key::Delete | Key::End | Key::Home | Key::PageDown
                                            | Key::PageUp | Key::ArrowDown | Key::ArrowLeft
                                            | Key::ArrowRight | Key::ArrowUp => {
                                                let txt = keys::text_of(&ev);
                                                if txt == "y" || txt == "Y" {
                                                    sm.confirm_kill_selected(false);
                                                } else if txt == "K" {
                                                    sm.confirm_kill_selected(true);
                                                } else {
                                                    sm.cancel_kill();
                                                }
                                                true
                                            }
                                        }
                                    } else if sm.filter_focused {
                                        match key {
                                            Key::Escape => {
                                                sm.filter_focused = false;
                                                sm.clear_filter();
                                                true
                                            }
                                            Key::Enter | Key::NumpadEnter => {
                                                sm.filter_focused = false;
                                                true
                                            }
                                            Key::Backspace => {
                                                if flags.contains(NSEventModifierFlags::Command) {
                                                    sm.clear_filter();
                                                } else {
                                                    sm.pop_filter_char();
                                                }
                                                true
                                            }
                                            Key::ArrowUp => {
                                                sm.move_selection(-1, vis_rows);
                                                true
                                            }
                                            Key::ArrowDown => {
                                                sm.move_selection(1, vis_rows);
                                                true
                                            }
                                            non_shortcut_keys!() | Key::BracketLeft | Key::KeyA
                                            | Key::KeyB | Key::KeyC | Key::KeyE | Key::KeyF | Key::KeyK
                                            | Key::KeyL | Key::KeyN | Key::KeyP | Key::KeyR | Key::KeyU
                                            | Key::KeyW | Key::Space | Key::Tab | Key::Delete
                                            | Key::End | Key::Home | Key::PageDown | Key::PageUp
                                            | Key::ArrowLeft | Key::ArrowRight if !flags.contains(NSEventModifierFlags::Command)
                                                && !ctrl
                                                && !alt =>
                                            {
                                                let txt = keys::text_of(&ev);
                                                let mut any = false;
                                                for ch in txt.chars() {
                                                    if !ch.is_control() {
                                                        sm.push_filter_char(ch);
                                                        any = true;
                                                    }
                                                }
                                                any
                                            }
                                            non_shortcut_keys!() | Key::BracketLeft | Key::KeyA
                                            | Key::KeyB | Key::KeyC | Key::KeyE | Key::KeyF | Key::KeyK
                                            | Key::KeyL | Key::KeyN | Key::KeyP | Key::KeyR | Key::KeyU
                                            | Key::KeyW | Key::Space | Key::Tab | Key::Delete
                                            | Key::End | Key::Home | Key::PageDown | Key::PageUp
                                            | Key::ArrowLeft | Key::ArrowRight => false,
                                        }
                                    } else if !flags.contains(NSEventModifierFlags::Command) && !alt {
                                        let txt = keys::text_of(&ev);
                                        match key {
                                            Key::Escape => {
                                                if !sm.filter_input.is_empty() {
                                                    sm.clear_filter();
                                                } else {
                                                    sm.running = false;
                                                    close_sysmon = true;
                                                }
                                                true
                                            }
                                            Key::ArrowUp => {
                                                sm.move_selection(-1, vis_rows);
                                                true
                                            }
                                            Key::ArrowDown => {
                                                sm.move_selection(1, vis_rows);
                                                true
                                            }
                                            Key::ArrowLeft => {
                                                sm.collapse_or_parent(vis_rows);
                                                true
                                            }
                                            Key::ArrowRight => {
                                                sm.expand_or_child(vis_rows);
                                                true
                                            }
                                            Key::PageUp => {
                                                sm.move_selection(-(isize::try_from(vis_rows).unwrap_or(isize::MAX)), vis_rows);
                                                true
                                            }
                                            Key::PageDown => {
                                                sm.move_selection(isize::try_from(vis_rows).unwrap_or(isize::MAX), vis_rows);
                                                true
                                            }
                                            Key::Space | Key::Enter | Key::NumpadEnter => {
                                                sm.toggle_selected_collapse();
                                                true
                                            }
                                            Key::KeyC if ctrl => {
                                                sm.running = false;
                                                close_sysmon = true;
                                                true
                                            }
                                            non_shortcut_keys!() | Key::KeyC | Key::BracketLeft | Key::KeyA
                                            | Key::KeyB | Key::KeyE | Key::KeyF | Key::KeyK | Key::KeyL
                                            | Key::KeyN | Key::KeyP | Key::KeyR | Key::KeyU | Key::KeyW
                                            | Key::Backspace | Key::Tab | Key::Delete | Key::End
                                            | Key::Home if !ctrl => match txt.as_str() {
                                                "q" => {
                                                    sm.running = false;
                                                    close_sysmon = true;
                                                    true
                                                }
                                                "j" => {
                                                    sm.move_selection(1, vis_rows);
                                                    true
                                                }
                                                "k" => {
                                                    sm.move_selection(-1, vis_rows);
                                                    true
                                                }
                                                "h" => {
                                                    sm.collapse_or_parent(vis_rows);
                                                    true
                                                }
                                                "l" => {
                                                    sm.expand_or_child(vis_rows);
                                                    true
                                                }
                                                "t" => {
                                                    sm.engine.toggle_tree_mode();
                                                    sm.clamp_selection(vis_rows);
                                                    true
                                                }
                                                "c" => {
                                                    sm.cumulative = !sm.cumulative;
                                                    true
                                                }
                                                "p" => {
                                                    sm.engine.toggle_pause();
                                                    true
                                                }
                                                "/" => {
                                                    sm.filter_focused = true;
                                                    true
                                                }
                                                "1" => {
                                                    sm.engine.set_sort(blaze_sysmon::SortColumn::Cpu);
                                                    sm.clamp_selection(vis_rows);
                                                    true
                                                }
                                                "2" => {
                                                    sm.engine.set_sort(blaze_sysmon::SortColumn::Gpu);
                                                    sm.clamp_selection(vis_rows);
                                                    true
                                                }
                                                "3" => {
                                                    sm.engine.set_sort(blaze_sysmon::SortColumn::Mem);
                                                    sm.clamp_selection(vis_rows);
                                                    true
                                                }
                                                "4" => {
                                                    sm.engine.set_sort(blaze_sysmon::SortColumn::Pid);
                                                    sm.clamp_selection(vis_rows);
                                                    true
                                                }
                                                "5" => {
                                                    sm.engine.set_sort(blaze_sysmon::SortColumn::Name);
                                                    sm.clamp_selection(vis_rows);
                                                    true
                                                }
                                                "x" | "K" => {
                                                    sm.begin_kill_selected();
                                                    true
                                                }
                                                _ => false,
                                            },
                                            non_shortcut_keys!() | Key::KeyC | Key::BracketLeft | Key::KeyA
                                            | Key::KeyB | Key::KeyE | Key::KeyF | Key::KeyK | Key::KeyL
                                            | Key::KeyN | Key::KeyP | Key::KeyR | Key::KeyU | Key::KeyW
                                            | Key::Backspace | Key::Tab | Key::Delete | Key::End
                                            | Key::Home => false,
                                        }
                                    } else {
                                        false
                                    };
                                    if close_sysmon {
                                        shell.active_sysmon = None;
                                        shell.sysmon_fullscreen = false;
                                    }
                                    if handled {
                                        dirty = true;
                                        continue;
                                    }
                                }
                            }

                            // 0a. Native `y` (Yazi 3-column file manager) keyboard handling.
                            if let Some(yazi) = &mut shell.yazi {
                                let text = keys::text_of(&ev);
                                let kname = match key {
                                    Key::Escape => "Escape",
                                    Key::Enter | Key::NumpadEnter => "Enter",
                                    Key::Backspace => "Backspace",
                                    Key::ArrowUp => "Up",
                                    Key::ArrowDown => "Down",
                                    Key::ArrowLeft => "Left",
                                    Key::ArrowRight => "Right",
                                    non_shortcut_keys!() | Key::BracketLeft | Key::KeyA | Key::KeyB
                                    | Key::KeyC | Key::KeyE | Key::KeyF | Key::KeyK | Key::KeyL
                                    | Key::KeyN | Key::KeyP | Key::KeyR | Key::KeyU | Key::KeyW
                                    | Key::Space | Key::Tab | Key::Delete | Key::End | Key::Home
                                    | Key::PageDown | Key::PageUp => "",
                                };
                                let ch = if !ctrl && !alt { text.chars().next() } else { None };
                                let act = yazi.handle_key(kname, ch);
                                match act {
                                    YaziAction::Continue => {}
                                    YaziAction::ExitCancel => {
                                        shell.yazi = None;
                                    }
                                    YaziAction::ExitAndCd(dir) => {
                                        shell.yazi = None;
                                        let dir_s = dir.to_string_lossy().into_owned();
                                        if dir_s != shell.prompt.cwd {
                                            let cmd = format!("cd {}", local_path_literal(&dir_s));
                                            let (cols, rows) = grid_for(size, fonts.metrics(shell.font_points), scale);
                                            let cpx = cell_px_of(fonts.metrics(shell.font_points));
                                            shell.submit_command(&cmd, cols, rows, cpx, false);
                                        }
                                    }
                                    YaziAction::InsertPath(p) => {
                                        shell.yazi = None;
                                        shell.editor.enter_vim_insert();
                                        shell.editor.insert_dropped_token(&p);
                                        shell.refresh_editor_assist(false);
                                    }
                                }
                                dirty = true;
                                continue;
                            }

                            // 0b. Native `agent` multi-server interactive fleet hub keyboard handling.
                            if let Some(hub) = &mut shell.agent_hub {
                                let text = keys::text_of(&ev);
                                let kname = match key {
                                    Key::Escape => "Escape",
                                    Key::Enter | Key::NumpadEnter => "Enter",
                                    Key::Backspace => "Backspace",
                                    Key::ArrowUp => "Up",
                                    Key::ArrowDown => "Down",
                                    Key::PageUp => "PageUp",
                                    Key::PageDown => "PageDown",
                                    non_shortcut_keys!() | Key::BracketLeft | Key::KeyA | Key::KeyB
                                    | Key::KeyC | Key::KeyE | Key::KeyF | Key::KeyK | Key::KeyL
                                    | Key::KeyN | Key::KeyP | Key::KeyR | Key::KeyU | Key::KeyW
                                    | Key::Space | Key::Tab | Key::Delete | Key::End | Key::Home
                                    | Key::ArrowLeft | Key::ArrowRight => "",
                                };
                                let ch = if !ctrl && !alt { text.chars().next() } else { None };
                                match hub.handle_key(kname, ch) {
                                    AgentHubAction::Continue => {}
                                    AgentHubAction::Exit => {
                                        shell.agent_hub = None;
                                    }
                                    AgentHubAction::EnterAgent {
                                        host,
                                        is_remote,
                                        cwd,
                                        prompt,
                                        ..
                                    } => {
                                        shell.agent_hub = None;
                                        let (cols, rows) = grid_for(size, fonts.metrics(shell.font_points), scale);
                                        let cpx = cell_px_of(fonts.metrics(shell.font_points));
                                        shell.launch_agent_session(
                                            &host, is_remote, &cwd, prompt, cols, rows, cpx,
                                        );
                                    }
                                }
                                dirty = true;
                                continue;
                            }

                            // 0c. Vim Scrollback / Output Navigation Mode (`h`/`j`/`k`/`l`, `v`/`V`, `y` over outputs!).
                            if let Some(mut nav) = overlays.nav {
                                let text = keys::text_of(&ev);
                                let m = fonts.cell_metrics(shell.font_points);
                                let vlines = extract_visual_lines(
                                    &composite_scene.text_runs,
                                    m,
                                    TOP_BAR_H,
                                    ui_coord(size.height),
                                );
                                nav.line = nav.line.min(vlines.len().saturating_sub(1));
                                let Some(line) = vlines.get(nav.line) else {
                                    overlays.nav = None;
                                    dirty = true;
                                    continue;
                                };
                                let row = &line.chars;
                                let max_col = row.len().saturating_sub(1);
                                nav.col = nav.col.min(max_col);
                                let ch = if !ctrl && !alt { text.chars().next() } else { None };

                                if nav.pending_g {
                                    nav.pending_g = false;
                                    if ch == Some('g') {
                                        nav.line = 0;
                                        nav.col = 0;
                                        overlays.nav = Some(nav);
                                        dirty = true;
                                        continue;
                                    }
                                }

                                let mut keep = true;
                                match (key, ch) {
                                    (Key::Escape, _) => {
                                        if nav.visual.is_some() {
                                            nav.visual = None;
                                        } else {
                                            keep = false;
                                        }
                                    }
                                    (_, Some('i' | 'a' | 'q')) => {
                                        keep = false;
                                        if ch != Some('q') {
                                            shell.editor.enter_vim_insert();
                                        }
                                    }
                                    (Key::ArrowLeft, _) | (_, Some('h')) => {
                                        nav.col = nav.col.saturating_sub(1);
                                    }
                                    (Key::ArrowRight, _) | (_, Some('l')) => {
                                        nav.col = (nav.col + 1).min(max_col);
                                    }
                                    (Key::ArrowUp, _) | (_, Some('k')) => {
                                        if nav.line > 0 {
                                            nav.line -= 1;
                                        } else if shell.scroll_y > 0.0 {
                                            shell.scroll_y = (shell.scroll_y - m.ch * 3.0).max(0.0);
                                            shell.auto_scroll_bottom = false;
                                        }
                                    }
                                    (Key::ArrowDown, _) | (_, Some('j')) => {
                                        if nav.line + 1 < vlines.len() {
                                            nav.line += 1;
                                        } else if nav.visual.is_none() {
                                            // Pressing `j` past the bottom line returns smoothly to the prompt!
                                            keep = false;
                                        }
                                    }
                                    (_, Some('0')) => nav.col = 0,
                                    (_, Some('$')) => nav.col = max_col,
                                    (_, Some('g')) => nav.pending_g = true,
                                    (_, Some('G')) => nav.line = vlines.len() - 1,
                                    (_, Some('w')) => {
                                        let mut c = nav.col;
                                        while row.get(c).is_some_and(|cell| !cell.1.is_whitespace()) {
                                            c += 1;
                                        }
                                        while row.get(c).is_some_and(|cell| cell.1.is_whitespace()) {
                                            c += 1;
                                        }
                                        nav.col = c.min(max_col);
                                    }
                                    (_, Some('b')) => {
                                        let mut c = nav.col.saturating_sub(1);
                                        while c > 0 && row.get(c).is_some_and(|cell| cell.1.is_whitespace()) {
                                            c -= 1;
                                        }
                                        while c > 0 && row.get(c - 1).is_some_and(|cell| !cell.1.is_whitespace()) {
                                            c -= 1;
                                        }
                                        nav.col = c;
                                    }
                                    (_, Some('v')) => {
                                        nav.visual = match nav.visual {
                                            Some((_, _, OutputVisualMode::Char)) => None,
                                            None | Some((_, _, OutputVisualMode::Line)) => {
                                                Some((nav.line, nav.col, OutputVisualMode::Char))
                                            }
                                        };
                                    }
                                    (_, Some('V')) => {
                                        nav.visual = match nav.visual {
                                            Some((_, _, OutputVisualMode::Line)) => None,
                                            None | Some((_, _, OutputVisualMode::Char)) => {
                                                Some((nav.line, nav.col, OutputVisualMode::Line))
                                            }
                                        };
                                    }
                                    (_, Some('y')) | (Key::Enter, _) => {
                                        let (_, _, yanked) = output_nav_geometry(&vlines, m, nav);
                                        if !yanked.is_empty() {
                                            copy_to_pasteboard(&yanked);
                                        }
                                        nav.visual = None;
                                        keep = false;
                                    }
                                    (
                                        non_shortcut_keys!() | Key::BracketLeft | Key::KeyA
                                        | Key::KeyB | Key::KeyC | Key::KeyE | Key::KeyF | Key::KeyK
                                        | Key::KeyL | Key::KeyN | Key::KeyP | Key::KeyR | Key::KeyU
                                        | Key::KeyW | Key::Backspace | Key::Space | Key::Tab
                                        | Key::Delete | Key::End | Key::Home | Key::PageDown
                                        | Key::PageUp | Key::NumpadEnter,
                                        Some(_) | None,
                                    ) => {}
                                }
                                overlays.nav = if keep { Some(nav) } else { None };
                                dirty = true;
                                continue;
                            }

                            // Forward directly to live PTY when an interactive external command is focused.
                            if let Some(ap) = shell.active_pty.as_ref().filter(|_| shell.pty_accepts_input()) {
                                if let Some(BlockBody::Terminal { term, .. }) =
                                    shell.store.block(ap.block_id).map(|blk| &blk.body)
                                {
                                    let text = keys::text_of(&ev);
                                    let kev = keys::event(&ev, &text);
                                    let eo = term.input_opts(Platform::MacOs, OptionAsAlt::False);
                                    if let Ok(bytes) =
                                        blaze_vt::input::key::encode(&kev, &eo, &mut keybuf)
                                    {
                                        ap.pty.write_all(bytes);
                                    }
                                }
                                dirty = true;
                                continue;
                            }

                            // Interactive shell editor key handling.
                            overlays.selection = None;
                            if overlays.popover.is_some() {
                                overlays.popover = None;
                                if key == Key::Escape {
                                    dirty = true;
                                    continue;
                                }
                            }
                            let text = keys::text_of(&ev);

                            if shell.editor.reverse_search.is_some() {
                                // Atuin-class `Ctrl+R` fuzzy history palette.
                                if ctrl && key == Key::KeyR {
                                    shell.editor.reverse_search_cycle_scope();
                                } else if key == Key::Escape || (ctrl && key == Key::KeyC) {
                                    shell.editor.cancel_reverse_search();
                                } else if key == Key::ArrowUp || (ctrl && key == Key::KeyP) {
                                    shell.editor.reverse_search_up();
                                } else if key == Key::ArrowDown || (ctrl && key == Key::KeyN) {
                                    shell.editor.reverse_search_down();
                                } else if key == Key::Tab
                                    || key == Key::ArrowRight
                                    || (ctrl && key == Key::KeyF)
                                {
                                    shell.editor.accept_reverse_search();
                                    popup_engaged = false;
                                    shell.refresh_editor_assist(false);
                                } else if key == Key::Enter || key == Key::NumpadEnter {
                                    if shell.editor.accept_reverse_search() {
                                        let cmd = shell.editor.take_submitted();
                                        popup_engaged = false;
                                        let (cols, rows) = grid_for(size, fonts.metrics(shell.font_points), scale);
                                        let cpx = cell_px_of(fonts.metrics(shell.font_points));
                                        shell.submit_command(&cmd, cols, rows, cpx, true);
                                    }
                                } else if let Some(offset) = digit_slot(key).filter(|_| alt) {
                                    let target = shell
                                        .editor
                                        .reverse_search
                                        .as_ref()
                                        .map(|rs| rs.selected + offset);
                                    if let Some(cmd) = target.and_then(|idx| shell.editor.take_reverse_search_index(idx)) {
                                        shell.editor.set_text(cmd);
                                        shell.editor.enter_vim_insert();
                                        popup_engaged = false;
                                        shell.refresh_editor_assist(false);
                                    }
                                } else if key == Key::Backspace {
                                    shell.editor.reverse_search_backspace();
                                } else if !ctrl && !alt && !text.is_empty() {
                                    for ch in text.chars() {
                                        if !ch.is_control() {
                                            shell.editor.reverse_search_push(ch);
                                        }
                                    }
                                }
                            } else if shell.editor.vim_mode() != VimMode::Insert {
                                // `blaze-vim` sans-IO Normal / Visual / VisualLine modal editing
                                // (with shell-aware `i|`/`a|`, `i/`/`a/`, `i,`/`a,` text objects).
                                // Pressing `k` / `Up` on line 0 of the prompt (or `Ctrl+G`) smoothly
                                // enters Scrollback Output Navigation (`h`/`j`/`k`/`l`, `v`/`V`, `y`)!
                                let (cline, _) = shell.editor.cursor_line_col();
                                if ctrl && key == Key::KeyL {
                                    shell.store.clear_active_branch();
                                    shell.scroll_y = 0.0;
                                    overlays.selection = None;
                                } else if shell.editor.vim_mode() == VimMode::Normal
                                    && cline == 0
                                    && ((key == Key::ArrowUp && !ctrl && !alt)
                                        || (!ctrl && !alt && text == "k")
                                        || (ctrl && key == Key::KeyG))
                                {
                                    let m = fonts.cell_metrics(shell.font_points);
                                    let max_y = (composite_scene.input_top_y - 2.0).max(TOP_BAR_H);
                                    let vlines = extract_visual_lines(
                                        &composite_scene.text_runs,
                                        m,
                                        TOP_BAR_H,
                                        max_y,
                                    );
                                    if !vlines.is_empty() {
                                        overlays.nav = Some(OutputNav {
                                            line: vlines.len() - 1,
                                            col: 0,
                                            visual: None,
                                            pending_g: false,
                                        });
                                    }
                                } else if ctrl && key == Key::KeyP {
                                    shell.editor.move_up();
                                } else if ctrl && key == Key::KeyN {
                                    shell.editor.move_down();
                                } else if ctrl && key == Key::KeyC {
                                    if shell.editor.text.is_empty() && shell.cancel_newest_running() {
                                        // At an empty prompt Ctrl-C cancelled the running command.
                                    } else if shell.editor.vim_mode() == VimMode::Normal {
                                        shell.editor.clear_line();
                                        shell.editor.enter_vim_insert();
                                    } else {
                                        shell.editor.feed_vim_key(VimKeyEvent::key(VimKeyCode::Escape));
                                    }
                                } else if let Some(vev) = to_vim_key(key, &text, ctrl, alt, shift) {
                                    match shell.editor.feed_vim_key(vev) {
                                        VimOutcome::NormalEnter => {
                                            shell.editor.try_expand_abbreviation();
                                            let cmd = shell.editor.take_submitted();
                                            popup_engaged = false;
                                            let (cols, rows) = grid_for(size, fonts.metrics(shell.font_points), scale);
                                            let cpx = cell_px_of(fonts.metrics(shell.font_points));
                                            shell.submit_command(&cmd, cols, rows, cpx, true);
                                        }
                                        VimOutcome::Handled { mutated, yanked } => {
                                            if yanked {
                                                copy_to_pasteboard(shell.editor.vim_register_text());
                                            }
                                            if mutated {
                                                shell.auto_scroll_bottom = true;
                                            }
                                        }
                                        VimOutcome::PassThrough => {}
                                    }
                                }
                            } else if ctrl {
                                match key {
                                    Key::KeyR => {
                                        let cwd = shell.prompt.cwd.clone();
                                        let host = shell.prompt.host.clone();
                                        shell.editor.start_reverse_search_for(&host, &cwd);
                                    }
                                    Key::KeyL => {
                                        shell.store.clear_active_branch();
                                        shell.scroll_y = 0.0;
                                        overlays.selection = None;
                                        overlays.nav = None;
                                    }
                                    Key::Space => {
                                        let st = shell.store.active_state().fork();
                                        let cols = shell.recent_table_columns();
                                        shell.editor.trigger_completion_with_cols(&st, &cols);
                                        popup_engaged = !shell.editor.completions.is_empty();
                                    }
                                    Key::KeyP => {
                                        if !shell.editor.completions.is_empty() {
                                            popup_engaged = true;
                                        }
                                        shell.editor.move_up();
                                        if shell.editor.completions.is_empty() {
                                            shell.refresh_editor_assist(false);
                                        }
                                    }
                                    Key::KeyN => {
                                        if !shell.editor.completions.is_empty() {
                                            popup_engaged = true;
                                        }
                                        shell.editor.move_down();
                                        if shell.editor.completions.is_empty() {
                                            shell.refresh_editor_assist(false);
                                        }
                                    }
                                    Key::BracketLeft => {
                                        if !shell.editor.completions.is_empty() {
                                            shell.editor.suppress_completions();
                                            popup_engaged = false;
                                        } else {
                                            shell.editor.feed_vim_key(VimKeyEvent::key(VimKeyCode::Escape));
                                        }
                                    }
                                    Key::KeyC => {
                                        // At an empty prompt Ctrl-C cancels the running command.
                                        if !shell.editor.text.is_empty() || !shell.cancel_newest_running() {
                                            shell.editor.dismiss_completions();
                                            shell.editor.clear_line();
                                            popup_engaged = false;
                                        }
                                    }
                                    Key::KeyU => {
                                        shell.editor.clear_line();
                                        popup_engaged = false;
                                    }
                                    Key::KeyK => {
                                        shell.editor.kill_to_end();
                                        popup_engaged = false;
                                        shell.refresh_editor_assist(false);
                                    }
                                    Key::KeyW => {
                                        shell.editor.kill_word_back();
                                        popup_engaged = false;
                                        shell.refresh_editor_assist(false);
                                    }
                                    Key::KeyA => {
                                        shell.editor.move_home(shift);
                                        shell.refresh_editor_assist(false);
                                    }
                                    Key::KeyE => {
                                        shell.editor.move_end(shift);
                                        shell.refresh_editor_assist(false);
                                    }
                                    Key::KeyF => {
                                        shell.editor.move_right(shift);
                                        shell.editor.dismiss_completions();
                                        popup_engaged = false;
                                        shell.refresh_editor_assist(false);
                                    }
                                    Key::KeyB => {
                                        shell.editor.move_left(shift);
                                        shell.editor.dismiss_completions();
                                        popup_engaged = false;
                                        shell.refresh_editor_assist(false);
                                    }
                                    non_shortcut_keys!() | Key::Backspace | Key::Enter | Key::Tab
                                    | Key::Delete | Key::End | Key::Home | Key::PageDown | Key::PageUp
                                    | Key::ArrowDown | Key::ArrowLeft | Key::ArrowRight | Key::ArrowUp
                                    | Key::NumpadEnter | Key::Escape => {}
                                }
                            } else {
                                match key {
                                    Key::Enter | Key::NumpadEnter => {
                                        if shift || shell.editor.is_incomplete() {
                                            shell.editor.insert_char('\n');
                                            popup_engaged = false;
                                        } else {
                                            // IntelliJ-style: when a completion item is highlighted in
                                            // the popup, Enter accepts it AND immediately executes!
                                            let cmd = enter_command(&mut shell.editor, popup_engaged);
                                            popup_engaged = false;
                                            overlays.popover = None;
                                            let Some(cmd) = cmd else {
                                                dirty = true;
                                                continue;
                                            };
                                            let (cols, rows) = grid_for(size, fonts.metrics(shell.font_points), scale);
                                            let cpx = cell_px_of(fonts.metrics(shell.font_points));
                                            shell.submit_command(&cmd, cols, rows, cpx, true);
                                        }
                                    }
                                    Key::Tab => {
                                        if shift && !shell.editor.completions.is_empty() {
                                            // Shift+Tab cycles backward through the completion popup.
                                            popup_engaged = true;
                                            shell.editor.move_up();
                                        } else if !shell.editor.completions.is_empty() {
                                            // IntelliJ-style: Tab accepts the selected argument into
                                            // the prompt without executing so you can keep typing!
                                            shell.editor.apply_selected_completion();
                                            popup_engaged = false;
                                            shell.refresh_editor_assist(false);
                                        } else if !shift && shell.editor.tab_out() {
                                            shell.refresh_editor_assist(false);
                                        } else {
                                            let st = shell.store.active_state().fork();
                                            let cols = shell.recent_table_columns();
                                            shell.editor.trigger_completion_with_cols(&st, &cols);
                                            popup_engaged = !shell.editor.completions.is_empty();
                                            if shift && popup_engaged {
                                                shell.editor.move_up();
                                            } else if !popup_engaged {
                                                // Auto-completed uniquely or by common prefix (e.g. `/Vo` -> `/Volumes/`):
                                                // refresh inline Fish ghost immediately for the next segment!
                                                shell.refresh_editor_assist(false);
                                            }
                                        }
                                    }
                                    Key::Escape => {
                                        if !shell.editor.completions.is_empty() {
                                            shell.editor.suppress_completions();
                                            popup_engaged = false;
                                        } else {
                                            shell.editor.feed_vim_key(VimKeyEvent::key(VimKeyCode::Escape));
                                        }
                                    }
                                    Key::Backspace => {
                                        let keep_open = !shell.editor.completions.is_empty();
                                        if alt {
                                            shell.editor.kill_word_back();
                                        } else {
                                            shell.editor.backspace();
                                        }
                                        popup_engaged = false;
                                        shell.refresh_editor_assist(keep_open);
                                    }
                                    Key::Delete => {
                                        let keep_open = !shell.editor.completions.is_empty();
                                        if alt {
                                            shell.editor.kill_word_forward();
                                        } else {
                                            shell.editor.delete_forward();
                                        }
                                        popup_engaged = false;
                                        shell.refresh_editor_assist(keep_open);
                                    }
                                    Key::ArrowLeft => {
                                        if alt {
                                            shell.editor.move_word_left(shift);
                                        } else {
                                            shell.editor.move_left(shift);
                                        }
                                        shell.editor.dismiss_completions();
                                        popup_engaged = false;
                                        shell.refresh_editor_assist(false);
                                    }
                                    Key::ArrowRight => {
                                        if alt {
                                            shell.editor.move_word_right(shift);
                                        } else {
                                            shell.editor.move_right(shift);
                                        }
                                        shell.editor.dismiss_completions();
                                        popup_engaged = false;
                                        shell.refresh_editor_assist(false);
                                    }
                                    Key::ArrowUp => {
                                        if !shell.editor.completions.is_empty() {
                                            popup_engaged = true;
                                        }
                                        shell.editor.move_up();
                                        if shell.editor.completions.is_empty() {
                                            shell.refresh_editor_assist(false);
                                        }
                                    }
                                    Key::ArrowDown => {
                                        if !shell.editor.completions.is_empty() {
                                            popup_engaged = true;
                                        }
                                        shell.editor.move_down();
                                        if shell.editor.completions.is_empty() {
                                            shell.refresh_editor_assist(false);
                                        }
                                    }
                                    Key::Home => {
                                        shell.editor.move_home(shift);
                                        shell.refresh_editor_assist(false);
                                    }
                                    Key::End => {
                                        shell.editor.move_end(shift);
                                        shell.refresh_editor_assist(false);
                                    }
                                    Key::PageUp => {
                                        shell.scroll_y = (shell.scroll_y
                                            - shell.last_scene.scroll_viewport_height * 0.75)
                                            .max(0.0);
                                        shell.auto_scroll_bottom = false;
                                    }
                                    Key::PageDown => {
                                        let max_s = (shell.last_scene.total_content_height
                                            - shell.last_scene.scroll_viewport_height)
                                            .max(0.0);
                                        shell.scroll_y = (shell.scroll_y
                                            + shell.last_scene.scroll_viewport_height * 0.75)
                                            .min(max_s);
                                        shell.auto_scroll_bottom = false;
                                    }
                                    non_shortcut_keys!() | Key::BracketLeft | Key::KeyA | Key::KeyB
                                    | Key::KeyC | Key::KeyE | Key::KeyF | Key::KeyK | Key::KeyL
                                    | Key::KeyN | Key::KeyP | Key::KeyR | Key::KeyU | Key::KeyW
                                    | Key::Space => {
                                        if !text.is_empty() {
                                            let keep_open = !shell.editor.completions.is_empty() && text != " ";
                                            if text == " " {
                                                // Fish/Nushell inline abbreviation expansion on Space!
                                                shell.editor.try_expand_abbreviation();
                                            }
                                            shell.editor.insert_typed(&text);
                                            popup_engaged = false;
                                            shell.auto_scroll_bottom = true;
                                            // Keep Fish ghost autosuggestions live; if the popup is
                                            // already open, narrow it live as the user keeps typing!
                                            shell.refresh_editor_assist(keep_open);
                                        }
                                    }
                                }
                            }
                            dirty = true;
                            continue;
                        }
                        NSEventType::ScrollWheel => {
                            let pt = ev.locationInWindow();
                            let mx = ui_coord(pt.x);
                            let my = ui_coord(size.height - pt.y);
                            let dy = ev.scrollingDeltaY();
                            let step_px = if ev.hasPreciseScrollingDeltas() {
                                ui_coord(dy)
                            } else {
                                ui_coord(dy) * 24.0
                            };
                            let rows = wheel_steps(f64::from((-step_px / 18.0).round()));
                            let rows_delta = isize::try_from(rows).unwrap_or(0);

                            // 1. Scroll active Command Palette (`Cmd+Shift+P`).
                            if let Some(pal) = &mut command_palette {
                                if pal.scroll_by(rows_delta) {
                                    dirty = true;
                                }
                                continue;
                            }
                            // 2. Scroll open `Ctrl+R` History Palette or Tab Autocomplete popup!
                            if let Some(focused) = panes.get_mut(&wm.focused_pane()) {
                                if focused.editor.reverse_search.is_some() {
                                    // Bottom-up list: scrolling up (dy > 0) reveals older entries (+scroll).
                                    let hist_delta = -rows_delta;
                                    if focused.editor.reverse_search_scroll_by(hist_delta) {
                                        dirty = true;
                                    }
                                    continue;
                                }
                                if !focused.editor.completions.is_empty() {
                                    if focused.editor.completion_scroll_by(rows_delta) {
                                        dirty = true;
                                    }
                                    continue;
                                }
                            }

                            // 3. Scroll whichever tiled pane the pointer is currently hovering over!
                            let hovered_pl = tile_layout
                                .panes
                                .iter()
                                .find(|p| p.rect.contains(mx, my))
                                .copied();
                            let scroll_pid = hovered_pl
                                .map(|p| p.pane)
                                .unwrap_or_else(|| wm.focused_pane());
                            let pane_x0 = hovered_pl.map_or(0.0, |p| p.rect.x0);
                            let pane_w = hovered_pl.map_or(ui_coord(size.width), |p| p.rect.x1 - p.rect.x0);
                            let Some(shell) = panes.get_mut(&scroll_pid) else {
                                continue;
                            };
                            if let Some(yazi) = &mut shell.yazi {
                                if yazi.scroll_at(mx - pane_x0, rows_delta) {
                                    dirty = true;
                                }
                            } else if let Some(BlockBody::SysMon(sm)) = shell.active_sysmon.filter(|_| {
                                shell.sysmon_fullscreen
                                    || matches!(
                                        composite_scene.hit_test(mx, my),
                                        Some(
                                            HitAction::SysMonSelectRow { .. }
                                                | HitAction::SysMonToggleCollapse { .. }
                                                | HitAction::SysMonSort { .. }
                                                | HitAction::SysMonToggleTree(_)
                                                | HitAction::SysMonToggleCumulative(_)
                                                | HitAction::SysMonRequestKill(_)
                                                | HitAction::SysMonTogglePause(_)
                                        )
                                    )
                            }).and_then(|sid| shell.store.block_mut(sid)).map(|blk| &mut blk.body)
                            {
                                let vis_rows = if shell.sysmon_fullscreen {
                                    blaze_shell::sysmon_view::visible_rows_for_height(
                                        Some((ui_coord(size.height) - TOP_BAR_H - 12.0).max(200.0)),
                                        true,
                                        sm.filter_focused || !sm.filter_input.is_empty(),
                                    )
                                } else {
                                    blaze_shell::sysmon_view::INLINE_VISIBLE_ROWS
                                };
                                sm.scroll_by(rows_delta, vis_rows);
                                dirty = true;
                            } else if let Some(hub) = &mut shell.agent_hub {
                                if step_px.abs() > 0.1
                                    && hub.scroll_at(mx - pane_x0, pane_w, -step_px)
                                {
                                    dirty = true;
                                }
                            } else if let Some((ap, term)) = shell.active_pty.as_ref()
                                .filter(|_| {
                                    shell.pty_accepts_input()
                                        && (shell.pty_fullscreen
                                            || (shell.pty_focused && composite_scene.inline_pty_rect
                                                .is_some_and(|r| r.contains(mx, my))))
                                })
                                .and_then(|ap| wheel_terminal(&shell.store, ap.block_id).map(|term| (ap, term)))
                            {
                                // One wheel step per text row of travel. A trackpad sends a few
                                // pixels many times a second, so its travel is summed and the part
                                // of a row left over is carried to the next event; a wheel mouse
                                // sends whole lines, at least one a notch.
                                let pane_m = fonts.metrics(shell.font_points);
                                let (cell_w, cell_h) = cell_px_of(pane_m);
                                let cw = ui_coord(f64::from(cell_w) / scale).max(1.0);
                                let ch = ui_coord(f64::from(cell_h) / scale).max(1.0);
                                let steps = if ev.hasPreciseScrollingDeltas() {
                                    let carried = match pty_wheel_px {
                                        Some((pid, px)) if pid == scroll_pid && (px > 0.0) == (dy > 0.0) => px,
                                        Some(_) | None => 0.0,
                                    };
                                    let travelled = carried + ui_coord(dy);
                                    let whole = (travelled / ch).trunc();
                                    pty_wheel_px = Some((scroll_pid, travelled - whole * ch));
                                    wheel_steps(f64::from(whole))
                                } else if dy > 0.0 {
                                    wheel_steps(dy.round()).max(1)
                                } else if dy < 0.0 {
                                    wheel_steps(dy.round()).min(-1)
                                } else {
                                    0
                                };
                                // No single event scrolls further than one screen.
                                let max_steps = i32::try_from(term.screen().rows().clamp(1, 1000)).unwrap_or(1000);
                                let steps = steps.clamp(-max_steps, max_steps);
                                let up = steps > 0;
                                if steps == 0 {
                                    // Less than a row so far: nothing to send yet.
                                } else if term.flags().mouse_event != blaze_vt::terminal::MouseEvents::None {
                                    // Send true SGR / X10 mouse wheel events (`\x1b[<64;col;rowM`)
                                    // whenever the TUI (e.g. Claude Code, vim, htop) enabled mouse
                                    // reporting — never falling back to arrow keys!
                                    let pane_rect: HitRect = hovered_pl
                                        .map(|p| p.rect.into())
                                        .unwrap_or_else(|| {
                                            HitRect::new(0.0, TOP_BAR_H, ui_coord(size.width), ui_coord(size.height))
                                        });
                                    let target_rect = if !shell.pty_fullscreen {
                                        composite_scene.inline_pty_rect.unwrap_or(pane_rect)
                                    } else {
                                        pane_rect
                                    };
                                    let rel_x = (mx - target_rect.x0 - 10.0).max(0.0);
                                    let rel_y = (my - target_rect.y0 - 6.0).max(0.0);
                                    let cols = u32::try_from(term.screen().cols()).unwrap_or(u32::MAX);
                                    let rows = u32::try_from(term.screen().rows()).unwrap_or(u32::MAX);
                                    let msize = blaze_vt::input::mouse::Size {
                                        screen: blaze_vt::input::mouse::Pixels {
                                            width: ui_units((f64::from(cols) * f64::from(cw)).round()).max(1),
                                            height: ui_units((f64::from(rows) * f64::from(ch)).round()).max(1),
                                        },
                                        cell: blaze_vt::input::mouse::Pixels {
                                            width: ui_units(f64::from(cw.round())).max(1),
                                            height: ui_units(f64::from(ch.round())).max(1),
                                        },
                                        padding: blaze_vt::input::mouse::Padding::default(),
                                    };
                                    let mopts = term.mouse_opts(msize, false);
                                    let mev = blaze_vt::input::mouse::MouseEvent {
                                        action: blaze_vt::input::mouse::MouseAction::Press,
                                        button: Some(if up {
                                            blaze_vt::input::mouse::MouseButton::Four
                                        } else {
                                            blaze_vt::input::mouse::MouseButton::Five
                                        }),
                                        mods: blaze_vt::input::key::Mods::NONE,
                                        pos: blaze_vt::input::mouse::SurfacePos {
                                            x: rel_x,
                                            y: rel_y,
                                        },
                                    };
                                    let mut buf = [0u8; blaze_vt::input::mouse::MAX_LEN];
                                    if let Ok(encoded) =
                                        blaze_vt::input::mouse::encode(&mev, &mopts, None, &mut buf)
                                    {
                                        if !encoded.is_empty() {
                                            for _ in 0..steps.unsigned_abs() {
                                                ap.pty.write_all(encoded);
                                            }
                                        }
                                    }
                                } else if shell.store.is_terminal_on_alternate_screen(ap.block_id)
                                    && term.mode(blaze_vt::terminal::Mode::MouseAlternateScroll)
                                {
                                    let seq: &[u8] = if term.mode(blaze_vt::terminal::Mode::CursorKeys)
                                    {
                                        if up { b"\x1bOA" } else { b"\x1bOB" }
                                    } else if up {
                                        b"\x1b[A"
                                    } else {
                                        b"\x1b[B"
                                    };
                                    for _ in 0..steps.unsigned_abs() {
                                        ap.pty.write_all(seq);
                                    }
                                }
                            } else {
                                let step_y = if ev.hasPreciseScrollingDeltas() {
                                    ui_coord(dy)
                                } else {
                                    ui_coord(dy) * 24.0
                                };
                                let step_x = if ev.hasPreciseScrollingDeltas() {
                                    ui_coord(ev.scrollingDeltaX())
                                } else {
                                    ui_coord(ev.scrollingDeltaX()) * 24.0
                                };
                                if composite_scene.scroll_region_at(mx, my).is_some_and(|reg| {
                                    shell.store.scroll_table(
                                        reg.block,
                                        step_y,
                                        step_x,
                                        reg.max_scroll_y,
                                        reg.max_scroll_x,
                                    )
                                }) {
                                    overlays.popover = None;
                                    dirty = true;
                                } else {
                                    let max_s = (shell.last_scene.total_content_height
                                        - shell.last_scene.scroll_viewport_height)
                                        .max(0.0);
                                    shell.scroll_y = (shell.scroll_y - step_y).clamp(0.0, max_s);
                                    shell.auto_scroll_bottom = false;
                                    overlays.popover = None;
                                    dirty = true;
                                }
                            }
                        }
                        NSEventType::LeftMouseDown
                            if ev.windowNumber() == window.windowNumber() =>
                        {
                            let pt = ev.locationInWindow();
                            let x = ui_coord(pt.x);
                            let y = ui_coord(size.height - pt.y);
                            // Always yield native window resize edges/corners (and traffic lights
                            // on unfocused windows) directly to AppKit via `with_resize_hook` below.
                            let in_traffic_lights = chrome.in_traffic_lights(x, y);
                            // Ctrl+Cmd+drag is macOS's move-the-window-from-anywhere gesture
                            // (`NSWindowShouldDragOnGesture`); `NSWindow` runs it from `sendEvent`,
                            // so the shell must not take the click first.
                            let window_drag_gesture = ev
                                .modifierFlags()
                                .contains(NSEventModifierFlags::Command | NSEventModifierFlags::Control);
                            let yield_to_appkit = on_resize_edge(x, y, ui_coord(size.width), ui_coord(size.height))
                                || (!window.isKeyWindow() && in_traffic_lights)
                                || window_drag_gesture;
                            if yield_to_appkit {
                                cur_cursor = None;
                            }
                            // Clicking an unfocused window activates it AND immediately focuses the
                            // clicked pane, tab, button, or text cursor in a single click (never
                            // requiring two clicks!).
                            if !yield_to_appkit && !window.isKeyWindow() {
                                app.activateIgnoringOtherApps(true);
                                window.makeKeyAndOrderFront(None);
                                dirty = true;
                            }
                            // 0. If the Command Palette is open, handle row clicks or backdrop dismiss!
                            if let Some(pal) = command_palette.as_ref().filter(|_| !yield_to_appkit) {
                                if let Some(HitAction::SelectPalette(idx)) = composite_scene.hit_test(x, y) {
                                    if let Some(act) = pal.action_at(idx) {
                                        command_palette = None;
                                        run_palette_action(
                                            act,
                                            &mut wm,
                                            &tile_layout,
                                            &mut panes,
                                            &mut zoom_changed,
                                            &mut pty_sizes_dirty,
                                            &mut sidebar,
                                            now_s,
                                            &mut quit,
                                        );
                                        dirty = true;
                                        continue;
                                    }
                                }
                                command_palette = None;
                                dirty = true;
                                continue;
                            }
                            // Let macOS AppKit handle native window edge/corner resize drags directly!
                            if !yield_to_appkit {
                                let in_sidebar = chrome.sidebar_contains(x, y, ui_coord(size.height));
                                let in_header = chrome.header_contains(x, y, ui_coord(size.height));
                                // 1. Grabbing a tiled split divider starts live drag resize!
                                if !in_sidebar {
                                    if let Some(&sh) = tile_layout.handles.iter().find(|h| h.hit_rect.contains(x, y)) {
                                        dragging_split = Some(sh);
                                        overlays.popover = None;
                                        apply_cursor(
                                            &mut cur_cursor,
                                            match sh.axis {
                                                SplitAxis::Vertical => CursorKind::ResizeEW,
                                                SplitAxis::Horizontal => CursorKind::ResizeNS,
                                            },
                                        );
                                        continue;
                                    }
                                }

                                // 2. Sidebar header clicks (toggle, `+`); its empty parts drag the
                                //    window, which has no toolbar.
                                if in_header {
                                    if let Some(action) = composite_scene.hit_test(x, y) {
                                        overlays = WorkspaceOverlays::default();
                                        match action {
                                            HitAction::ToggleSidebar => {
                                                sidebar.toggle_dock(now_s);
                                                pty_sizes_dirty = true;
                                                dirty = true;
                                            }
                                            HitAction::SwitchTab(tid) => {
                                                if wm.select_tab_by_id(tid).is_some() {
                                                    pty_sizes_dirty = true;
                                                    dirty = true;
                                                }
                                            }
                                            HitAction::NewTab => {
                                                let cwd = panes
                                                    .get(&wm.focused_pane())
                                                    .map(|p| p.cwd().to_owned())
                                                    .unwrap_or_else(|| "/".to_owned());
                                                let (_, new_pid) = wm.new_tab();
                                                panes.insert(new_pid, ShellApp::new_in(Some(&cwd)));
                                                pty_sizes_dirty = true;
                                                dirty = true;
                                            }
                                            HitAction::CloseTab(tid) => {
                                                if let CloseOutcome::TabClosed { closed_panes, .. } =
                                                    wm.close_tab(tid)
                                                {
                                                    for pid in closed_panes {
                                                        if let Some(mut p) = panes.remove(&pid) {
                                                            if let Some(ap) = p.active_pty.take() {
                                                                ap.pty.hangup();
                                                            }
                                                        }
                                                    }
                                                    pty_sizes_dirty = true;
                                                    dirty = true;
                                                }
                                            }
                                            HitAction::SplitPane(axis) => {
                                                let cwd = panes
                                                    .get(&wm.focused_pane())
                                                    .map(|p| p.cwd().to_owned())
                                                    .unwrap_or_else(|| "/".to_owned());
                                                let new_pid = wm.split_focused(axis);
                                                panes.insert(new_pid, ShellApp::new_in(Some(&cwd)));
                                                pty_sizes_dirty = true;
                                                dirty = true;
                                            }
                                            HitAction::NewWindow => {
                                                let cwd = panes
                                                    .get(&wm.focused_pane())
                                                    .map(|p| p.cwd().to_owned())
                                                    .unwrap_or_else(|| "/".to_owned());
                                                spawn_new_window(&cwd);
                                            }
                                            HitAction::ToggleZoomPane(pid) => {
                                                if pid == wm.focused_pane() && wm.toggle_zoom() {
                                                    overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                                }
                                            }
                                            HitAction::SwitchBranch(bid) => {
                                                if let Some(shell) = panes.get_mut(&wm.focused_pane()) {
                                                    if shell.store.switch_branch(bid) {
                                                        shell.yazi = None;
                                                        shell.agent_hub = None;
                                                        shell.scroll_y = 0.0;
                                                        shell.auto_scroll_bottom = true;
                                                        shell.refresh_prompt(shell.store.active_state().last_exit, 0);
                                                        dirty = true;
                                                    }
                                                }
                                            }
                                            HitAction::ForkActiveBranch => {
                                                if let Some(shell) = panes.get_mut(&wm.focused_pane()) {
                                                    shell.fork_branch();
                                                    dirty = true;
                                                }
                                            }
                                            HitAction::ResetZoom => {
                                                let Some(pane) = panes.get_mut(&wm.focused_pane()) else { continue };
                                                pane.font_points = FONT_POINTS;
                                                zoom_changed = true;
                                                dirty = true;
                                            }
                                            content_actions!() | HitAction::FocusInlinePty(_)
                                            | HitAction::ResizeTableColumn { .. }
                                            | HitAction::SwitchTabBranch { .. }
                                            | HitAction::FocusPane(_) | HitAction::ClosePane(_)
                                            | HitAction::ResizeAgentSidebar | HitAction::SelectAgent(_)
                                            | HitAction::AgentToggleOffline
                                            | HitAction::AgentReprobeServers
                                            | HitAction::AgentAttachSelected
                                            | HitAction::AgentNewTaskSelected
                                            | HitAction::AgentRequestKill
                                            | HitAction::AgentConfirmKill { .. }
                                            | HitAction::AgentCancelKill => {}
                                        }
                                        continue;
                                    }
                                    if !in_traffic_lights {
                                        window.performWindowDragWithEvent(&ev);
                                        continue;
                                    }
                                }

                                // 3. Clicking inside the workspace sidebar or tiled panes handles
                                //    sidebar tab/fork switches, pane chrome buttons, and focus.
                                if !in_header {
                                    if let Some(action) = composite_scene.hit_test(x, y) {
                                        match action {
                                            HitAction::ToggleSidebar => {
                                                sidebar.toggle_dock(now_s);
                                                overlays.popover = None;
                                                pty_sizes_dirty = true;
                                                dirty = true;
                                                continue;
                                            }
                                            HitAction::SwitchTab(tid) => {
                                                if wm.select_tab_by_id(tid).is_some() {
                                                    overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                                }
                                                continue;
                                            }
                                            HitAction::SwitchTabBranch { tab, branch } => {
                                                // A hit can outlive its tab. Branch IDs are local to a pane.
                                                if !wm.tabs().iter().any(|t| {
                                                    t.id == tab && sidebar_owners.contains(&(tab, t.focused))
                                                }) {
                                                    continue;
                                                }
                                                let Some(pid) = wm.select_tab_by_id(tab) else {
                                                    continue;
                                                };
                                                if let Some(shell) = panes.get_mut(&pid) {
                                                    if shell.store.switch_branch(branch) {
                                                        shell.yazi = None;
                                                        shell.agent_hub = None;
                                                        shell.scroll_y = 0.0;
                                                        shell.auto_scroll_bottom = true;
                                                        shell.refresh_prompt(shell.store.active_state().last_exit, 0);
                                                    }
                                                }
                                                overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                                continue;
                                            }
                                            HitAction::NewTab => {
                                                let cwd = panes
                                                    .get(&wm.focused_pane())
                                                    .map(|p| p.cwd().to_owned())
                                                    .unwrap_or_else(|| "/".to_owned());
                                                let (_, new_pid) = wm.new_tab();
                                                panes.insert(new_pid, ShellApp::new_in(Some(&cwd)));
                                                overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                                continue;
                                            }
                                            HitAction::CloseTab(tid) => {
                                                if let CloseOutcome::TabClosed { closed_panes, .. } =
                                                    wm.close_tab(tid)
                                                {
                                                    for pid in closed_panes {
                                                        if let Some(mut p) = panes.remove(&pid) {
                                                            if let Some(ap) = p.active_pty.take() {
                                                                ap.pty.hangup();
                                                            }
                                                        }
                                                    }
                                                    overlays.popover = None;
                                                    overlays.selection = None;
                                                    pty_sizes_dirty = true;
                                                    dirty = true;
                                                }
                                                continue;
                                            }
                                            HitAction::ForkActiveBranch => {
                                                if let Some(shell) = panes.get_mut(&wm.focused_pane()) {
                                                    shell.fork_branch();
                                                    dirty = true;
                                                }
                                                continue;
                                            }
                                            HitAction::ClosePane(pid) => {
                                                match wm.close_pane(pid) {
                                                    CloseOutcome::PaneClosed { closed, .. } => {
                                                        if let Some(mut p) = panes.remove(&closed) {
                                                            if let Some(ap) = p.active_pty.take() {
                                                                ap.pty.hangup();
                                                            }
                                                        }
                                                        overlays.popover = None;
                                                        overlays.selection = None;
                                                        pty_sizes_dirty = true;
                                                        dirty = true;
                                                    }
                                                    CloseOutcome::TabClosed { closed_panes, .. } => {
                                                        for cid in closed_panes {
                                                            if let Some(mut p) = panes.remove(&cid) {
                                                                if let Some(ap) = p.active_pty.take() {
                                                                    ap.pty.hangup();
                                                                }
                                                            }
                                                        }
                                                        overlays.popover = None;
                                                        overlays.selection = None;
                                                        pty_sizes_dirty = true;
                                                        dirty = true;
                                                    }
                                                    CloseOutcome::LastPaneInLastTab | CloseOutcome::NotFound => {}
                                                }
                                                continue;
                                            }
                                            HitAction::ToggleZoomPane(pid) => {
                                                if pid == wm.focused_pane() && wm.toggle_zoom() {
                                                    overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                                }
                                                continue;
                                            }
                                            HitAction::FocusPane(pid) => {
                                                let prev_pid = wm.focused_pane();
                                                if wm.focus_pane(pid) {
                                                    if let Some(prev) = panes.get_mut(&prev_pid) {
                                                        prev.set_pty_focus(false);
                                                    }
                                                    overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                                }
                                                continue;
                                            }
                                            content_actions!() | HitAction::SwitchBranch(_)
                                            | HitAction::FocusInlinePty(_)
                                            | HitAction::ResizeTableColumn { .. }
                                            | HitAction::ResetZoom | HitAction::SplitPane(_)
                                            | HitAction::NewWindow | HitAction::ResizeAgentSidebar
                                            | HitAction::SelectAgent(_) | HitAction::AgentToggleOffline
                                            | HitAction::AgentReprobeServers
                                            | HitAction::AgentAttachSelected
                                            | HitAction::AgentNewTaskSelected
                                            | HitAction::AgentRequestKill
                                            | HitAction::AgentConfirmKill { .. }
                                            | HitAction::AgentCancelKill => {}
                                        }
                                    }
                                    if chrome.sidebar_contains(x, y, ui_coord(size.height)) {
                                        overlays.popover = None;
                                        dirty = true;
                                        continue;
                                    }
                                    if let Some(pl) =
                                        tile_layout.panes.iter().find(|p| p.rect.contains(x, y))
                                    {
                                        let prev_pid = wm.focused_pane();
                                        if prev_pid != pl.pane {
                                            // Never dispatch a stale pane's hit to the current shell.
                                            if !wm.focus_pane(pl.pane) {
                                                continue;
                                            }
                                            if let Some(prev) = panes.get_mut(&prev_pid) {
                                                prev.set_pty_focus(false);
                                            }
                                            overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                        }
                                    }
                                }
                            }
                            let Some(shell) = panes.get_mut(&wm.focused_pane()) else { continue };
                            if !yield_to_appkit
                                && shell.agent_hub.is_some()
                            {
                                if let Some(action) = composite_scene.hit_test(x, y) {
                                    match action {
                                        HitAction::ResizeAgentSidebar => {
                                            dragging_agent_sidebar = true;
                                            apply_cursor(&mut cur_cursor, CursorKind::ResizeEW);
                                        }
                                        HitAction::SelectAgent(idx) => {
                                            if let Some(hub) = &mut shell.agent_hub {
                                                if hub.select_index(idx) {
                                                    dirty = true;
                                                }
                                            }
                                        }
                                        HitAction::AgentToggleOffline => {
                                            if let Some(hub) = &mut shell.agent_hub {
                                                hub.toggle_show_offline();
                                                dirty = true;
                                            }
                                        }
                                        HitAction::AgentReprobeServers => {
                                            if let Some(hub) = &mut shell.agent_hub {
                                                hub.reprobe_servers();
                                                dirty = true;
                                            }
                                        }
                                        HitAction::AgentAttachSelected => {
                                            if let Some(AgentHubAction::EnterAgent {
                                                host,
                                                is_remote,
                                                cwd,
                                                prompt,
                                                ..
                                            }) = shell
                                                .agent_hub
                                                .as_ref()
                                                .and_then(|hub| hub.attach_selected_action())
                                            {
                                                shell.agent_hub = None;
                                                let (cols, rows) = grid_for(size, fonts.metrics(shell.font_points), scale);
                                                let cpx = cell_px_of(fonts.metrics(shell.font_points));
                                                shell.launch_agent_session(
                                                    &host, is_remote, &cwd, prompt, cols, rows,
                                                    cpx,
                                                );
                                                dirty = true;
                                            }
                                        }
                                        HitAction::AgentNewTaskSelected => {
                                            if let Some(hub) = &mut shell.agent_hub {
                                                hub.start_compose_new();
                                                dirty = true;
                                            }
                                        }
                                        HitAction::AgentRequestKill => {
                                            if let Some(hub) = &mut shell.agent_hub {
                                                hub.begin_kill_selected();
                                                dirty = true;
                                            }
                                        }
                                        HitAction::AgentConfirmKill { sigkill } => {
                                            if let Some(hub) = &mut shell.agent_hub {
                                                hub.confirm_kill_selected(sigkill);
                                                dirty = true;
                                            }
                                        }
                                        HitAction::AgentCancelKill => {
                                            if let Some(hub) = &mut shell.agent_hub {
                                                hub.cancel_kill();
                                                dirty = true;
                                            }
                                        }
                                        content_actions!() | HitAction::SwitchBranch(_)
                                        | HitAction::ForkActiveBranch | HitAction::FocusInlinePty(_)
                                        | HitAction::ResizeTableColumn { .. } | HitAction::ResetZoom
                                        | HitAction::SwitchTab(_) | HitAction::SwitchTabBranch { .. }
                                        | HitAction::ToggleSidebar | HitAction::NewTab
                                        | HitAction::CloseTab(_) | HitAction::SplitPane(_)
                                        | HitAction::NewWindow | HitAction::FocusPane(_)
                                        | HitAction::ClosePane(_) | HitAction::ToggleZoomPane(_) => {}
                                    }
                                }
                                continue;
                            }
                            if !yield_to_appkit
                                && !(shell.pty_fullscreen && shell.store.is_alternate_screen())
                                && shell.yazi.is_none()
                                && shell.agent_hub.is_none()
                            {
                                overlays.nav = None;
                                if let Some(action) = composite_scene.hit_test(x, y) {
                                    overlays.selection = None;
                                    if !matches!(
                                        action,
                                        HitAction::FocusInlinePty(_) | HitAction::TogglePtyFullscreen
                                    ) && shell.active_pty.is_some()
                                        && !shell.pty_fullscreen
                                        && shell.set_pty_focus(false)
                                    {
                                        dirty = true;
                                    }
                                    match action {
                                        HitAction::SwitchBranch(bid) => {
                                            if shell.store.switch_branch(bid) {
                                                shell.scroll_y = 0.0;
                                                shell.auto_scroll_bottom = true;
                                                shell.refresh_prompt(shell.store.active_state().last_exit, 0);
                                                dirty = true;
                                            }
                                        }
                                        HitAction::ForkActiveBranch => {
                                            shell.fork_branch();
                                            dirty = true;
                                        }
                                        HitAction::ForkBlock(block_id) => {
                                            if shell.store.fork_from_block(block_id, None).is_some() {
                                                shell.auto_scroll_bottom = true;
                                                shell.refresh_prompt(shell.store.active_state().last_exit, 0);
                                                dirty = true;
                                            }
                                        }
                                        HitAction::ToggleFold(block_id) => {
                                            shell.store.toggle_fold(block_id);
                                            dirty = true;
                                        }
                                        HitAction::ToggleTableView(block_id) => {
                                            shell.store.toggle_table_view(block_id);
                                            overlays.popover = None;
                                            dirty = true;
                                        }
                                        HitAction::ToggleHiddenCols(block_id) => {
                                            shell.store.toggle_hidden_cols(block_id);
                                            overlays.popover = None;
                                            dirty = true;
                                        }
                                        HitAction::TogglePtyFullscreen => {
                                            if shell.active_sysmon.is_some() {
                                                shell.sysmon_fullscreen = !shell.sysmon_fullscreen;
                                                dirty = true;
                                            } else if shell.active_pty.is_some() {
                                                shell.pty_fullscreen = !shell.pty_fullscreen;
                                                if shell.pty_fullscreen {
                                                    shell.set_pty_focus(true);
                                                }
                                                pty_sizes_dirty = true;
                                                dirty = true;
                                            }
                                        }
                                        HitAction::FocusInlinePty(_) => {
                                            overlays.popover = None;
                                            overlays.selection = None;
                                            shell.set_pty_focus(true);
                                            dirty = true;
                                        }
                                        HitAction::SysMonToggleTree(bid) => {
                                            if let Some(BlockBody::SysMon(sm)) =
                                                shell.store.block_mut(bid).map(|blk| &mut blk.body)
                                            {
                                                sm.engine.toggle_tree_mode();
                                                sm.clamp_selection(blaze_shell::sysmon_view::INLINE_VISIBLE_ROWS);
                                                dirty = true;
                                            }
                                        }
                                        HitAction::SysMonToggleCumulative(bid) => {
                                            if let Some(BlockBody::SysMon(sm)) =
                                                shell.store.block_mut(bid).map(|blk| &mut blk.body)
                                            {
                                                sm.cumulative = !sm.cumulative;
                                                dirty = true;
                                            }
                                        }
                                        HitAction::SysMonRequestKill(bid) => {
                                            if let Some(BlockBody::SysMon(sm)) =
                                                shell.store.block_mut(bid).map(|blk| &mut blk.body)
                                            {
                                                sm.begin_kill_selected();
                                                dirty = true;
                                            }
                                        }
                                        HitAction::SysMonTogglePause(bid) => {
                                            if let Some(BlockBody::SysMon(sm)) =
                                                shell.store.block_mut(bid).map(|blk| &mut blk.body)
                                            {
                                                sm.engine.toggle_pause();
                                                dirty = true;
                                            }
                                        }
                                        HitAction::SysMonSort { block: bid, col } => {
                                            if let Some(BlockBody::SysMon(sm)) =
                                                shell.store.block_mut(bid).map(|blk| &mut blk.body)
                                            {
                                                sm.engine.set_sort(blaze_sysmon::SortColumn::from_u8(col));
                                                sm.clamp_selection(blaze_shell::sysmon_view::INLINE_VISIBLE_ROWS);
                                                dirty = true;
                                            }
                                        }
                                        HitAction::SysMonSelectRow { block: bid, row } => {
                                            if let Some(BlockBody::SysMon(sm)) =
                                                shell.store.block_mut(bid).map(|blk| &mut blk.body)
                                            {
                                                let vis = if shell.sysmon_fullscreen {
                                                    blaze_shell::sysmon_view::visible_rows_for_height(
                                                        Some((ui_coord(size.height) - TOP_BAR_H - 12.0).max(200.0)),
                                                        true,
                                                        sm.filter_focused || !sm.filter_input.is_empty(),
                                                    )
                                                } else {
                                                    blaze_shell::sysmon_view::INLINE_VISIBLE_ROWS
                                                };
                                                sm.select_row(row, vis);
                                                dirty = true;
                                            }
                                        }
                                        HitAction::SysMonToggleCollapse { block: bid, pid } => {
                                            if let Some(BlockBody::SysMon(sm)) =
                                                shell.store.block_mut(bid).map(|blk| &mut blk.body)
                                            {
                                                sm.engine.toggle_collapse(pid);
                                                sm.clamp_selection(blaze_shell::sysmon_view::INLINE_VISIBLE_ROWS);
                                                dirty = true;
                                            }
                                        }
                                        HitAction::SysMonClose(bid) => {
                                            if let Some(BlockBody::SysMon(sm)) =
                                                shell.store.block_mut(bid).map(|blk| &mut blk.body)
                                            {
                                                sm.running = false;
                                            }
                                            if shell.active_sysmon == Some(bid) {
                                                shell.active_sysmon = None;
                                                shell.sysmon_fullscreen = false;
                                            }
                                            dirty = true;
                                        }
                                        HitAction::FocusPaneBlock { pane: target_pane, block: target_block } => {
                                            if wm.focus_pane_anywhere(target_pane) {
                                                if let Some(tp) = panes.get_mut(&target_pane) {
                                                    tp.scroll_to_block = Some(target_block);
                                                    tp.auto_scroll_bottom = false;
                                                }
                                                overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                            }
                                        }
                                        HitAction::InspectProcessPid(target_pid) => {
                                            overlays.popover = None;
                                            let mut sm = blaze_shell::sysmon_view::SysMonState::new();
                                            let snap = blaze_shell::sysmon_driver::sample_snapshot(heap.alloc());
                                            sm.engine.ingest(snap);
                                            sm.set_filter(target_pid.to_string());
                                            if let Some(BlockBody::SysMon(prev_sm)) = shell.active_sysmon.take()
                                                .and_then(|id| shell.store.block_mut(id))
                                                .map(|blk| &mut blk.body)
                                            {
                                                prev_sm.running = false;
                                            }
                                            let st_b = shell.store.active_state().fork();
                                            let bid = shell.store.record_block(
                                                format!("top --pid {target_pid}"),
                                                shell.prompt.clone(),
                                                st_b.fork(),
                                                st_b,
                                                now_ms(),
                                                0,
                                                0,
                                                BlockBody::SysMon(Box::new(sm)),
                                            );
                                            shell.active_sysmon = Some(bid);
                                            shell.sysmon_fullscreen = false;
                                            shell.last_sysmon_tick = Instant::now() - core::time::Duration::from_millis(680);
                                            shell.auto_scroll_bottom = true;
                                            dirty = true;
                                        }
                                        HitAction::KillProcessPid(target_pid) => {
                                            let force_sigkill = ev
                                                .modifierFlags()
                                                .contains(NSEventModifierFlags::Shift);
                                            if let Err(error) = blaze_shell::sysmon_driver::send_process_signal(
                                                target_pid,
                                                force_sigkill,
                                            ) {
                                                eprintln!("blaze-shell: {error}");
                                                continue;
                                            }
                                            blaze_shell::sysmon_driver::notify_folder_proc_killed(
                                                target_pid,
                                            );
                                            // Optimistically remove the killed PID from both the live prompt pill
                                            // and open hover popover so it disappears instantaneously.
                                            let strip_pid = |snap: &mut blaze_shell::sysmon_driver::FolderProcSnapshot| {
                                                snap.items.retain(|it| it.pid != target_pid);
                                                snap.total_cpu_pct = snap.items.iter().map(|it| it.cpu_pct).sum();
                                                snap.total_gpu_pct = snap.items.iter().map(|it| it.gpu_pct).sum();
                                                snap.total_mem_bytes = snap
                                                    .items
                                                    .iter()
                                                    .fold(0u64, |acc, it| acc.saturating_add(it.mem_bytes));
                                                snap.is_hot = snap.total_cpu_pct >= 25.0
                                                    || snap.total_gpu_pct >= 15.0
                                                    || snap.items.iter().any(|it| it.is_hot);
                                                snap.primary_name = snap
                                                    .items
                                                    .first()
                                                    .map(|it| it.name.clone())
                                                    .unwrap_or_default();
                                            };
                                            strip_pid(&mut shell.prompt.folder_procs);
                                            if let Some(HoverKind::FolderProcs { summary }) =
                                                overlays.popover.as_mut().map(|pop| &mut pop.kind)
                                            {
                                                strip_pid(summary);
                                                if summary.items.is_empty() {
                                                    overlays.popover = None;
                                                }
                                            }
                                            dirty = true;
                                        }
                                        HitAction::FindToggleCase => {
                                            if let Some(fb) = &mut find_bar {
                                                fb.toggle_case();
                                                find_needs_scroll = true;
                                                dirty = true;
                                            }
                                        }
                                        HitAction::FindNext => {
                                            if let Some(fb) = &mut find_bar {
                                                fb.next_match();
                                                find_needs_scroll = true;
                                                dirty = true;
                                            }
                                        }
                                        HitAction::FindPrev => {
                                            if let Some(fb) = &mut find_bar {
                                                fb.prev_match();
                                                find_needs_scroll = true;
                                                dirty = true;
                                            }
                                        }
                                        HitAction::FindClose => {
                                            find_bar = None;
                                            dirty = true;
                                        }
                                        HitAction::SortTableColumn { block, col } => {
                                            shell.store.toggle_table_sort(block, col);
                                            overlays.popover = None;
                                            dirty = true;
                                        }
                                        HitAction::ResizeTableColumn { block, col, col_x0 } => {
                                            dragging_table_col = Some((block, col, ui_coord(f64::from(col_x0))));
                                            overlays.popover = None;
                                            apply_cursor(&mut cur_cursor, CursorKind::ResizeEW);
                                        }
                                        HitAction::ToggleExpandCell { block, row, col } => {
                                            shell.store.toggle_expand_cell(block, row, col);
                                            dirty = true;
                                        }
                                        HitAction::SelectCompletion(idx) => {
                                            shell.editor.apply_completion(idx);
                                            popup_engaged = false;
                                            shell.refresh_editor_assist(false);
                                            dirty = true;
                                        }
                                        HitAction::SelectHistory(idx) => {
                                            if let Some(cmd) =
                                                shell.editor.take_reverse_search_index(idx)
                                            {
                                                shell.editor.set_text(cmd);
                                                shell.editor.enter_vim_insert();
                                                popup_engaged = false;
                                                shell.refresh_editor_assist(false);
                                                dirty = true;
                                            }
                                        }
                                        HitAction::CycleHistoryScope => {
                                            shell.editor.reverse_search_cycle_scope();
                                            dirty = true;
                                        }
                                        HitAction::ResetZoom => {
                                            shell.font_points = FONT_POINTS;
                                            zoom_changed = true;
                                            dirty = true;
                                        }
                                        HitAction::OpenBranchPicker => {
                                            if let Some(reg) = composite_scene.hover_at(x, y) {
                                                let already_pinned = overlays.popover
                                                    .as_ref()
                                                    .is_some_and(|p| p.pinned && p.anchor == reg.rect);
                                                overlays.popover = if already_pinned {
                                                    None
                                                } else {
                                                    Some(ActivePopover {
                                                        anchor: reg.rect,
                                                        kind: reg.kind.clone(),
                                                        pinned: true,
                                                    })
                                                };
                                                dirty = true;
                                            }
                                        }
                                        HitAction::SwitchGitBranch(branch) => {
                                            overlays.popover = None;
                                            let (cols, rows) = grid_for(size, fonts.metrics(shell.font_points), scale);
                                            let cpx = cell_px_of(fonts.metrics(shell.font_points));
                                            let cmd = format!("git switch -- {}", shell_literal(&branch));
                                            shell.submit_command(&cmd, cols, rows, cpx, true);
                                            dirty = true;
                                        }
                                        HitAction::ChangeDir(dir) => {
                                            overlays.popover = None;
                                            let (cols, rows) = grid_for(size, fonts.metrics(shell.font_points), scale);
                                            let cpx = cell_px_of(fonts.metrics(shell.font_points));
                                            let cmd = format!("cd {}", local_path_literal(&dir));
                                            shell.submit_command(&cmd, cols, rows, cpx, false);
                                            dirty = true;
                                        }
                                        HitAction::InsertToken(tok) => {
                                            overlays.popover = None;
                                            shell.editor.enter_vim_insert();
                                            shell.editor.insert_dropped_token(&tok);
                                            popup_engaged = false;
                                            shell.auto_scroll_bottom = true;
                                            shell.refresh_editor_assist(false);
                                            dirty = true;
                                        }
                                        HitAction::InsertLiveHint { replace_start, insert } => {
                                            overlays.popover = None;
                                            shell.editor.enter_vim_insert();
                                            shell.editor.apply_live_hint(replace_start, &insert);
                                            popup_engaged = false;
                                            shell.auto_scroll_bottom = true;
                                            shell.refresh_editor_assist(false);
                                            dirty = true;
                                        }
                                        HitAction::RunCommand(cmd) => {
                                            overlays.popover = None;
                                            let (cols, rows) = grid_for(size, fonts.metrics(shell.font_points), scale);
                                            let cpx = cell_px_of(fonts.metrics(shell.font_points));
                                            shell.submit_command(&cmd, cols, rows, cpx, true);
                                            dirty = true;
                                        }
                                        HitAction::CopyText(txt) => {
                                            copy_to_pasteboard(&txt);
                                        }
                                        HitAction::ResizeAgentSidebar => {
                                            dragging_agent_sidebar = true;
                                            apply_cursor(&mut cur_cursor, CursorKind::ResizeEW);
                                        }
                                        HitAction::SelectAgent(idx) => {
                                            if let Some(hub) = &mut shell.agent_hub {
                                                if idx < hub.agents.len() {
                                                    hub.selected = idx;
                                                    dirty = true;
                                                }
                                            }
                                        }
                                        HitAction::OpenLink { href, base_dir } => {
                                            overlays.popover = None;
                                            let trimmed = href.trim();
                                            if let Some(frag) = trimmed.strip_prefix('#') {
                                                let needle = frag.to_ascii_lowercase();
                                                if let Some(&(_, ay)) = composite_scene
                                                    .anchors
                                                    .iter()
                                                    .rev()
                                                    .find(|(slug, _)| slug == &needle)
                                                {
                                                    let pane_top = tile_layout
                                                        .panes
                                                        .iter()
                                                        .find(|p| p.focused)
                                                        .map_or(TOP_BAR_H, |p| p.rect.y0);
                                                    shell.scroll_y = (shell.scroll_y
                                                        + (ay - (pane_top + 16.0)))
                                                        .max(0.0);
                                                    shell.auto_scroll_bottom = false;
                                                    shell.scroll_to_block = None;
                                                    dirty = true;
                                                }
                                            } else if trimmed.starts_with("http://")
                                                || trimmed.starts_with("https://")
                                                || trimmed.starts_with("mailto:")
                                            {
                                                let mut command = std::process::Command::new("/usr/bin/open");
                                                command.arg(trimmed);
                                                launch_detached(command);
                                            } else if !trimmed.is_empty() {
                                                let path_part =
                                                    trimmed.split('#').next().unwrap_or(trimmed);
                                                let rel = std::path::Path::new(path_part);
                                                let resolved = if rel.is_absolute() {
                                                    rel.to_path_buf()
                                                } else if !base_dir.is_empty() {
                                                    std::path::Path::new(&base_dir).join(rel)
                                                } else {
                                                    std::path::Path::new(shell.cwd()).join(rel)
                                                };
                                                let disp = resolved
                                                    .strip_prefix(shell.cwd())
                                                    .unwrap_or(&resolved)
                                                    .to_string_lossy()
                                                    .into_owned();
                                                let quoted = local_path_literal(&disp);
                                                let cmd = if resolved.is_dir() {
                                                    format!("ls -l {quoted}")
                                                } else {
                                                    format!("open {quoted}")
                                                };
                                                let (cols, rows) = grid_for(size, fonts.metrics(shell.font_points), scale);
                                                let cpx = cell_px_of(fonts.metrics(shell.font_points));
                                                shell.submit_command(&cmd, cols, rows, cpx, false);
                                                dirty = true;
                                            }
                                        }
                                        HitAction::SwitchTab(_)
                                        | HitAction::SwitchTabBranch { .. }
                                        | HitAction::ToggleSidebar
                                        | HitAction::NewTab
                                        | HitAction::CloseTab(_)
                                        | HitAction::SplitPane(_)
                                        | HitAction::NewWindow
                                        | HitAction::FocusPane(_)
                                        | HitAction::ClosePane(_)
                                        | HitAction::ToggleZoomPane(_)
                                        | HitAction::SelectPalette(_)
                                        | HitAction::AgentToggleOffline
                                        | HitAction::AgentReprobeServers
                                        | HitAction::AgentAttachSelected
                                        | HitAction::AgentNewTaskSelected
                                        | HitAction::AgentRequestKill
                                        | HitAction::AgentConfirmKill { .. }
                                        | HitAction::AgentCancelKill => {}
                                    }
                                    continue;
                                }
                                if overlays.popover.is_some() {
                                    overlays.popover = None;
                                    dirty = true;
                                }
                                if shell.active_pty.is_some()
                                    && !shell.pty_fullscreen
                                    && !composite_scene
                                        .inline_pty_rect
                                        .is_some_and(|r| r.contains(x, y))
                                    && shell.set_pty_focus(false)
                                {
                                    dirty = true;
                                }

                                // Click inside the inline composer: enter Insert mode and position/select cursor.
                                if composite_scene.composer_rect.contains(x, y) {
                                    overlays.selection = None;
                                    shell.editor.enter_vim_insert();
                                    let m = fonts.cell_metrics(shell.font_points);
                                    let [ox, oy] = composite_scene.composer_text_origin;
                                    let line_step = (m.ch + 2.0).max(1.0);
                                    let line = ui_index((y - oy).max(0.0) / line_step);
                                    let col = ui_index(((x - ox).max(0.0) + m.cw * 0.45) / m.cw);
                                    let clicks = ev.clickCount();
                                    let shift = ev.modifierFlags().contains(NSEventModifierFlags::Shift);
                                    if clicks >= 3 {
                                        shell.editor.select_all();
                                    } else if clicks == 2 {
                                        shell.editor.select_word_at(line, col);
                                    } else {
                                        shell.editor.set_cursor_at_line_col(line, col, shift);
                                        selecting_composer = true;
                                    }
                                    shell.editor.dismiss_completions();
                                    popup_engaged = false;
                                    dirty = true;
                                    continue;
                                }

                                // Press on any draggable file/folder/crate cell (e.g. `Cargo.lock`): arm drag-to-hotbar.
                                if let Some(payload) = composite_scene.drag_source_at(x, y).cloned() {
                                    pending_drag = Some(PendingDrag {
                                        start_x: x,
                                        start_y: y,
                                        x,
                                        y,
                                        active: false,
                                        over_composer: false,
                                        payload,
                                    });
                                    continue;
                                }

                                // Drag-select (or double/triple click) any rendered block/terminal output text!
                                if !chrome.sidebar_contains(x, y, ui_coord(size.height)) {
                                    shell.editor.selection_anchor = None;
                                    let m = fonts.cell_metrics(shell.font_points);
                                    let clicks = ev.clickCount();
                                    if clicks >= 2 {
                                        if let Some(sel) = select_at_point(
                                            &composite_scene.text_runs,
                                            m,
                                            x,
                                            y,
                                            clicks >= 3,
                                            TOP_BAR_H,
                                        ) {
                                            overlays.selection = Some(offset_selection(sel, 0.0, shell.scroll_y));
                                        } else {
                                            overlays.selection = None;
                                        }
                                        selecting_output = false;
                                    } else {
                                        overlays.selection = Some(TextSelection {
                                            anchor: [x, y + shell.scroll_y],
                                            head: [x, y + shell.scroll_y],
                                        });
                                        selecting_output = true;
                                    }
                                    dirty = true;
                                    continue;
                                }
                            }
                        }
                        NSEventType::MouseMoved if window.isKeyWindow() => {
                            let pt = ev.locationInWindow();
                            let x = ui_coord(pt.x);
                            let y = ui_coord(size.height - pt.y);
                            last_mouse = Some((x, y));
                            // Dia-style peek: resting the pointer on the window's left edge
                            // slides the hidden sidebar in over the content; leaving it slides
                            // it back out.
                            if !sidebar.docked() {
                                let vh = ui_coord(size.height);
                                let inside_y = (0.0..=vh).contains(&y);
                                let peek = if sidebar.peeking() {
                                    inside_y
                                        && (0.0..=chrome.sidebar_w + 16.0).contains(&x)
                                } else {
                                    inside_y && (0.0..=PEEK_EDGE).contains(&x)
                                };
                                if peek != sidebar.peeking() {
                                    sidebar.set_peek(peek, now_s);
                                    dirty = true;
                                }
                            }
                            let in_traffic_lights = chrome.in_traffic_lights(x, y);
                            let near_resize_edge = on_resize_edge(x, y, ui_coord(size.width), ui_coord(size.height));
                            let in_window = x >= 0.0 && y >= 0.0 && x <= ui_coord(size.width) && y <= ui_coord(size.height);
                            let Some(shell) = panes.get(&wm.focused_pane()) else { continue };
                            if in_window && !in_traffic_lights && !near_resize_edge {
                                // Smooth native hover popover tracking:
                                // - For interactive prompt menus (branches/dir/changes), keep alive while
                                //   pointer travels from anchor into the menu.
                                // - For read-only RHS file/folder previews, ONLY keep alive while still over
                                //   the hovered row so gliding up & down switches previews instantaneously!
                                let in_open_popover = overlays.popover.as_ref().is_some_and(|p| {
                                    if p.anchor.contains(x, y) {
                                        return true;
                                    }
                                    // Read-only tooltips and file/folder previews never use a sticky bridge:
                                    // moving off the anchor immediately switches or dismisses!
                                    if matches!(
                                        p.kind,
                                        HoverKind::FilePreview { .. }
                                            | HoverKind::DirPreview { .. }
                                            | HoverKind::FileEntry { .. }
                                            | HoverKind::CommandToken { .. }
                                            | HoverKind::CommandExplain { .. }
                                            | HoverKind::Tooltip { .. }
                                    ) {
                                        return false;
                                    }
                                    if let Some(pr) = composite_scene.popover_rect {
                                        if pr.contains(x, y) {
                                            return true;
                                        }
                                        // Narrow vertical travel bridge strictly between `p.anchor` and `pr`
                                        // (never swallowing adjacent sibling pills like `[R]` or `/src`!).
                                        let gap_x0 = p.anchor.x0 - 2.0;
                                        let gap_x1 = p.anchor.x1 + 2.0;
                                        let gap_y0 = p.anchor.y1.min(pr.y1);
                                        let gap_y1 = p.anchor.y0.max(pr.y0);
                                        if x >= gap_x0 && x <= gap_x1 && y >= gap_y0 && y <= gap_y1 {
                                            let over_other_anchor = composite_scene
                                                .hover_at(x, y)
                                                .is_some_and(|r| r.rect != p.anchor);
                                            if !over_other_anchor {
                                                return true;
                                            }
                                        }
                                    }
                                    false
                                });
                                let can_hover = !(shell.pty_fullscreen && shell.store.is_alternate_screen())
                                    && shell.yazi.is_none()
                                    && shell.agent_hub.is_none()
                                    && shell.editor.reverse_search.is_none()
                                    && shell.editor.completions.is_empty()
                                    && !selecting_composer
                                    && !selecting_output
                                    && pending_drag.is_none()
                                    && dragging_split.is_none();
                                if in_open_popover {
                                    dirty = true;
                                } else if let Some(reg) = can_hover.then(|| composite_scene.hover_at(x, y)).flatten()
                                {
                                    if overlays.popover.as_ref().map_or(true, |cur| cur.anchor != reg.rect) {
                                        let hydrated_kind = match &reg.kind {
                                            HoverKind::FileEntry { full_path, name, icon, git_change, .. } => {
                                                let load = if *git_change {
                                                    load_change_preview
                                                } else {
                                                    load_hover_preview
                                                };
                                                Some(load(std::path::Path::new(full_path), name, *icon, 16))
                                            }
                                            HoverKind::CommandToken { source, token_start, token_end } => {
                                                let path_env = shell
                                                    .store
                                                    .active_state()
                                                    .get_env("PATH")
                                                    .unwrap_or("");
                                                hydrate_command_explain(
                                                    source,
                                                    *token_start,
                                                    *token_end,
                                                    path_env,
                                                    Some(&shell.home),
                                                )
                                            }
                                            HoverKind::Tooltip { .. }
                                            | HoverKind::Directory { .. }
                                            | HoverKind::GitBranch { .. }
                                            | HoverKind::GitChanges { .. }
                                            | HoverKind::GitStashes { .. }
                                            | HoverKind::Toolchains { .. }
                                            | HoverKind::FilePreview { .. }
                                            | HoverKind::DirPreview { .. }
                                            | HoverKind::FolderProcs { .. }
                                            | HoverKind::CommandExplain { .. } => Some(reg.kind.clone()),
                                        };
                                        if let Some(kind) = hydrated_kind {
                                            overlays.popover = Some(ActivePopover {
                                                anchor: reg.rect,
                                                kind,
                                                pinned: false,
                                            });
                                        } else {
                                            overlays.popover = None;
                                        }
                                        dirty = true;
                                    }
                                } else if overlays.popover.as_ref().is_some_and(|p| !p.pinned) {
                                    overlays.popover = None;
                                    dirty = true;
                                }

                                if chrome.sidebar_contains(x, y, ui_coord(size.height)) {
                                    dirty = true;
                                }
                                let hovered_link = if let Some(HitAction::OpenLink { href, .. }) =
                                    composite_scene.hit_test(x, y)
                                {
                                    Some(href)
                                } else {
                                    None
                                };
                                if hovered_link != last_hovered_link {
                                    last_hovered_link = hovered_link;
                                    dirty = true;
                                }

                                // Keep AppKit's `NSThemeFrame` tracking areas in sync on every
                                // `MouseMoved` so native resize-border cursors never linger inset
                                // inside the window, then apply our content cursor on top.
                                app.sendEvent(&ev);
                                let next = cursor_for_point(
                                    &composite_scene,
                                    &tile_layout.handles,
                                    dragging_split,
                                    shell.pty_fullscreen,
                                    pending_drag.as_ref().is_some_and(|d| d.active),
                                    selecting_composer || selecting_output,
                                    x,
                                    y,
                                    ui_coord(size.width),
                                    ui_coord(size.height),
                                );
                                apply_cursor(&mut cur_cursor, next);
                                continue;
                            }
                            if overlays.popover.as_ref().is_some_and(|p| !p.pinned) {
                                overlays.popover = None;
                                dirty = true;
                            }
                            if near_resize_edge || !in_window {
                                // Yield cursor ownership completely to AppKit on the resize border
                                // and outside the window so the first pixel back inside resets it.
                                cur_cursor = None;
                                if !in_window {
                                    last_mouse = None;
                                }
                            } else {
                                // Over traffic lights (inside window, not on resize edge): let
                                // AppKit highlight the buttons and ensure the cursor resets to Arrow.
                                app.sendEvent(&ev);
                                apply_cursor(&mut cur_cursor, CursorKind::Arrow);
                                continue;
                            }
                        }
                        NSEventType::MouseExited => {
                            cur_cursor = None;
                            last_mouse = None;
                        }
                        NSEventType::LeftMouseDragged if window.isKeyWindow() => {
                            let pt = ev.locationInWindow();
                            let x = ui_coord(pt.x);
                            let y = ui_coord(size.height - pt.y);
                            last_mouse = Some((x, y));
                            if let Some(sh) = dragging_split {
                                let ratio = match sh.axis {
                                    SplitAxis::Vertical => {
                                        let w = (sh.parent_rect.x1 - sh.parent_rect.x0).max(1.0);
                                        (x - sh.parent_rect.x0) / w
                                    }
                                    SplitAxis::Horizontal => {
                                        let h = (sh.parent_rect.y1 - sh.parent_rect.y0).max(1.0);
                                        (y - sh.parent_rect.y0) / h
                                    }
                                };
                                if wm.set_split_ratio(sh.split, ratio) {
                                    pty_sizes_dirty = true;
                                    dirty = true;
                                }
                                apply_cursor(
                                    &mut cur_cursor,
                                    match sh.axis {
                                        SplitAxis::Vertical => CursorKind::ResizeEW,
                                        SplitAxis::Horizontal => CursorKind::ResizeNS,
                                    },
                                );
                                continue;
                            }
                            if let Some((block_id, col, col_x0)) = dragging_table_col {
                                let new_w = x - col_x0 + 11.0;
                                if panes.get_mut(&wm.focused_pane())
                                    .is_some_and(|shell| shell.store.set_table_col_width(block_id, col, new_w))
                                {
                                    dirty = true;
                                }
                                apply_cursor(&mut cur_cursor, CursorKind::ResizeEW);
                                continue;
                            }
                            if dragging_agent_sidebar {
                                let pane_rect: HitRect = tile_layout
                                    .panes
                                    .iter()
                                    .find(|p| p.focused)
                                    .map(|p| p.rect.into())
                                    .unwrap_or_else(|| {
                                        HitRect::new(0.0, 0.0, ui_coord(size.width), ui_coord(size.height))
                                    });
                                let pw = (pane_rect.x1 - pane_rect.x0).max(240.0);
                                let ratio = (x - pane_rect.x0) / pw;
                                if panes.get_mut(&wm.focused_pane())
                                    .and_then(|shell| shell.agent_hub.as_mut())
                                    .is_some_and(|hub| hub.set_sidebar_ratio(ratio))
                                {
                                    dirty = true;
                                }
                                apply_cursor(&mut cur_cursor, CursorKind::ResizeEW);
                                continue;
                            }
                            let Some(shell) = panes.get_mut(&wm.focused_pane()) else { continue };
                            if let Some(d) = &mut pending_drag {
                                d.x = x;
                                d.y = y;
                                if !d.active && (x - d.start_x).hypot(y - d.start_y) >= 4.0 {
                                    d.active = true;
                                }
                                if d.active {
                                    let cr = composite_scene.composer_rect;
                                    d.over_composer = cr.contains(x, y)
                                        || (y >= cr.y0 && y <= ui_coord(size.height) && x >= cr.x0 && x <= cr.x1);
                                    apply_cursor(&mut cur_cursor, CursorKind::ClosedHand);
                                    dirty = true;
                                }
                                continue;
                            }
                            if selecting_composer {
                                let m = fonts.cell_metrics(shell.font_points);
                                let [ox, oy] = composite_scene.composer_text_origin;
                                let line_step = (m.ch + 2.0).max(1.0);
                                let line = ui_index((y - oy).max(0.0) / line_step);
                                let col = ui_index(((x - ox).max(0.0) + m.cw * 0.45) / m.cw);
                                shell.editor.set_cursor_at_line_col(line, col, true);
                                apply_cursor(&mut cur_cursor, CursorKind::IBeam);
                                dirty = true;
                                continue;
                            }
                            if selecting_output {
                                if let Some(sel) = &mut overlays.selection {
                                    sel.head = [x, y + shell.scroll_y];
                                }
                                apply_cursor(&mut cur_cursor, CursorKind::IBeam);
                                dirty = true;
                                continue;
                            }
                        }
                        NSEventType::LeftMouseUp => {
                            let pt = ev.locationInWindow();
                            let x = ui_coord(pt.x);
                            let y = ui_coord(size.height - pt.y);
                            last_mouse = Some((x, y));
                            if dragging_table_col.take().is_some() {
                                apply_cursor(&mut cur_cursor, CursorKind::Arrow);
                                continue;
                            }
                            if dragging_agent_sidebar {
                                dragging_agent_sidebar = false;
                                apply_cursor(&mut cur_cursor, CursorKind::Arrow);
                                continue;
                            }
                            if dragging_split.take().is_some() {
                                pty_sizes_dirty = true;
                                dirty = true;
                                let alt_scr = panes
                                    .get(&wm.focused_pane())
                                    .is_some_and(|p| p.pty_fullscreen);
                                let next = cursor_for_point(
                                    &composite_scene,
                                    &tile_layout.handles,
                                    None,
                                    alt_scr,
                                    false,
                                    false,
                                    x,
                                    y,
                                    ui_coord(size.width),
                                    ui_coord(size.height),
                                );
                                apply_cursor(&mut cur_cursor, next);
                                continue;
                            }
                            let Some(shell) = panes.get_mut(&wm.focused_pane()) else { continue };
                            if let Some(d) = pending_drag.take() {
                                let cr = composite_scene.composer_rect;
                                let dropped_in_prompt = cr.contains(x, y)
                                    || (y >= cr.y0 && y <= ui_coord(size.height) && x >= cr.x0 && x <= cr.x1);
                                if d.active && dropped_in_prompt {
                                    shell.editor.enter_vim_insert();
                                    shell.editor.insert_dropped_token(&d.payload.insert_text);
                                    popup_engaged = false;
                                    shell.auto_scroll_bottom = true;
                                    shell.refresh_editor_assist(false);
                                } else if !d.active {
                                    // Simple click (without dragging) on any file/folder opens its full
                                    // structured table / expandable record / rendered preview immediately!
                                    let tok = d.payload.insert_text.as_str();
                                    if !tok.is_empty() {
                                        let is_dir = d.payload.label.ends_with('/')
                                            || composite_scene.hover_at(x, y).is_some_and(|r| {
                                                matches!(
                                                    r.kind,
                                                    HoverKind::FileEntry { is_dir: true, .. }
                                                        | HoverKind::DirPreview { .. }
                                                )
                                            });
                                        let quoted = local_path_literal(tok);
                                        let cmd = if is_dir {
                                            format!("ls -l {quoted}")
                                        } else {
                                            format!("open {quoted}")
                                        };
                                        let (cols, rows) = grid_for(size, fonts.metrics(shell.font_points), scale);
                                        let cpx = cell_px_of(fonts.metrics(shell.font_points));
                                        overlays.popover = None;
                                        shell.submit_command(&cmd, cols, rows, cpx, true);
                                        shell.auto_scroll_bottom = true;
                                    }
                                }
                                let next = cursor_for_point(
                                    &composite_scene,
                                    &tile_layout.handles,
                                    None,
                                    shell.pty_fullscreen,
                                    false,
                                    false,
                                    x,
                                    y,
                                    ui_coord(size.width),
                                    ui_coord(size.height),
                                );
                                apply_cursor(&mut cur_cursor, next);
                                dirty = true;
                                continue;
                            }
                            if selecting_composer {
                                selecting_composer = false;
                                let next = cursor_for_point(
                                    &composite_scene,
                                    &tile_layout.handles,
                                    None,
                                    shell.pty_fullscreen,
                                    false,
                                    false,
                                    x,
                                    y,
                                    ui_coord(size.width),
                                    ui_coord(size.height),
                                );
                                apply_cursor(&mut cur_cursor, next);
                                continue;
                            }
                            if selecting_output {
                                selecting_output = false;
                                if overlays.selection.as_ref().is_some_and(|sel| {
                                    let [ax, ay] = sel.anchor;
                                    let [hx, hy] = sel.head;
                                    (hx - ax).hypot(hy - ay) < 3.0
                                }) {
                                    overlays.selection = None;
                                    dirty = true;
                                }
                                let next = cursor_for_point(
                                    &composite_scene,
                                    &tile_layout.handles,
                                    None,
                                    shell.pty_fullscreen,
                                    false,
                                    false,
                                    x,
                                    y,
                                    ui_coord(size.width),
                                    ui_coord(size.height),
                                );
                                apply_cursor(&mut cur_cursor, next);
                                continue;
                            }
                        }
                        _ => {}
                    }
                    with_window_resize(
                        &window, &layer, &renderer, &wm, &mut panes, &mut fonts,
                        &mut icon_atlas, &mut image_atlas, &mut size, &mut scale, anim_epoch,
                        &mut has_animated_images, &mut tile_layout, &mut composite_scene,
                        &mut sidebar_owners, &mut pty_sizes_dirty, &mut dirty, &mut last_pty_sync, chrome,
                        || app.sendEvent(&ev),
                    );
                }
                with_window_resize(
                    &window, &layer, &renderer, &wm, &mut panes, &mut fonts,
                    &mut icon_atlas, &mut image_atlas, &mut size, &mut scale, anim_epoch,
                    &mut has_animated_images, &mut tile_layout, &mut composite_scene,
                    &mut sidebar_owners, &mut pty_sizes_dirty, &mut dirty, &mut last_pty_sync, chrome,
                    || app.updateWindows(),
                );
            });

            // Run the post-event update and render phase inside its own `autoreleasepool` so
            // AppKit/Foundation temporaries (`window.setTitle`, `NSString`, `NSCursor`, Metal
            // calls) drain every iteration instead of accumulating on the main thread's root pool.
            let should_quit = autoreleasepool(|_| -> bool {
            // Distinguish user-closed window from `Cmd+H` (app hidden) or `Cmd+M` (minimized to Dock)
            // so hiding/minimizing keeps the shell alive and repaints cleanly on unhide.
            let is_hidden_or_min = app.isHidden() || window.isMiniaturized();
            let closed_by_user = !window.isVisible() && !is_hidden_or_min;
            if quit || closed_by_user {
                for pane in panes.values_mut() {
                    if let Some(ap) = pane.active_pty.take() {
                        ap.pty.hangup();
                    }
                }
                return true;
            }
            // Occluded windows (another Space or fully covered) cannot be seen; skip drawing and
            // background folder polling until macOS restores `Visible` so idle instances do not spin.
            let is_occluded = !window
                .occlusionState()
                .contains(NSWindowOcclusionState::Visible);
            let is_not_shown = is_hidden_or_min || is_occluded;
            if is_not_shown {
                was_hidden = true;
            } else if was_hidden {
                was_hidden = false;
                dirty = true;
            }

            // Poll ALL panes in the window so unfocused tiled panes stream git/jobs/PTYs live at 60fps!
            let cur_cli_rev = blaze_shell::cli_spec_driver::spec_revision();
            if cur_cli_rev != last_cli_spec_rev {
                last_cli_spec_rev = cur_cli_rev;
                if let Some(shell) = panes.get_mut(&wm.focused_pane()) {
                    if !shell.editor.text.is_empty() {
                        let was_open = !shell.editor.completions.is_empty() || popup_engaged;
                        shell.refresh_editor_assist(was_open);
                    }
                    // If the user is currently hovering a command token whose `man` / `--help`
                    // probe just completed, re-hydrate the explanation card live!
                    if let Some(pop) = &mut overlays.popover {
                        if let HoverKind::CommandExplain { source, token_start, token_end, .. } =
                                &pop.kind
                        {
                            let path_env = shell.store.active_state().get_env("PATH").unwrap_or("");
                            if let Some(updated) = hydrate_command_explain(
                                source,
                                *token_start,
                                *token_end,
                                path_env,
                                Some(&shell.home),
                            ) {
                                pop.kind = updated;
                            }
                        }
                    }
                    dirty = true;
                }
            }
            let cur_dust_rev = blaze_shell::dust_driver::dust_revision();
            if cur_dust_rev != last_dust_rev {
                last_dust_rev = cur_dust_rev;
                dirty = true;
            }
            let cur_git_meta_rev = blaze_shell::git_meta_driver::git_meta_revision();
            if cur_git_meta_rev != last_git_meta_rev {
                last_git_meta_rev = cur_git_meta_rev;
                dirty = true;
            }
            let cur_remote_rev = blaze_shell::remote_driver::remote_complete_revision();
            if cur_remote_rev != last_remote_rev {
                last_remote_rev = cur_remote_rev;
                if let Some(shell) = panes.get_mut(&wm.focused_pane()) {
                    if !shell.editor.text.is_empty() {
                        let was_open = !shell.editor.completions.is_empty() || popup_engaged;
                        shell.refresh_editor_assist(was_open);
                        dirty = true;
                    }
                }
            }
            let cur_term_rev = term_server.revision();
            if cur_term_rev != last_term_rev {
                last_term_rev = cur_term_rev;
                for pane in panes.values_mut() {
                    pane.refresh_prompt(pane.prompt.last_exit, pane.prompt.last_duration_ms);
                }
                dirty = true;
            }
            let cur_app_icon_rev = blaze_shell::sysmon_driver::app_icon_revision();
            if cur_app_icon_rev != last_app_icon_rev {
                last_app_icon_rev = cur_app_icon_rev;
                dirty = true;
            }
            let cur_agent_probe_rev = blaze_shell::agent_probe::probe_revision();
            if cur_agent_probe_rev != last_agent_probe_rev {
                last_agent_probe_rev = cur_agent_probe_rev;
                for pane in panes.values_mut() {
                    if let Some(hub) = &mut pane.agent_hub {
                        if hub.sync_reachability() {
                            dirty = true;
                        }
                    }
                }
            }
            let cur_fp_rev = blaze_shell::sysmon_driver::folder_proc_revision();
            if !is_not_shown
                && (cur_fp_rev != last_folder_proc_rev
                    || last_folder_poll.elapsed() >= core::time::Duration::from_millis(1200))
            {
                last_folder_proc_rev = cur_fp_rev;
                last_folder_poll = Instant::now();
                let pane_roots = collect_shell_pane_pids(&wm, &panes);
                for pane in panes.values_mut() {
                    let next_fp = blaze_shell::sysmon_driver::poll_folder_procs(
                        &pane.prompt.cwd,
                        &pane_roots,
                    );
                    if pane.prompt.folder_procs != next_fp {
                        pane.prompt.folder_procs = next_fp;
                        dirty = true;
                    }
                }
                if let (Some(HoverKind::FolderProcs { summary }), Some(focused)) = (
                    overlays.popover.as_mut().map(|pop| &mut pop.kind),
                    panes.get(&wm.focused_pane()),
                ) {
                    if focused.prompt.cwd == summary.folder && *summary != focused.prompt.folder_procs {
                        *summary = focused.prompt.folder_procs.clone();
                        dirty = true;
                    }
                }
            }
            // Live ~900ms native telemetry sampling for any running Activity & GPU Monitor (`top`/`btop`).
            for pane in panes.values_mut() {
                if let Some(sid) = pane.active_sysmon.filter(|_| {
                    pane.last_sysmon_tick.elapsed() >= core::time::Duration::from_millis(900)
                }) {
                    pane.last_sysmon_tick = Instant::now();
                    if let Some(BlockBody::SysMon(sm)) = pane.store.block_mut(sid).map(|blk| &mut blk.body) {
                        if sm.running && !sm.engine.paused() {
                            let snap = blaze_shell::sysmon_driver::sample_snapshot(heap.alloc());
                            sm.engine.ingest(snap);
                            let vis = if pane.sysmon_fullscreen {
                                blaze_shell::sysmon_view::visible_rows_for_height(
                                    Some((ui_coord(size.height) - TOP_BAR_H - 12.0).max(200.0)),
                                    true,
                                    sm.filter_focused || !sm.filter_input.is_empty(),
                                )
                            } else {
                                blaze_shell::sysmon_view::INLINE_VISIBLE_ROWS
                            };
                            sm.clamp_selection(vis);
                            dirty = true;
                        }
                    }
                }
            }
            let focused_pid = wm.focused_pane();
            let mut any_running_jobs = false;
            let mut alt_screen_entered: Vec<PaneId> = Vec::new();
            for (&pid, pane) in panes.iter_mut() {
                if let Some((_, summary)) = pane.git_worker.poll()
                    .filter(|(cwd, _)| *cwd == pane.prompt.cwd)
                {
                    if let Some(st) = summary {
                        pane.prompt.git_branch = Some(st.branch.clone());
                        pane.prompt.git_detached = st.detached;
                        pane.prompt.git_status = Some(st);
                    } else {
                        pane.prompt.git_status = None;
                    }
                    dirty = true;
                }

                let pane_m = fonts.metrics(pane.font_points);
                let (cols, rows) = tile_layout
                    .panes
                    .iter()
                    .find(|pl| pl.pane == pid)
                    .map(|pl| grid_for_rect(pl.rect.into(), pane_m, scale))
                    .unwrap_or_else(|| grid_for(size, pane_m, scale));
                if pane.poll_async_jobs(cols, rows, cell_px_of(pane_m)) {
                    dirty = true;
                }
                if pane.running_jobs > 0 {
                    any_running_jobs = true;
                }

                let mut pty_finished: Option<(BlockId, i32, u64)> = None;
                if let Some(ap) = &pane.active_pty {
                    let mut read_chunk = || {
                        let read = ap.pty.read(&mut pty_buf);
                        if let PtyRead::Bytes(n) = read {
                            if let Some(BlockBody::Terminal { term, .. }) =
                                pane.store.block_mut(ap.block_id).map(|blk| &mut blk.body)
                            {
                                let Some(bytes) = pty_buf.get(..n) else {
                                    eprintln!("blaze-shell: invalid PTY read length {n}");
                                    return PtyRead::Closed;
                                };
                                term.feed(bytes);
                                let replies = term.take_replies();
                                if !replies.is_empty() {
                                    ap.pty.write_all(&replies);
                                }
                                let effects = term.take_effects();
                                for eff in effects.iter() {
                                    if let Effect::TitleChanged = *eff {
                                        if pid == focused_pid {
                                            let t = String::from_utf8_lossy(term.title()).into_owned();
                                            window.setTitle(&NSString::from_str(if t.is_empty() {
                                                "blaze-shell"
                                            } else {
                                                &t
                                            }));
                                        }
                                    } else if let Effect::BlazeTermApi(span) = *eff {
                                        let (_mutated, reply) =
                                            term_server.handle_osc_7770(effects.bytes(span));
                                        if let Some(osc_reply) = reply {
                                            ap.pty.write_all(osc_reply.as_bytes());
                                        }
                                    }
                                }
                            }
                            dirty = true;
                        }
                        read
                    };
                    let status = super::poll_pty_frame(
                        || matches!(read_chunk(), PtyRead::Bytes(_)),
                        || ap.pty.try_wait(),
                    );
                    if let Some(code) = status {
                        let ns = u64::try_from(ap.started.elapsed().as_nanos()).unwrap_or(u64::MAX);
                        pty_finished = Some((ap.block_id, code, ns));
                        let drain_deadline = Instant::now() + core::time::Duration::from_millis(15);
                        while Instant::now() < drain_deadline {
                            match read_chunk() {
                                PtyRead::Bytes(_) => {}
                                PtyRead::Closed => break,
                                PtyRead::Nothing => {
                                    std::thread::sleep(core::time::Duration::from_millis(1));
                                }
                            }
                        }
                    }
                }
                if let Some((block_id, code, dur_ns)) = pty_finished {
                    pane.pty_fullscreen = false;
                    pane.pty_focused = false;
                    pane.pty_inline_rows_override = None;
                    pane.active_pty = None;
                    let visible = pane.store.block(block_id).is_some()
                        && pane.store.finish_run(block_id, code, dur_ns, |_| {});
                    if let Some(blk) = pane.store.block_mut(block_id) {
                        if let BlockBody::Terminal { running, exit_code, .. } = &mut blk.body {
                            *running = false;
                            *exit_code = Some(code);
                        }
                    }
                    if pid == focused_pid {
                        window.setTitle(&NSString::from_str("blaze-shell"));
                    }
                    if visible {
                        pane.refresh_prompt(code, dur_ns / 1_000_000);
                    }
                    pane.auto_scroll_bottom = true;
                    pane.alt_screen_settled = None;
                    dirty = true;
                }
                // A program in this pane's PTY just switched to the alternate screen: decide once
                // (below, outside the pane borrow) whether it moves into a pane of its own.
                if pane.dedicated_tui.is_none()
                    && pane.active_pty.as_ref().is_some_and(|ap| {
                        pane.alt_screen_settled != Some(ap.block_id)
                            && pane.store.is_terminal_on_alternate_screen(ap.block_id)
                    })
                {
                    alt_screen_entered.push(pid);
                }
            }
            if let Some(first) = alt_screen_entered.first() {
                let home = panes
                    .get(first)
                    .map(|p| p.home.as_str().to_owned())
                    .unwrap_or_default();
                let cfg = blaze_shell::config::load_cached(&home);
                for origin in alt_screen_entered.drain(..) {
                    let Some(block_id) = panes
                        .get(&origin)
                        .and_then(|p| p.active_pty.as_ref())
                        .map(|ap| ap.block_id)
                    else {
                        continue;
                    };
                    if let Some(bad) = &cfg.alt_screen_rejected {
                        eprintln!(
                            "blaze-shell: [terminal] alt_screen = {:?} in {} is not \"pane\" or \"inline\"; the alternate-screen program in pane {} stays inline",
                            bad.as_str(),
                            blaze_shell::config::config_path(&home).display(),
                            origin.0
                        );
                    } else if cfg.alt_screen == blaze_shell::config::AltScreenPlacement::Pane {
                        match move_alt_screen_to_new_pane(origin, &mut wm, &tile_layout, &mut panes) {
                            Ok(_) => {
                                overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
                                continue;
                            }
                            // Not refused: a background tab cannot be split now, so the move
                            // happens when that tab is active again.
                            Err(AltScreenMoveError::OriginNotInActiveTab) => continue,
                            Err(e) => eprintln!(
                                "blaze-shell: moving the alternate-screen program in pane {} into its own pane: {e}; it stays inline",
                                origin.0
                            ),
                        }
                    }
                    if let Some(p) = panes.get_mut(&origin) {
                        p.alt_screen_settled = Some(block_id);
                    }
                }
            }
            if close_finished_dedicated_panes(&mut wm, &mut panes) {
                overlays.workspace_changed(&mut pty_sizes_dirty, &mut dirty);
            }
            if any_running_jobs && last_running_tick.elapsed().as_millis() >= 80 {
                last_running_tick = Instant::now();
                dirty = true;
            }
            if has_animated_images
                && !is_not_shown
                && last_anim_tick.elapsed().as_millis() >= 15
                && image_atlas.has_ready_animation_frame(
                    u64::try_from(anim_epoch.elapsed().as_millis()).unwrap_or(u64::MAX),
                )
            {
                last_anim_tick = Instant::now();
                dirty = true;
            }

            // Handle window resize, backing scale changes, and `Cmd+`/`Cmd-`/`Cmd+0` zoom.
            let new_size = view.bounds().size;
            let new_scale = window.backingScaleFactor().max(1.0);
            if new_size != size || (new_scale - scale).abs() > f64::EPSILON || zoom_changed {
                if (new_scale - scale).abs() > f64::EPSILON || zoom_changed {
                    scale = new_scale;
                    // A new book holds only the sizes panes use now.
                    fonts = FontBook::new(FONT_POINTS, scale);
                    icon_atlas.rescale(icon_atlas_scale(&panes, scale));
                    image_atlas.set_scale(scale);
                    layer.setContentsScale(scale);
                    zoom_changed = false;
                }
                size = new_size;
                layer.setDrawableSize(drawable_size(size, scale));
                pty_sizes_dirty = true;
                dirty = true;
            }
            if pty_sizes_dirty {
                // Size terminals for where the sidebar is heading, not for each frame of its
                // motion, so programs see one resize per toggle.
                let area = sidebar
                    .settled_chrome(ui_coord(size.width))
                    .content(ui_coord(size.width), ui_coord(size.height));
                let next_tl = wm.layout(area.into(), TILE_GAP);
                sync_pty_sizes(&mut panes, &next_tl, &mut fonts, scale);
                pty_sizes_dirty = false;
            }

            // Ghostty-style eased cursor sweep trail (`DURATION = 0.20s`, `EaseOutCubic`).
            let mut active_trail: Option<CursorTrail> = None;
            if let (Some(prev), Some(t0)) = (trail_prev, trail_start) {
                let p = t0.elapsed().as_secs_f32() / CURSOR_TRAIL_SECS;
                if p < 1.0 {
                    active_trail = Some(CursorTrail { prev_rect: prev, progress: p });
                    dirty = true;
                } else {
                    trail_start = None;
                    trail_prev = None;
                    dirty = true;
                }
            }

            let now_key_window = window.isKeyWindow();
            if now_key_window != was_key_window {
                was_key_window = now_key_window;
                if !now_key_window {
                    cur_cursor = None;
                    last_mouse = None;
                }
                if let Some(pane) = panes.get_mut(&wm.focused_pane()) {
                    if pane.pty_accepts_input() {
                        pane.send_pty_focus_event(now_key_window);
                    }
                }
                dirty = true;
            }
            if dirty && !is_not_shown {
                // Steady non-blinking cursor (matches Ghostty `cursor-style-blink = false`).
                let cursor_vis = window.isKeyWindow();
                let active_drag = pending_drag.as_ref().and_then(|d| {
                    if d.active {
                        Some(ActiveDrag {
                            x: d.x,
                            y: d.y,
                            over_composer: d.over_composer,
                            payload: d.payload.clone(),
                        })
                    } else {
                        None
                    }
                });
                let frame_now = now_ns();
                let mouse_pt = last_mouse.map(|(mx, my)| [mx, my]);
                let (mut scene, next_tl) = build_window_scene(
                    &wm,
                    &mut panes,
                    ui_coord(size.width),
                    ui_coord(size.height),
                    &mut fonts,
                    cursor_vis,
                    frame_now,
                    active_drag.as_ref(),
                    active_trail,
                    overlays.selection,
                    overlays.popover.as_ref(),
                    mouse_pt,
                    overlays.nav,
                    dragging_split,
                    command_palette.as_ref(),
                    chrome,
                );
                tile_layout = next_tl;

                if let Some(fb) = &mut find_bar {
                    let find_points = focused_font_points(&wm, &panes);
                    let active_hit = apply_find_overlay_at(
                        &mut scene,
                        fb,
                        size,
                        &mut fonts,
                        find_points,
                        cursor_vis,
                        mouse_pt,
                    );
                    if find_needs_scroll {
                        find_needs_scroll = false;
                        if let Some(fm) = active_hit {
                            let delta = blaze_shell::find::scroll_delta_for_match(
                                &fm,
                                TOP_BAR_H,
                                ui_coord(size.height),
                            );
                            if delta.abs() > 1.0 {
                                if let Some(pane) = panes.get_mut(&wm.focused_pane()) {
                                    let max_scroll = (scene.total_content_height
                                        - scene.scroll_viewport_height)
                                        .max(0.0);
                                    pane.auto_scroll_bottom = false;
                                    pane.scroll_y = (pane.scroll_y + delta).clamp(0.0, max_scroll);
                                    let (mut rescene, next_tl2) = build_window_scene(
                                        &wm,
                                        &mut panes,
                                        ui_coord(size.width),
                                        ui_coord(size.height),
                                        &mut fonts,
                                        cursor_vis,
                                        frame_now,
                                        active_drag.as_ref(),
                                        active_trail,
                                        overlays.selection,
                                        overlays.popover.as_ref(),
                                        mouse_pt,
                                        overlays.nav,
                                        dragging_split,
                                        command_palette.as_ref(),
                                        chrome,
                                    );
                                    apply_find_overlay_at(
                                        &mut rescene,
                                        fb,
                                        size,
                                        &mut fonts,
                                        find_points,
                                        cursor_vis,
                                        mouse_pt,
                                    );
                                    scene = rescene;
                                    tile_layout = next_tl2;
                                }
                            }
                        }
                    }
                }

                // Detect significant cursor jump to trigger Ghostty eased sweep trail!
                if let (Some(prev), Some(curr)) = (last_cursor_rect, scene.cursor_rect) {
                    let [px, py, pw, ph] = prev;
                    let [x, y, w, h] = curr;
                    let dx = (x + w * 0.5) - (px + pw * 0.5);
                    let dy = (y + h * 0.5) - (py + ph * 0.5);
                    if dx.hypot(dy) > 10.0 {
                        trail_prev = Some(prev);
                        trail_start = Some(Instant::now());
                    }
                }
                last_cursor_rect = scene.cursor_rect;
                has_animated_images = with_frame(
                    &scene, size, scale, Some(anim_epoch), &renderer,
                    (&mut fonts, &mut icon_atlas, &mut image_atlas),
                    |frame| renderer.draw(&layer, frame),
                ).1;
                if !first_frame_drawn {
                    first_frame_drawn = true;
                    startup.mark("first frame");
                }
                clear_draw_data(&mut scene);
                composite_scene = scene;
                remember_sidebar_owners(&mut sidebar_owners, &wm);
                if let Some((mx, my)) = last_mouse {
                    if cur_cursor.is_some()
                        && window.isKeyWindow()
                        && mx >= 0.0
                        && my >= 0.0
                        && mx <= ui_coord(size.width)
                        && my <= ui_coord(size.height)
                        && !chrome.in_traffic_lights(mx, my)
                        && !on_resize_edge(mx, my, ui_coord(size.width), ui_coord(size.height))
                    {
                        let alt_scr = panes
                            .get(&wm.focused_pane())
                            .is_some_and(|p| p.pty_fullscreen);
                        let next = cursor_for_point(
                            &composite_scene,
                            &tile_layout.handles,
                            dragging_split,
                            alt_scr,
                            pending_drag.as_ref().is_some_and(|d| d.active),
                            selecting_composer || selecting_output,
                            mx,
                            my,
                            ui_coord(size.width),
                            ui_coord(size.height),
                        );
                        apply_cursor(&mut cur_cursor, next);
                    }
                }
                dirty = trail_start.is_some();
            }
            false
            });
            if should_quit {
                break;
            }
        }
        term_server.shutdown();
    }
}
