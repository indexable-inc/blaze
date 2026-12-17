//! One trusted Windows ARM64 guest per served child. Only the parent supplies
//! code, inline, over the private channel. There is no warm image, native
//! library, host table, live editing, profiling or second guest in this process.

use std::io::Write as _;
use std::thread::JoinHandle;
use std::time::Duration;

use blaze_code::record::Symbol;
use blaze_core::linked::channel::{Channel, Message, WINDOWS_CHANNEL_VAR, Write};
use blaze_core::wait::{Clock, Deadline, Monotonic};
use blaze_launch::wire::run::{Down, WindowsTestOutcome};
use blaze_launch::wire::{LONGEST_FRAME, RecordId, split};
use blaze_launch::{Tier, WINDOWS_ENTRY_VAR};
use blaze_launch_rt::run_mode::{
    Dlsym, InProcessBridge, InProcessHanded, InProcessRecv, LauncherOwn, RecordSource, RunModeError,
    run_in_process,
};
use blaze_own::SharedAlloc;

type NoHost = fn() -> Result<((), ()), &'static str>;

pub(super) fn requested() -> bool {
    std::env::var_os(WINDOWS_ENTRY_VAR).is_some() || std::env::var_os(WINDOWS_CHANNEL_VAR).is_some()
}

fn entry(token: &str) -> Result<(Symbol, InProcessHanded<NoHost>), &'static str> {
    let (hex, form) = if let Some(hex) = token.strip_prefix("v1:c:") {
        (hex, InProcessHanded::CMain)
    } else if let Some(hex) = token.strip_prefix("v1:u:") {
        (hex, InProcessHanded::Unit)
    } else if let Some(fields) = token.strip_prefix("v1:tu:").or_else(|| token.strip_prefix("v1:tc:")) {
        let (hex, personality) = fields.split_once(':').ok_or("missing Windows test personality")?;
        let key = blaze_hex::decode_lower_array::<32>(personality.as_bytes())
            .map_err(|_| "invalid Windows test personality")?;
        (hex, InProcessHanded::WindowsTest { personality: Symbol(key), unit: token.starts_with("v1:tu:") })
    } else {
        return Err("unsupported Windows guest version or entry form");
    };
    let symbol = blaze_hex::decode_lower_array::<32>(hex.as_bytes()).map_err(|_| "invalid Windows entry symbol")?;
    Ok((Symbol(symbol), form))
}

struct InlineOnly;

impl blaze_launch_rt::native_lib::RecordFiles for InlineOnly {
    fn folder(&self) -> &[u8] { b"" }
}

impl RecordSource for InlineOnly {
    fn bytes(&self, _: RecordId) -> Result<&[u8], RunModeError> {
        Err(RunModeError::NotBuilt { what: "external record in the Windows served launcher" })
    }
}

fn check(frame: &[u8]) -> Result<(), String> {
    let (_, message) = Down::decode(frame).map_err(|why| why.to_string())?;
    match message {
        Down::Declare { .. } | Down::Bytes { .. } | Down::Data { .. } | Down::Failed { .. }
        | Down::Publish { tier: Tier::Zero, .. } | Down::Positioned { tier: Tier::Zero, .. }
        | Down::RustArm64SehV1 { .. } => Ok(()),
        Down::ThreadLocals { descriptor, .. } if descriptor.0 == blaze_code::tls::windows_hosted_descriptor().0 => Ok(()),
        Down::ThreadLocals { .. } => Err("expected the Windows hosted TLS descriptor".into()),
        Down::Personality { .. } => Err("Windows guests require the pinned Rust ARM64 SEH ABI".into()),
        Down::Native { .. } => Err("Windows served guests cannot load native records".into()),
        _ => Err("unsupported Windows guest hooks, promotion or hot patch".into()),
    }
}

/// One owner pumps both directions. A read may contain a partial frame or
/// several frames. Alternate short writes and reads even under backpressure.
/// The idle wait is only for detecting a closed peer during user computation.
fn relay(
    channel: &mut Channel,
    bridge: &InProcessBridge,
    guest: &JoinHandle<Result<WindowsTestOutcome, String>>,
) -> Result<(), String> {
    let clock = Monotonic::new();
    let alloc = SharedAlloc::global().local();
    let mut up = blaze_own::Vec::new_in(alloc);
    let mut down = blaze_own::Vec::new_in(alloc);
    let mut sent = 0;
    let mut idle = Duration::ZERO;
    loop {
        if sent == up.len() {
            up.clear();
            sent = 0;
            match bridge.recv_into(&mut up, idle) {
                InProcessRecv::Closed => return Ok(()),
                InProcessRecv::TimedOut if guest.is_finished() => return Ok(()),
                InProcessRecv::TimedOut | InProcessRecv::Bytes(_) => {}
            }
        }
        let mut progress = false;
        if sent < up.len() {
            let deadline = Deadline::after(clock.now(), Duration::from_millis(2));
            if let Write::Bytes(n) = channel.send_some(&up[sent..], deadline, &clock).map_err(|why| why.to_string())? {
                sent += n;
                progress = n != 0;
            }
        }
        let before = down.len();
        match channel.recv_message(&mut down, LONGEST_FRAME, Deadline::PASSED, &clock).map_err(|why| why.to_string())? {
            Message::Closed => return Err("Windows launcher parent disconnected".into()),
            Message::Deadline => progress |= down.len() != before,
            Message::Whole { len } => {
                let Some((frame, used)) = split(&down).map_err(|why| why.to_string())? else {
                    return Err("incomplete Windows guest frame".into());
                };
                if used != len {
                    return Err("Windows guest frame length mismatch".into());
                }
                check(frame)?;
                if !bridge.send_to_guest(&down[..len]) {
                    return Err("Windows guest stopped before receiving its reply".into());
                }
                down.copy_within(len.., 0);
                down.truncate(down.len() - len);
                progress = true;
            }
        }
        idle = if progress { Duration::ZERO } else { (idle + Duration::from_millis(1)).min(Duration::from_millis(20)) };
    }
}

fn execute() -> Result<i32, String> {
    let token = std::env::var(WINDOWS_ENTRY_VAR).map_err(|_| "missing Windows guest entry")?;
    let channel = std::env::var(WINDOWS_CHANNEL_VAR).map_err(|_| "missing Windows launcher channel")?;
    // SAFETY: launcher startup is still single-threaded. Neither token is
    // guest configuration, and a guest subprocess must never reuse them.
    unsafe {
        std::env::remove_var(WINDOWS_ENTRY_VAR);
        std::env::remove_var(WINDOWS_CHANNEL_VAR);
    }
    let (symbol, handed) = entry(&token)?;
    let test = matches!(&handed, InProcessHanded::WindowsTest { .. });
    let mut channel = Channel::from_inherited(&channel).map_err(|why| why.to_string())?;
    // No launcher switches on the command line. Windows std reads it directly,
    // while a C main gets the same argument vector from run_in_process.
    let argv = std::env::args_os().map(|arg| arg.into_string().map_err(|_| "non-Unicode Windows guest argument"))
        .collect::<Result<Vec<_>, _>>()?;
    let bridge = InProcessBridge::new().map_err(|_| "could not allocate Windows guest bridge")?;
    let link = std::sync::Arc::clone(&bridge);
    let guest = std::thread::Builder::new().spawn(move || {
        let args = argv.iter().map(String::as_str).collect::<Vec<_>>();
        match run_in_process::<_, _, NoHost, (), ()>(
            &link, &InlineOnly, symbol, None, None, &args, handed, LauncherOwn::new(Dlsym), SharedAlloc::global(),
        ) {
            Ok(status) => Ok(WindowsTestOutcome::Returned(status)),
            Err(RunModeError::Unwound) => Ok(WindowsTestOutcome::Panicked),
            Err(why) => Err(why.to_string()),
        }
    }).map_err(|why| why.to_string())?;
    if let Err(why) = relay(&mut channel, &bridge, &guest) {
        // A running guest may be blocked on a stub or computing indefinitely.
        // Never unwind its owning process or wait for it after losing the parent.
        let _ = writeln!(std::io::stderr(), "blaze-launcher: {why}");
        bridge.request_stop();
        use blaze_sys::windows::threading::{get_current_process, terminate_process};
        let _ = terminate_process(get_current_process(), 127);
        std::process::abort();
    }
    let result = guest.join().map_err(|_| "Windows guest runner panicked")?;
    if let Some(why) = bridge.take_runtime_error() {
        return Err(why);
    }
    let outcome = result?;
    // The parent owns the test deadline. The relay has already drained every
    // guest message and no thread can append a Need after this final frame.
    if test {
        channel.send(&outcome.frame(), Deadline::NEVER, &Monotonic::new()).map_err(|why| why.to_string())?;
    }
    Ok(outcome.status())
}

pub(super) fn run() -> ! {
    blaze_core::wait::choose(blaze_core::wait::Waits::Direct);
    match execute() {
        Ok(status) => std::process::exit(status),
        Err(why) => {
            let _ = writeln!(std::io::stderr(), "blaze-launcher: {why}");
            std::process::exit(127);
        }
    }
}

#[test]
fn windows_test_entry_requires_both_symbols() {
    let symbol = "01".repeat(32);
    let cookie = "ab".repeat(32);
    for (form, want_unit) in [("tu", true), ("tc", false)] {
        let token = format!("v1:{form}:{symbol}:{cookie}");
        let (entry_symbol, handed) = entry(&token).expect("complete test token");
        assert_eq!(entry_symbol, Symbol([1; 32]));
        assert!(matches!(handed, InProcessHanded::WindowsTest { personality, unit }
            if personality == Symbol([0xab; 32]) && unit == want_unit));
        assert!(entry(&format!("v1:{form}:{symbol}")).is_err());
        assert!(entry(&format!("{token}:more")).is_err());
    }
    assert!(entry(&format!("v1:c:{symbol}:{cookie}")).is_err());
    assert!(matches!(entry(&format!("v1:u:{symbol}")), Ok((_, InProcessHanded::Unit))));
}
