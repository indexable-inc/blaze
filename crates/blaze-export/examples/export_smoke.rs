//! The run test of `blaze export` on the host: the tiny program (`main` calls `second`, which
//! returns 42, then calls the C library's `exit` with it) exported for this machine, written to a
//! fresh temporary folder, marked executable, and started as a child with a 10 s deadline. Run:
//!
//! ```text
//! cargo run -p blaze-export --example export_smoke
//! ```
//!
//! Expected line: `exported file exited with status 42`. On macOS this is the proof that the
//! load commands, the chained fixups and the ad-hoc signature are what the kernel and dyld
//! accept (the facts `macho.rs` marks "to verify"); on Linux arm64, that `ld.so` takes the ELF.
//!
//! An example is the edge, a driver: it names the process clock, the file system and the
//! process launcher through `std`. bstd starts a child and waits for it by a deadline
//! (`Host::spawner`, `Spawner::start_linked`, `Linked::wait_until`), but it cannot yet set a
//! written file's execute bit nor say a granted folder's path on the host for the child's
//! `program`, so the move to `#[bstd::main]` waits on those two. The library it drives is
//! sans-IO.

#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::host_glue]

use core::fmt::{self, Write as _};
use std::process::ExitCode;

use blaze_code::record::{Space, Symbol, Target};
use blaze_export::{Entry, Exported, Panic, Platform, RecordFunction, RecordsProgramIn, Tier, export_records};
use blaze_own::{Alloc, DropWith, FixedString, LinearGuard, cap::Vec};
use blaze_tier::record::{BasicDeclares, Emitted, RecordBytes, RecordView, Reloc, RelocKind, declare, encoded, read as read_rec, seal};

struct Report<'a>(&'a Exported);

impl fmt::Display for Report<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.report(out)
    }
}

fn rec<'a>(code: &[u32], sites: &[(u32, Target)], outside: &[(u32, &str)], alloc: Alloc<'a>) -> RecordBytes<'a> {
    let mut r = Emitted::new_in(alloc);
    with alloc = alloc {
        for &inst in code {
            r.code.extend_from_slice(&inst.to_le_bytes());
        }
        for &(at, target) in sites {
            let index = r.target(target);
            r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target: index, addend: 0 });
            r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: index, addend: 0 });
        }
        for &(at, name) in outside {
            let index = r.outside(name);
            r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target: index, addend: 0 });
            r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: index, addend: 0 });
        }
    }
    if let Err(error) = declare(&mut r, &BasicDeclares) {
        panic!("the smoke program's record failed declare: {error}");
    }
    match seal(r) {
        Ok(sealed) => encoded(&sealed, alloc),
        Err(error) => panic!("the smoke program's record is not a record: {error}"),
    }
}

/// The platform this example was built for (it runs where it was built).
const fn host() -> Option<Platform> {
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        Some(Platform::MacosArm64)
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        Some(Platform::LinuxArm64)
    } else {
        None
    }
}

fn main() -> ExitCode {
    let Some(platform) = host() else {
        eprintln!("export_smoke: this host is not arm64 macOS or arm64 Linux; nothing to run");
        return ExitCode::FAILURE;
    };
    // An entry that takes no grant yet (a plain `fn main`): the run's memory is one frame
    // taken from the OS here and handed down.
    let frame = match blaze_mem::Frame::with_reserve(1 << 30, blaze_mem::Tag::Other) {
        Ok(frame) => frame,
        Err(error) => {
            eprintln!("export_smoke: reserving entry frame: {error}");
            return ExitCode::FAILURE;
        }
    };
    let alloc = Alloc::of(&frame);
    let func = |name: &str| Target { space: Space::Func, symbol: Symbol::of_name(name) };
    // stp x29, x30, [sp, #-16]!; mov x29, sp; call second; call exit; ldp; ret.
    let main = rec(
        &[
            0xA9BF_7BFD, 0x9100_03FD, 0x9000_0010, 0xF940_0210, 0xD63F_0200, 0x9000_0010, 0xF940_0210, 0xD63F_0200, 0xA8C1_7BFD,
            0xD65F_03C0,
        ],
        &[(8, func("second"))],
        &[(20, "exit")],
        alloc,
    );
    // mov w0, #42; ret.
    let second = rec(&[0x5280_0540, 0xD65F_03C0], &[], &[], alloc);
    fn read(bytes: &[u8]) -> RecordView<'_> {
        match read_rec(bytes) {
            Ok(view) => view,
            Err(error) => panic!("the smoke program's record does not read: {error}"),
        }
    }
    let functions = [
        RecordFunction { symbol: Symbol::of_name("main"), record: read(main.as_slice()), tier: Tier::Fast },
        RecordFunction { symbol: Symbol::of_name("second"), record: read(second.as_slice()), tier: Tier::Fast },
    ];
    let program = RecordsProgramIn {
        name: "export-smoke",
        functions: &functions,
        data: &[],
        entry: Entry::CMain { main: Symbol::of_name("main") },
        panic: Panic::Unwind,
        personality: None,
        tls: None,
        profile: None,
        natives: None,
        exports: &[],
        inits: &[],
        bootstrap_init: None,
        symbol_names: &[],
        producer: None,
    };
    let mut file = LinearGuard::new(Vec::new(), move |bytes: Vec<u8>| bytes.drop_with(alloc));
    let exported = match with alloc = alloc { export_records(&program, platform, &mut file) } {
        Ok(exported) => exported,
        Err(error) => {
            eprintln!("export_smoke: {error}");
            return ExitCode::FAILURE;
        }
    };
    print!("{}", Report(&exported));
    let mut folder = FixedString::<64>::new();
    if write!(&mut folder, "blaze-export-smoke-{}", std::process::id()).is_err() {
        eprintln!("export_smoke: temporary folder name too long");
        return ExitCode::FAILURE;
    }
    let dir = std::env::temp_dir().join(folder.as_str());
    #[cfg(not(unix))]
    {
        eprintln!("export_smoke: cannot launch {} on this platform", dir.display());
        ExitCode::FAILURE
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt as _;
        if let Err(error) = std::fs::DirBuilder::new().mode(0o700).create(&dir) {
            eprintln!("export_smoke: creating {}: {error}", dir.display());
            return ExitCode::FAILURE;
        }
        let result = launch(&dir.join("export-smoke"), &file);
        if let Err(error) = std::fs::remove_dir_all(&dir) {
            eprintln!("export_smoke: removing {}: {error}", dir.display());
            return ExitCode::FAILURE;
        }
        result
    }
}

#[cfg(unix)]
fn launch(path: &std::path::Path, file: &[u8]) -> ExitCode {
    use std::io::Write as _;
    use std::os::unix::fs::PermissionsExt as _;
    use std::process::Command;
    use std::time::{Duration, Instant};

    const DEADLINE: Duration = Duration::from_secs(10);
    let written = std::fs::File::create_new(path)
        .and_then(|mut f| f.write_all(file).map(|()| f))
        .and_then(|f| f.set_permissions(std::fs::Permissions::from_mode(0o755)));
    if let Err(error) = written {
        eprintln!("export_smoke: writing {}: {error}", path.display());
        return ExitCode::FAILURE;
    }
    let mut child = match Command::new(path).spawn() {
        Ok(child) => child,
        Err(error) => {
            eprintln!("export_smoke: starting {}: {error}", path.display());
            return ExitCode::FAILURE;
        }
    };
    let started = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break Some(status),
            Ok(None) if started.elapsed() > DEADLINE => {
                eprintln!("export_smoke: {} ran past its {DEADLINE:?} deadline", path.display());
                break None;
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(5)),
            Err(error) => {
                eprintln!("export_smoke: waiting for {}: {error}", path.display());
                break None;
            }
        }
    };
    let Some(status) = status else {
        if let Err(error) = child.kill().and_then(|()| child.wait()) {
            eprintln!("export_smoke: stopping and reaping {}: {error}", path.display());
        }
        return ExitCode::FAILURE;
    };
    match status.code() {
        Some(42) => {
            println!("exported file exited with status 42");
            ExitCode::SUCCESS
        }
        code => {
            // A signal (SIGKILL from the kernel for a bad signature, SIGSEGV, SIGBUS) has no code.
            use std::os::unix::process::ExitStatusExt as _;
            eprintln!("export_smoke: the exported file ended with code {code:?}, signal {:?}; wanted status 42", status.signal());
            ExitCode::FAILURE
        }
    }
}
