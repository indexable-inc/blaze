//! Nanoseconds a call for each strategy of `blaze_sys::macos_kernel` (a measured experiment;
//! the default stays `Public`).
//!
//! Each case runs N iterations hot, seven times, and the best run is printed (the least
//! disturbed by interrupts and other work). Timing is std's `Instant` (an example may use std;
//! on macOS it is `mach_absolute_time`), read only around a run, never inside the loop. Nothing
//! is allocated in a timed loop: buffers, descriptors and the word are made before it.
//!
//! `Trap` traps only getpid, read, pread and close (and write); its open, fstat, clock and
//! wait/wake rows are `Kernel`'s forms (fstat `Public`'s), so those rows measure the same code.

#![forbid(unsafe_code)]
#![expect(clippy::print_stdout, reason = "an example prints its measurements")]

#[cfg(target_os = "macos")]
fn main() -> Result<(), Box<dyn std::error::Error>> {
    macos::main()
}

#[cfg(not(target_os = "macos"))]
fn main() {
    println!("cost: the strategies of blaze_sys::macos_kernel are macOS only");
}

#[cfg(target_os = "macos")]
mod macos {
    use std::{error::Error, hint::black_box, io::Write, sync::atomic::AtomicU32, time::Instant};

    use blaze_sys::{
        Errno, Path,
        macos_facts::MacFacts,
        macos_kernel::{Calls, Kernel, MachTime, Public},
        posix::io::{OpenFlags, OwnedFd},
    };

    /// Runs taken of each case; the best is printed.
    const RUNS: usize = 7;

    /// The cases, in the table's order.
    const CASES: [&str; 7] = [
        "getpid",
        "read 1 B /dev/zero",
        "pread 4 KiB warm",
        "open+close",
        "fstat",
        "clock",
        "wake (none) + wait (differs)",
    ];

    /// The best of [`RUNS`] runs of `iterations` calls of `body`, in nanoseconds a call.
    fn best(iterations: u32, mut body: impl FnMut() -> Result<(), Errno>) -> Result<f64, Errno> {
        if iterations == 0 {
            return Err(Errno::Inval);
        }
        // One run to warm caches, branch predictors and the cold table's first lookup.
        for _ in 0..iterations.min(1000) {
            body()?;
        }
        let mut least = f64::INFINITY;
        for _ in 0..RUNS {
            let start = Instant::now();
            for _ in 0..iterations {
                body()?;
            }
            let per = start.elapsed().as_secs_f64() * 1e9 / f64::from(iterations);
            least = least.min(per);
        }
        Ok(least)
    }

    /// What one strategy's cases are measured on, made before any timing.
    struct Fixture {
        zero: OwnedFd,
        warm: OwnedFd,
        warm_path: std::ffi::CString,
    }

    fn fixture(warm_path: &std::path::Path) -> Result<Fixture, Box<dyn Error>> {
        let warm_path = std::ffi::CString::new(warm_path.as_os_str().as_encoded_bytes())?;
        let zero = Public.open(Path::new(c"/dev/zero"), OpenFlags::READ, 0)?;
        let warm = Public.open(Path::new(&warm_path), OpenFlags::READ, 0)?;
        let mut page = [0u8; 4096];
        // Read once, so the page is in the cache before any timing.
        if Public.pread(warm.fd(), &mut page, 0)? != page.len() {
            return Err("short read of the warm file".into());
        }
        Ok(Fixture { zero, warm, warm_path })
    }

    /// Nanoseconds a call of each case for `calls`.
    fn measure<C: Calls>(calls: &C, fixture: &Fixture, facts: &MacFacts) -> Result<[f64; 7], Errno> {
        let mut one = [0u8; 1];
        let mut page = [0u8; 4096];
        let word = AtomicU32::new(1);
        let path = Path::new(&fixture.warm_path);
        // One deadline for every wait: the value differs, so none blocks.
        let deadline = MachTime::now().after(60_000_000_000, facts.timebase);
        Ok([
            best(1_000_000, || {
                black_box(calls.getpid());
                Ok(())
            })?,
            best(200_000, || {
                black_box(calls.read(fixture.zero.fd(), &mut one))?;
                Ok(())
            })?,
            best(200_000, || {
                black_box(calls.pread(fixture.warm.fd(), &mut page, 0))?;
                Ok(())
            })?,
            best(20_000, || {
                let fd = calls.open(path, OpenFlags::READ, 0)?;
                calls.close(fd)
            })?,
            best(200_000, || {
                black_box(calls.fstat(fixture.warm.fd()))?;
                Ok(())
            })?,
            best(1_000_000, || {
                black_box(calls.now_ns())?;
                Ok(())
            })?,
            best(200_000, || {
                assert!(!calls.wake(&word)?, "no thread waits on the private word");
                calls.wait(&word, 2, deadline)
            })?,
        ])
    }

    pub(super) fn main() -> Result<(), Box<dyn Error>> {
        let facts = MacFacts::probe()?;
        let path = std::env::temp_dir().join(format!("blaze-sys-cost-{}", std::process::id()));
        let mut file = std::fs::File::create_new(&path)?;
        let result = file.write_all(&[0x5au8; 4096]);
        drop(file);
        let measured = match result {
            Ok(()) => fixture(&path).and_then(|fixture| report(&facts, &fixture)),
            Err(error) => Err(error.into()),
        };
        match (measured, std::fs::remove_file(&path)) {
            (result, Ok(())) => result,
            (Ok(()), Err(error)) => Err(error.into()),
            (Err(error), Err(cleanup)) => Err(format!("{error}; removing {} failed: {cleanup}", path.display()).into()),
        }
    }

    fn report(facts: &MacFacts, fixture: &Fixture) -> Result<(), Box<dyn Error>> {
        let public = measure(&Public, fixture, facts)?;
        let kernel = measure(&Kernel::new(facts)?, fixture, facts)?;
        #[cfg(target_arch = "aarch64")]
        let trap = Some(measure(&blaze_sys::macos_kernel::Trap::new(facts)?, fixture, facts)?);
        #[cfg(not(target_arch = "aarch64"))]
        let trap: Option<[f64; 7]> = None;

        println!("{facts}");
        println!("timing: std::time::Instant, best of {RUNS} hot runs");
        println!("{:<30} | {:>10} | {:>10} | {:>10} | macOS", "case", "Public ns", "Kernel ns", "Trap ns");
        println!("{:-<30}-|-{:->10}-|-{:->10}-|-{:->10}-|------", "", "", "", "");
        for (at, case) in CASES.iter().enumerate() {
            let trap = match trap {
                Some(trap) => format!("{:.1}", trap[at]),
                None => "-".to_owned(),
            };
            println!("{case:<30} | {:>10.1} | {:>10.1} | {trap:>10} | {}", public[at], kernel[at], facts.os);
        }
        Ok(())
    }
}
