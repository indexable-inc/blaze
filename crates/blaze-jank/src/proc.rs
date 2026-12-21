//! Process, clock, filesystem and ordered worker helpers for the CLI.

use std::{
    fs,
    io::{Read, Write as _},
    path::Path,
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

pub(crate) struct Ran {
    pub(crate) status: i32,
    pub(crate) stdout: Vec<u8>,
    pub(crate) stderr: Vec<u8>,
}

impl Ran {
    pub(crate) fn err(&self) -> String {
        String::from_utf8_lossy(&self.stderr).into_owned()
    }
}

// Read both pipes concurrently. Refuse oversize output instead of treating
// a partial git diff as evidence that the remaining functions are untouched.
fn drain(pipe: impl Read + Send + 'static) -> thread::JoinHandle<Result<Vec<u8>, String>> {
    thread::spawn(move || {
        const MAX: usize = 64 << 20;
        let mut bytes = Vec::new();
        pipe.take(u64::try_from(MAX).map_err(|_| "output limit exceeds u64")? + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        if bytes.len() > MAX {
            return Err(format!("output exceeds {MAX} bytes"));
        }
        Ok(bytes)
    })
}

pub(crate) fn run_within(
    argv: &[&str],
    cwd: &Path,
    limit: Duration,
) -> Result<Option<Ran>, String> {
    run_with_input(argv, cwd, limit, Stdio::null())
}

pub(crate) fn run_with_input(
    argv: &[&str],
    cwd: &Path,
    limit: Duration,
    input: Stdio,
) -> Result<Option<Ran>, String> {
    let (program, args) = argv.split_first().ok_or("no program to run")?;
    let start = Instant::now();
    let mut command = Command::new(program);
    if *program == "git" {
        // Let Git change directories so the launcher can use posix_spawn.
        command.arg("-C").arg(cwd);
        // A caller may itself be a hook. Keep repository selection local
        // to cwd, especially for the scratch repo made by selftest.
        for key in [
            "GIT_DIR",
            "GIT_WORK_TREE",
            "GIT_COMMON_DIR",
            "GIT_INDEX_FILE",
            "GIT_OBJECT_DIRECTORY",
            "GIT_ALTERNATE_OBJECT_DIRECTORIES",
            "GIT_NAMESPACE",
            "GIT_PREFIX",
            "GIT_SHALLOW_FILE",
            "GIT_GRAFT_FILE",
            // Hooks also inherit the parent Git command's -c overrides,
            // including core.worktree and core.bare.
            "GIT_CONFIG_PARAMETERS",
            "GIT_CONFIG_COUNT",
            "GIT_IMPLICIT_WORK_TREE",
            // Git gives GIT_DIFF_OPTS precedence over --unified=0. Context
            // lines would then be counted as edits by the hunk parser.
            "GIT_DIFF_OPTS",
            // The history filters use Git's default *.rs / *.bl pathspecs.
            "GIT_LITERAL_PATHSPECS",
            "GIT_GLOB_PATHSPECS",
            "GIT_NOGLOB_PATHSPECS",
            "GIT_ICASE_PATHSPECS",
        ] {
            command.env_remove(key);
        }
    } else {
        command.current_dir(cwd);
    }
    let mut child = command
        .args(args)
        .stdin(input)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("{program} did not start in {}: {e}", cwd.display()))?;
    let stdout = drain(child.stdout.take().ok_or("missing stdout pipe")?);
    let stderr = drain(child.stderr.take().ok_or("missing stderr pipe")?);

    // A descendant can inherit an open pipe after the direct child exits.
    // Keep the deadline active until both readers have completed.
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) if stdout.is_finished() && stderr.is_finished() => break status,
            Ok(Some(_)) | Ok(None) => (),
            Err(e) => {
                drop(child.kill());
                drop(child.wait());
                return Err(format!("waiting for {program}: {e}"));
            }
        }
        let left = limit.saturating_sub(start.elapsed());
        if left.is_zero() {
            drop(child.kill());
            drop(child.wait());
            return Ok(None);
        }
        thread::sleep(left.min(Duration::from_millis(2)));
    };
    let collect = |reader: thread::JoinHandle<Result<Vec<u8>, String>>, name: &str| {
        reader
            .join()
            .map_err(|_| format!("{name} reader panicked for {program}"))?
            .map_err(|e| format!("reading {name} of {program}: {e}"))
    };
    Ok(Some(Ran {
        status: status.code().unwrap_or(-1),
        stdout: collect(stdout, "stdout")?,
        stderr: collect(stderr, "stderr")?,
    }))
}

pub(crate) fn utc_now() -> String {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());
    // Gregorian calendar, with March first so leap day ends the year.
    let days = i64::try_from(secs / 86_400).unwrap_or(0);
    let rest = secs % 86_400;
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}Z",
        rest / 3600,
        (rest % 3600) / 60,
        rest % 60
    )
}

pub(crate) fn save_atomic_bytes(path: &Path, content: &[u8]) -> Result<(), String> {
    save_atomic_parts(path, &[content])
}

pub(crate) fn save_atomic_parts(path: &Path, parts: &[&[u8]]) -> Result<(), String> {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let parent = path
        .parent()
        .ok_or_else(|| format!("invalid file path {}", path.display()))?;
    fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    let (tmp, mut file) = loop {
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let tmp = parent.join(format!(".blaze-jank.{}.{id}.tmp", std::process::id()));
        if tmp == path {
            continue;
        }
        match fs::File::create_new(&tmp) {
            Ok(file) => break (tmp, file),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(format!("{}: {e}", tmp.display())),
        }
    };
    let saved = parts
        .iter()
        .try_for_each(|part| file.write_all(part))
        .and_then(|()| file.sync_all())
        .and_then(|()| fs::rename(&tmp, path));
    if let Err(e) = saved {
        drop(fs::remove_file(&tmp));
        return Err(format!("saving {}: {e}", path.display()));
    }
    Ok(())
}

pub(crate) fn save_atomic_str(path: &Path, content: &str) -> Result<(), String> {
    save_atomic_bytes(path, content.as_bytes())
}

pub(crate) fn fnv1a_64(input: &[u8]) -> u64 {
    const PRIME: u64 = 0x0100_0000_01b3;
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    let chunks = input.chunks_exact(4);
    let rem = chunks.remainder();
    for chunk in chunks {
        hash = (hash ^ u64::from(chunk[0])).wrapping_mul(PRIME);
        hash = (hash ^ u64::from(chunk[1])).wrapping_mul(PRIME);
        hash = (hash ^ u64::from(chunk[2])).wrapping_mul(PRIME);
        hash = (hash ^ u64::from(chunk[3])).wrapping_mul(PRIME);
    }
    for &byte in rem {
        hash = (hash ^ u64::from(byte)).wrapping_mul(PRIME);
    }
    hash
}

pub(crate) fn fnv1a_hex(input: &[u8]) -> String {
    format!("{:016x}", fnv1a_64(input))
}

/// Contiguous chunks let workers borrow inputs and return private vectors.
/// Joining in chunk order keeps results independent of scheduling.
pub(crate) fn fan_out<T: Sync, R: Send>(
    jobs: usize,
    items: &[T],
    f: impl Fn(&T) -> R + Sync,
) -> Vec<R> {
    if jobs <= 1 || items.len() <= 1 {
        return items.iter().map(f).collect();
    }
    let width = items.len().div_ceil(jobs);
    let mut results = Vec::with_capacity(items.len());
    let f = &f;
    thread::scope(|scope| {
        let handles: Vec<_> = items
            .chunks(width)
            .map(|chunk| scope.spawn(move || chunk.iter().map(f).collect::<Vec<_>>()))
            .collect();
        for handle in handles {
            match handle.join() {
                Ok(values) => results.extend(values),
                Err(payload) => std::panic::resume_unwind(payload),
            }
        }
    });
    results
}
