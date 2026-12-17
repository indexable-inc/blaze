//! The process is placed in its job by CreateProcessW itself, before any
//! application code can start descendants outside the deadline.

use std::{
    os::windows::{io::AsRawHandle, process::{CommandExt, ProcThreadAttributeList}},
    path::Path,
    process::{Child, Command},
    time::{Duration, Instant},
};

use blaze_sys::windows::{
    Handle,
    confine::{JobLimits, JobObject},
    threading::{self, PROC_THREAD_ATTRIBUTE_JOB_LIST, Wait},
};

use super::{Ended, Measured};

pub(crate) fn spawn_in_job(command: &mut Command) -> std::io::Result<(Child, JobObject)> {
    let job = JobObject::create_with_limits(JobLimits {
        kill_on_close: true,
        die_on_unhandled_exception: true,
        active_process_limit: None,
        job_memory_limit: None,
        process_memory_limit: None,
        job_time_limit_100ns: None,
        restrict_ui: false,
    }).map_err(|error| std::io::Error::other(format!("creating process job: {error}")))?;
    let jobs = [job.handle()];
    let attributes = ProcThreadAttributeList::build()
        .attribute(PROC_THREAD_ATTRIBUTE_JOB_LIST, &jobs)
        .finish()?;
    let child = command.spawn_with_attributes(&attributes)?;
    Ok((child, job))
}

pub(crate) fn kill_and_reap(child: &mut Child, job: Option<&JobObject>) -> Result<(), String> {
    match job {
        Some(job) => job.terminate(1).map_err(|error| format!("stopping process job: {error}"))?,
        None => child.kill().map_err(|error| format!("stopping child: {error}"))?,
    }
    child.wait().map(|_| ()).map_err(|error| format!("reaping child: {error}"))
}

pub(crate) fn wait_error(child: &mut Child, error: std::io::Error, job: Option<&JobObject>) -> std::io::Error {
    match kill_and_reap(child, job) {
        Ok(()) => error,
        Err(cleanup) => std::io::Error::other(format!("{error}; {cleanup}")),
    }
}

pub(super) fn run(mut command: Command, program: &str, cwd: &Path, limit: Duration) -> Result<Ended, String> {
    let began = Instant::now();
    let (mut child, job) = spawn_in_job(&mut command)
        .map_err(|error| format!("{program} did not start in {}: {error}", cwd.display()))?;
    let handle = Handle::from_raw(child.as_raw_handle());
    loop {
        // Never pass INFINITE, even for a deadline more than 49 days away.
        let left = limit.saturating_sub(began.elapsed());
        let ms = u32::try_from(left.as_millis()).unwrap_or(u32::MAX).min(u32::MAX - 1);
        match threading::wait_for_single_object(handle, ms).map_err(|error| format!("waiting for {program}: {error}"))? {
            Wait::Signaled => break,
            Wait::TimedOut if began.elapsed() < limit => continue,
            Wait::TimedOut => {
                kill_and_reap(&mut child, Some(&job))?;
                return Ok(Ended::TimedOut { after: limit });
            }
            Wait::Abandoned => return Err(format!("abandoned wait for {program}")),
        }
    }
    let wall_ns = u64::try_from(began.elapsed().as_nanos()).unwrap_or(u64::MAX);
    let times = threading::get_process_times(handle).map_err(|error| format!("CPU time of {program}: {error}"))?;
    let cpu_ns = times.user_100ns.saturating_add(times.kernel_100ns).saturating_mul(100);
    let peak = threading::peak_working_set(handle).map_err(|error| format!("peak working set of {program}: {error}"))?;
    let rss_bytes = u64::try_from(peak).map_err(|_| format!("peak working set of {program} exceeds u64"))?;
    let status = child.wait().map_err(|error| format!("reaping {program}: {error}"))?
        .code().ok_or_else(|| format!("{program} exited without a status"))?;
    Ok(Ended::Exited(Measured { wall_ns, rss_bytes, cpu_ns, status }))
}

/// Whether Windows still has a live process with this ID.
pub fn alive(pid: i32) -> bool {
    u32::try_from(pid).is_ok_and(|pid| threading::is_process_alive(pid).unwrap_or(false))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{TempDir, child::run_logged};

    #[test]
    fn logged_exit_and_deadline() {
        let tmp = TempDir::new("blaze-script-child-").unwrap();
        let log = tmp.path().join("child");
        let system = std::env::var_os("SystemRoot").unwrap();
        // cmd interprets a slash in its own command line as a switch.
        let cmd = Path::new(&system).join("System32").join("cmd.exe");
        let run = |script: &str, limit| {
            let args = [cmd.to_str().unwrap(), "/d", "/c", script].map(str::to_owned);
            run_logged(&args, tmp.path(), &[("SystemRoot", &system)], &log, limit).unwrap()
        };
        let Ended::Exited(it) = run("exit 3", Duration::from_secs(10)) else { panic!("cmd timed out") };
        assert_eq!(it.status, 3);
        assert!(it.rss_bytes > 0);
        let limit = Duration::from_millis(100);
        assert_eq!(run("for /L %i in (1,1,2147483647) do @rem", limit), Ended::TimedOut { after: limit });
    }
}
