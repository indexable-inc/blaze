use crate::sys::fd::FileDesc;

pub type Pipe = FileDesc;

#[cfg(all(
    feature = "blaze-sys",
    target_pointer_width = "64",
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "linux", target_os = "macos")
))]
pub use crate::sys::blaze_sys_pal::process::pipe;

#[cfg(not(all(
    feature = "blaze-sys",
    target_pointer_width = "64",
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "linux", target_os = "macos")
)))]
pub fn pipe() -> crate::io::Result<(Pipe, Pipe)> {
    use crate::os::fd::FromRawFd;
    use crate::sys::pal::cvt;

    let mut fds = [0; 2];

    // The only known way right now to create atomically set the CLOEXEC flag is
    // to use the `pipe2` syscall. This was added to Linux in 2.6.27, glibc 2.9
    // and musl 0.9.3, and some other targets also have it.
    cfg_select! {
        any(
            target_os = "android",
            target_os = "dragonfly",
            target_os = "freebsd",
            target_os = "hurd",
            target_os = "illumos",
            target_os = "linux",
            target_os = "netbsd",
            target_os = "openbsd",
            target_os = "cygwin",
            target_os = "redox"
        ) => unsafe {
            cvt(libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC))?;
            Ok((Pipe::from_raw_fd(fds[0]), Pipe::from_raw_fd(fds[1])))
        },
        _ => unsafe {
            cvt(libc::pipe(fds.as_mut_ptr()))?;

            let fd0 = Pipe::from_raw_fd(fds[0]);
            let fd1 = Pipe::from_raw_fd(fds[1]);
            fd0.set_cloexec()?;
            fd1.set_cloexec()?;
            Ok((fd0, fd1))
        },
    }
}
