//! Unix descriptor transfer and restoration for the BLZD transport.

use std::alloc::Global;
use std::io::{self, Write};
use std::os::fd::{AsFd, AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::net::UnixStream;

use blaze_sys::Fd;
use blaze_sys::posix::{io as fd, net};

pub(super) use blaze_cli_daemon_wire::{
    MAX_ARGS, MAX_ENV_ENTRIES, MAX_FRAME_BYTES, MAX_STR_LEN, OutputStream, PROTOCOL_VERSION, ProtocolError,
};

pub(super) type Frame = blaze_cli_daemon_wire::Frame<Global>;
pub(super) type ClientMsg = blaze_cli_daemon_wire::ClientMsg<Global>;
pub(super) type ServerMsg = blaze_cli_daemon_wire::ServerMsg<Global>;
pub(super) type DaemonStatus = blaze_cli_daemon_wire::DaemonStatus<Global>;
pub(super) type Decoder = blaze_cli_daemon_wire::Decoder<Global>;

pub(super) fn encode_frame(frame: &Frame) -> Result<blaze_own::Vec<u8, Global>, ProtocolError> {
    blaze_cli_daemon_wire::encode_frame(frame, Global)
}

pub(super) fn handshake(hello: &ClientMsg, build_id: &str, store_id: &str, pid: u32) -> Result<ServerMsg, ProtocolError> {
    blaze_cli_daemon_wire::handshake(hello, build_id, store_id, pid, Global)
}

fn allocation(error: blaze_own::AllocFailure) -> io::Error {
    super::invalid(ProtocolError::Allocation(error))
}

pub(super) fn text(value: &str) -> io::Result<blaze_own::String<Global>> {
    blaze_own::String::try_from_str_in(value, Global).map_err(allocation)
}

pub(super) fn bytes(data: &[u8]) -> io::Result<blaze_own::Vec<u8, Global>> {
    let mut bytes = blaze_own::Vec::new_in(Global);
    bytes.try_extend_from_slice(data).map_err(allocation)?;
    Ok(bytes)
}

pub(super) fn run_request(
    cwd: &str, argv: &[String], env_subset: &[(String, String)], tty_cols: Option<u16>, color: bool,
) -> io::Result<ClientMsg> {
    let mut args = blaze_own::Vec::try_with_capacity_in(argv.len(), Global).map_err(allocation)?;
    for arg in argv {
        args.try_push(text(arg)?).map_err(|error| allocation(error.why))?;
    }
    let mut env = blaze_own::Vec::try_with_capacity_in(env_subset.len(), Global).map_err(allocation)?;
    for (key, value) in env_subset {
        env.try_push((text(key)?, text(value)?)).map_err(|error| allocation(error.why))?;
    }
    Ok(ClientMsg::RunRequest { cwd: text(cwd)?, argv: args, env_subset: env, tty_cols, color })
}

// The guest launcher inherits native descriptors. A single byte after the
// request carries exactly three rights, so a partial write cannot start it.
#[repr(C)]
struct Rights {
    header: net::cmsghdr,
    descriptors: [i32; 3],
}

const STDIO: [i32; 3] = [0, 1, 2];
const MARKER: u8 = b'S';

impl Rights {
    fn message(&mut self, part: &mut fd::IoSliceMut<'_>) -> net::msghdr {
        let mut msg = net::msghdr::ZERO;
        msg.msg_iov = core::ptr::from_mut(part).cast();
        msg.msg_iovlen = 1;
        // Exclude tail padding. On Linux it could hold a fourth descriptor.
        msg.msg_controllen = self.header.cmsg_len;
        msg.msg_control = core::ptr::from_mut(self).cast();
        msg
    }

    fn new(descriptors: [i32; 3]) -> io::Result<Self> {
        let bytes = u32::try_from(size_of::<[i32; 3]>()).map_err(io::Error::other)?;
        let header = net::cmsghdr {
            cmsg_len: net::CMSG_LEN(bytes).try_into().map_err(io::Error::other)?,
            cmsg_level: net::SOL_SOCKET,
            cmsg_type: net::SCM_RIGHTS,
        };
        Ok(Self { header, descriptors })
    }
}

#[expect(unsafe_code, reason = "sendmsg borrows the live stdio control message for one syscall")]
pub(super) fn send_stdio(stream: &UnixStream) -> io::Result<()> {
    let mut rights = Rights::new(STDIO)?;
    let mut byte = [MARKER];
    let mut part = fd::IoSliceMut::new(&mut byte);
    let msg = rights.message(&mut part);
    let socket = Fd::new(stream.as_raw_fd());
    // SAFETY: one live iovec borrows the marker. CMSG_LEN covers exactly the
    // repr(C) header and three initialized ints, all live through sendmsg.
    let sent = unsafe { net::sendmsg(socket, &msg, net::MsgFlags::NO_SIGNAL) }.map_err(io::Error::other)?;
    if sent != 1 {
        return Err(io::ErrorKind::WriteZero.into());
    }
    Ok(())
}

#[expect(unsafe_code, reason = "recvmsg installs new descriptors owned by this request")]
pub(super) fn receive_stdio(stream: &UnixStream) -> io::Result<[OwnedFd; 3]> {
    let mut rights = Rights::new([-1; 3])?;
    let expected = rights.header;
    let mut byte = [0];
    let mut part = fd::IoSliceMut::new(&mut byte);
    let mut msg = rights.message(&mut part);
    let socket = Fd::new(stream.as_raw_fd());
    #[cfg(target_os = "linux")]
    let flags = net::MsgFlags::CMSG_CLOSE_ON_EXEC;
    #[cfg(target_os = "macos")]
    let flags = net::MsgFlags::NONE;
    // SAFETY: the one-byte iovec and repr(C) control buffer are exclusively
    // borrowed through recvmsg. CMSG_LEN ends at the third descriptor.
    let received = unsafe { net::recvmsg(socket, &mut msg, flags) }.map_err(io::Error::other)?;
    let invalid = || io::Error::new(io::ErrorKind::InvalidData, "invalid blazed stdio transfer");
    if rights.header.cmsg_level != net::SOL_SOCKET || rights.header.cmsg_type != net::SCM_RIGHTS {
        return Err(invalid());
    }
    // A second header plus a descriptor cannot fit on either ABI. Own every
    // complete slot before rejecting even a truncated or mistagged transfer.
    let used = usize::try_from(msg.msg_controllen.min(rights.header.cmsg_len).min(expected.cmsg_len))
        .map_err(io::Error::other)?;
    let count = used.saturating_sub(size_of::<net::cmsghdr>()) / size_of::<i32>();
    let mut descriptors = [None, None, None];
    for (slot, raw) in descriptors.iter_mut().zip(rights.descriptors).take(count) {
        if raw >= 0 {
            // SAFETY: the kernel replaces sender numbers with distinct new
            // descriptors. Each complete SCM_RIGHTS slot is consumed once.
            *slot = Some(unsafe { OwnedFd::from_raw_fd(raw) });
        }
    }
    if received != 1 || byte != [MARKER] || msg.msg_flags & net::MSG_CTRUNC != 0
        || rights.header != expected || msg.msg_controllen != expected.cmsg_len
    {
        return Err(invalid());
    }
    let [Some(input), Some(output), Some(error)] = descriptors else { return Err(invalid()) };
    // A closed daemon stream can let recvmsg allocate 0, 1 or 2. Installing
    // over an owned source with dup2 would leave its owner closing the target.
    if [&input, &output, &error].iter().any(|fd| STDIO.contains(&fd.as_raw_fd())) {
        return Err(invalid());
    }
    #[cfg(target_os = "macos")]
    for descriptor in [&input, &output, &error] {
        fd::set_close_on_exec(Fd::new(descriptor.as_raw_fd()), true).map_err(io::Error::other)?;
    }
    Ok([input, output, error])
}

fn install_stdio(descriptors: &[OwnedFd; 3]) -> io::Result<()> {
    for (source, target) in descriptors.iter().zip(STDIO) {
        fd::dup2(Fd::new(source.as_raw_fd()), Fd::new(target)).map_err(io::Error::other)?;
    }
    Ok(())
}

/// Only the serial server may change process-wide descriptors. Save all
/// three before the first dup2, including on a partial install or unwind.
pub(super) fn with_stdio<T>(descriptors: [OwnedFd; 3], run: impl FnOnce() -> io::Result<T>) -> io::Result<T> {
    // Only failures before entering run can authorize local execution.
    let refuse = |_: io::Error| io::Error::other(super::server::Refused);
    io::stdout().flush().map_err(refuse)?;
    io::stderr().flush().map_err(refuse)?;
    let restore = [
        io::stdin().as_fd().try_clone_to_owned().map_err(refuse)?,
        io::stdout().as_fd().try_clone_to_owned().map_err(refuse)?,
        io::stderr().as_fd().try_clone_to_owned().map_err(refuse)?,
    ];
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        install_stdio(&descriptors).map_err(refuse)?;
        drop(descriptors);
        let result = run();
        io::stdout().flush()?;
        io::stderr().flush()?;
        result
    }));
    install_stdio(&restore).map_err(|error| io::Error::other(format!("blazed cannot restore standard descriptors: {error}")))?;
    match result {
        Ok(result) => result,
        Err(payload) => std::panic::resume_unwind(payload),
    }
}
