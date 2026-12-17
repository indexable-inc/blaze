//! The facts `/api/resources` answers, asked of the kernel in this process: on macOS libproc
//! (`proc_pidinfo(PROC_PIDLISTFDS)` sized by its own first call, then `proc_pidfdinfo` per
//! descriptor, `PROC_PIDFDSOCKETINFO` for a socket and `PROC_PIDFDVNODEPATHINFO` for a vnode),
//! on Linux `/proc/<pid>/fd` and `/proc/<pid>/net/{tcp,tcp6,udp,udp6}`. No process is
//! started. A refusal is the call, the pid and the errno ([`ResourcesError`]); a descriptor
//! closed between the list and its own call is not one (it is no longer open), and nothing
//! else is passed over.

#![blaze::driver]

use blaze_own::Alloc;
use blaze_sys::Errno;

use super::resources::{Refused, Resources, ResourcesError};

/// `call` refused for process `pid` with `errno`.
fn refused(call: &'static str, pid: u32, errno: Errno) -> ResourcesError {
    let refused = if matches!(errno, Errno::Srch | Errno::NoEnt) {
        Refused::Gone
    } else if matches!(errno, Errno::Perm | Errno::Acces) {
        Refused::Denied
    } else {
        Refused::Failed
    };
    ResourcesError { call, pid, errno: errno.raw(), name: errno.name(), refused }
}

/// Process `pid`'s descriptors, sockets and open files (none asked for pid 0).
pub fn gather(pid: u32, alloc: Alloc<'_>) -> Result<Resources<'_>, ResourcesError> {
    let mut facts = Resources::new_in(pid, alloc);
    if pid == 0 {
        return Ok(facts);
    }
    let raw = i32::try_from(pid).map_err(|_| refused("the query's pid", pid, Errno::Srch))?;
    gather_os(raw, &mut facts, alloc)?;
    Ok(facts)
}

#[cfg(target_os = "macos")]
mod macos_procfd {
    use blaze_own::Alloc;
    use blaze_own::cap::Vec;
    use blaze_sys::Errno;
    use blaze_sys::posix::{
        net::{AF_INET, AF_INET6, IPPROTO_TCP},
        proc::{INI_IPV4, PROX_FDTYPE_SOCKET, PROX_FDTYPE_VNODE, VREG},
        thread::{proc_fd_list_capacity, proc_fd_socket_info, proc_fd_vnode_path, proc_fdinfo, proc_list_fds, socket_info},
    };

    use crate::guarded::guard;

    use super::{Resources, ResourcesError, refused};
    use super::super::resources::{End, Ip, Proto, Socket, TcpState};

    /// `IPPROTO_UDP` (netinet/in.h).
    const IPPROTO_UDP: i32 = 17;

    /// An `in_port_t` in network order in the low 16 bits of an `int`.
    fn port(raw: i32) -> u16 {
        u16::try_from(raw & 0xFFFF).map(u16::from_be).unwrap_or(0)
    }

    /// The socket `info` is, if it is a TCP or UDP one over IP.
    fn socket(info: &socket_info) -> Option<Socket> {
        if info.soi_family != AF_INET && info.soi_family != AF_INET6 {
            return None;
        }
        let proto = match info.soi_protocol {
            IPPROTO_TCP => Proto::Tcp,
            IPPROTO_UDP => Proto::Udp,
            _ => return None,
        };
        let inet = info.inet()?;
        let v4 = inet.insi_vflag & INI_IPV4 != 0;
        let ip = |bytes: [u8; 16]| match bytes {
            [.., a, b, c, d] if v4 => Ip::V4([a, b, c, d]),
            bytes => Ip::V6(bytes),
        };
        let state = match proto {
            Proto::Tcp => info.tcp().and_then(|tcp| TcpState::from_darwin(tcp.tcpsi_state)),
            Proto::Udp => None,
        };
        Some(Socket {
            proto,
            local: End { ip: ip(inet.insi_laddr), port: port(inet.insi_lport) },
            remote: End { ip: ip(inet.insi_faddr), port: port(inet.insi_fport) },
            state,
        })
    }

    pub(super) fn gather_os<'a>(raw: i32, facts: &mut Resources<'a>, alloc: Alloc<'a>) -> Result<(), ResourcesError> {
        let pid = facts.pid;
        let listed = "proc_pidinfo(PROC_PIDLISTFDS)";
        // The list's room from libproc's own first answer (the table and 20 spare); a descriptor
        // opened between the two calls past the spare is not listed, as with any snapshot.
        let room = proc_fd_list_capacity(raw).map_err(|errno| refused(listed, pid, errno))?;
        with alloc = alloc {
            let mut fds = guard(Vec::from_elem(proc_fdinfo::default(), room), alloc);
            let got = proc_list_fds(raw, fds.as_mut_slice()).map_err(|errno| refused(listed, pid, errno))?;
            fds.get_mut().0.truncate(got);
            for fd in fds.as_slice().iter() {
                facts.fd_count = facts.fd_count.saturating_add(1);
                match fd.proc_fdtype {
                    PROX_FDTYPE_SOCKET if facts.wants_socket() => match proc_fd_socket_info(raw, fd.proc_fd) {
                        Ok(info) => {
                            if let Some(socket) = socket(&info.psi) {
                                facts.push_socket(socket);
                            }
                        }
                        Err(Errno::BadF) => {}
                        Err(errno) => return Err(refused("proc_pidfdinfo(PROC_PIDFDSOCKETINFO)", pid, errno)),
                    },
                    PROX_FDTYPE_VNODE if facts.wants_file() => match proc_fd_vnode_path(raw, fd.proc_fd) {
                        Ok(info) => {
                            if info.pvip.vip_vi.vi_type == VREG {
                                facts.push_file(info.pvip.path());
                            }
                        }
                        Err(Errno::BadF) => {}
                        Err(errno) => return Err(refused("proc_pidfdinfo(PROC_PIDFDVNODEPATHINFO)", pid, errno)),
                    },
                    _ => {}
                }
            }
            Ok(())
        }
    }
}

#[cfg(target_os = "macos")]
use macos_procfd::gather_os;

#[cfg(target_os = "linux")]
use core::fmt::Write as _;
#[cfg(target_os = "linux")]
use std::{fs, io, os::unix::ffi::OsStrExt};

#[cfg(target_os = "linux")]
use blaze_own::{FixedString, cap::Vec};

#[cfg(target_os = "linux")]
use crate::guarded::guard;

#[cfg(target_os = "linux")]
use super::resources::{FdLink, Proto, fd_link, proc_net_sockets};

/// The most bytes of one /proc/net table read (a table line is 150 bytes: 27k sockets).
#[cfg(target_os = "linux")]
const MOST_TABLE_BYTES: usize = 4 << 20;

#[cfg(target_os = "linux")]
fn io_refused(call: &'static str, pid: u32, error: &io::Error) -> ResourcesError {
    let errno = error.raw_os_error().and_then(|raw| u16::try_from(raw).ok()).map_or(Errno::Inval, Errno::from_raw);
    refused(call, pid, errno)
}

#[cfg(target_os = "linux")]
fn gather_os<'a>(raw: i32, facts: &mut Resources<'a>, alloc: Alloc<'a>) -> Result<(), ResourcesError> {
    with alloc = alloc {
        let pid = facts.pid;
        // A decimal i32 and the longest table name fit in this path.
        let mut path = FixedString::<64>::new();
        if write!(path, "/proc/{raw}/fd").is_err() {
            return Err(refused("format proc fd path", pid, Errno::Inval));
        }
        let listing = "opendir(/proc/<pid>/fd)";
        let entries = fs::read_dir(path.as_str()).map_err(|error| io_refused(listing, pid, &error))?;
        let mut links = guard(Vec::new(), alloc);
        for entry in entries {
            let entry = entry.map_err(|error| io_refused(listing, pid, &error))?;
            let Some(fd) = entry.file_name().to_str().and_then(|name| name.parse::<u32>().ok()) else {
                continue;
            };
            match fs::read_link(entry.path()) {
                Ok(target) => links.get_mut().0.push((fd, guard(Vec::from_slice(target.as_os_str().as_bytes()), alloc))),
                // Closed since the listing: no longer open.
                Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                Err(error) => return Err(io_refused("readlink(/proc/<pid>/fd/<n>)", pid, &error)),
            }
        }
        links.as_mut_slice().sort_unstable_by_key(|&(fd, _)| fd);
        let mut wanted = guard(Vec::new(), alloc);
        for (_, target) in links.as_slice().iter() {
            if let FdLink::Socket(inode) = fd_link(target.get().0.as_slice()) {
                wanted.get_mut().0.push(inode);
            }
        }
        wanted.as_mut_slice().sort_unstable();
        wanted.get_mut().0.dedup();
        let mut sockets = guard(Vec::new(), alloc);
        if !wanted.as_slice().is_empty() {
            let tables: [(&str, &'static str, Proto, bool); 4] = [
                ("tcp", "read(/proc/<pid>/net/tcp)", Proto::Tcp, false),
                ("tcp6", "read(/proc/<pid>/net/tcp6)", Proto::Tcp, true),
                ("udp", "read(/proc/<pid>/net/udp)", Proto::Udp, false),
                ("udp6", "read(/proc/<pid>/net/udp6)", Proto::Udp, true),
            ];
            for (table, call, proto, v6) in tables {
                path.clear();
                if write!(path, "/proc/{raw}/net/{table}").is_err() {
                    return Err(refused("format proc net path", pid, Errno::Inval));
                }
                let bytes = match super::read_bounded(path.as_str(), MOST_TABLE_BYTES, alloc) {
                    Ok(bytes) => bytes,
                    // A kernel without IPv6 has no `6` tables: no socket is in them.
                    Err(error) if error.kind() == io::ErrorKind::NotFound && v6 => continue,
                    Err(error) => return Err(io_refused(call, pid, &error)),
                };
                proc_net_sockets(bytes.as_slice(), proto, v6, wanted.as_slice(), &mut sockets.get_mut().0).map_err(|_| refused(call, pid, Errno::Inval))?;
            }
        }
        sockets.as_mut_slice().sort_unstable_by_key(|&(inode, _)| inode);
        for (_, target) in links.as_slice().iter() {
            facts.add_linux_fd(target.get().0.as_slice(), sockets.as_slice());
        }
        Ok(())
    }
}
