//! Pure sans-IO SunRPC (RFC 5531) + MOUNTv3 + NFSv3 (RFC 1813) server over [`LazyVfs`].
//!
//! Zero OS syscalls, zero sockets, zero `std`, zero `unsafe`, explicit [`Alloc`].
//! A thin TCP driver (e.g. `bgit mount` on macOS via native `/sbin/mount_nfs`) feeds raw TCP
//! bytes into [`Nfs3Conn::feed_bytes`] and drains framed RPC replies via [`Nfs3Conn::poll`].
//!
//! Serving both `MOUNTv3` (`prog = 100005, vers = 3`) and `NFSv3` (`prog = 100003, vers = 3`) on
//! one port lets macOS mount with `mount_nfs -o nolocks,vers=3,tcp,port=P,mountport=P 127.0.0.1:/ <dir>`
//! with zero kernel extensions, zero FUSE, zero root privileges, and zero `rpcbind`.
//!
//! This mount exposes a volatile, in-memory overlay. WRITE reports UNSTABLE.
//! COMMIT echoes the overlay verifier but cannot flush to stable storage.

#![blaze::sans_io]

use blaze_own::Alloc;
use blaze_own::cap::Vec as CapVec;

use crate::{
    guarded::{Guarded, Scratch, guard},
    storage::ObjectStore,
    vfs::{LazyVfs, ROOT_INO, VfsAttr, VfsError, VfsKind},
};

/// Maximum single SunRPC TCP record accepted (2 MiB, rule `bounded-progress`).
pub const MOST_RPC_RECORD_BYTES: usize = 2 << 20;

const MAX_TRANSFER_BYTES: u32 = 131_072;

const RPC_CALL: u32 = 0;
const RPC_REPLY: u32 = 1;
const RPC_VERSION: u32 = 2;

const MSG_ACCEPTED: u32 = 0;
const ACCEPT_SUCCESS: u32 = 0;
const ACCEPT_PROG_UNAVAIL: u32 = 1;
const ACCEPT_PROG_MISMATCH: u32 = 2;
const ACCEPT_PROC_UNAVAIL: u32 = 3;
const ACCEPT_GARBAGE_ARGS: u32 = 4;

const PROG_NFS: u32 = 100_003;
const PROG_MOUNT: u32 = 100_005;

// MOUNTv3 procedures
const MNT_PROC_NULL: u32 = 0;
const MNT_PROC_MNT: u32 = 1;
const MNT_PROC_UMNT: u32 = 3;
const MNT_PROC_UMNTALL: u32 = 4;
const MNT_PROC_EXPORT: u32 = 5;

// NFSv3 procedures
const NFS_PROC_NULL: u32 = 0;
const NFS_PROC_GETATTR: u32 = 1;
const NFS_PROC_SETATTR: u32 = 2;
const NFS_PROC_LOOKUP: u32 = 3;
const NFS_PROC_ACCESS: u32 = 4;
const NFS_PROC_READLINK: u32 = 5;
const NFS_PROC_READ: u32 = 6;
const NFS_PROC_WRITE: u32 = 7;
const NFS_PROC_CREATE: u32 = 8;
const NFS_PROC_MKDIR: u32 = 9;
const NFS_PROC_SYMLINK: u32 = 10;
const NFS_PROC_REMOVE: u32 = 12;
const NFS_PROC_RMDIR: u32 = 13;
const NFS_PROC_RENAME: u32 = 14;
const NFS_PROC_READDIR: u32 = 16;
const NFS_PROC_READDIRPLUS: u32 = 17;
const NFS_PROC_FSSTAT: u32 = 18;
const NFS_PROC_FSINFO: u32 = 19;
const NFS_PROC_PATHCONF: u32 = 20;
const NFS_PROC_COMMIT: u32 = 21;

// NFSv3 status codes (`nfsstat3`)
const NFS3_OK: u32 = 0;
const NFS3ERR_NOENT: u32 = 2;
const NFS3ERR_IO: u32 = 5;
const NFS3ERR_EXIST: u32 = 17;
const NFS3ERR_NOTDIR: u32 = 20;
const NFS3ERR_ISDIR: u32 = 21;
const NFS3ERR_INVAL: u32 = 22;
const NFS3ERR_NOSPC: u32 = 28;
const NFS3ERR_ROFS: u32 = 30;
const NFS3ERR_NAMETOOLONG: u32 = 63;
const NFS3ERR_NOTEMPTY: u32 = 66;
const NFS3ERR_NOT_SYNC: u32 = 10002;
const NFS3ERR_TOOSMALL: u32 = 10005;

// NFSv3 file types (`ftype3`)
const NF3REG: u32 = 1;
const NF3DIR: u32 = 2;
const NF3LNK: u32 = 5;

// NFSv3 ACCESS bits
const ACCESS3_READ: u32 = 0x01;
const ACCESS3_LOOKUP: u32 = 0x02;
const ACCESS3_MODIFY: u32 = 0x04;
const ACCESS3_EXTEND: u32 = 0x08;
const ACCESS3_DELETE: u32 = 0x10;
const ACCESS3_EXECUTE: u32 = 0x20;

const WRITE_VERF: [u8; 8] = *b"BGITVFS1";

/// Sans-IO TCP record-marking framer for one SunRPC connection.
pub struct Nfs3Conn<'a> {
    rx_buf: Guarded<'a, CapVec<u8>>,
    rx_pos: usize,
    assembled: Guarded<'a, CapVec<u8>>,
    over_limit: bool,
}

impl<'a> Nfs3Conn<'a> {
    pub fn new(alloc: Alloc<'a>) -> Nfs3Conn<'a> {
        with alloc = alloc {
            Nfs3Conn {
                rx_buf: guard(CapVec::with_capacity(8192), alloc),
                rx_pos: 0,
                assembled: guard(CapVec::new(), alloc),
                over_limit: false,
            }
        }
    }

    /// Append raw bytes read from a TCP socket. Poll before queuing more than two
    /// maximum records. Exceeding this limit permanently fails the connection.
    pub fn feed_bytes(&mut self, bytes: &[u8]) {
        let pending = self.rx_buf.0.len() - self.rx_pos;
        if self.over_limit || pending.saturating_add(bytes.len()) > 2 * (MOST_RPC_RECORD_BYTES + 4) {
            self.over_limit = true;
            return;
        }
        if self.rx_pos > 0 && self.rx_buf.0.len() + bytes.len() > 2 * (MOST_RPC_RECORD_BYTES + 4) {
            self.rx_buf.0.copy_within(self.rx_pos.., 0);
            self.rx_buf.0.truncate(pending);
            self.rx_pos = 0;
        }
        let alloc = self.rx_buf.1;
        with alloc = alloc {
            self.rx_buf.0.extend_from_slice(bytes);
        }
    }

    /// Append framed replies to `tx_out`. Close the connection on a framing or input
    /// limit error. After a batch reaches 32 MiB, drain replies and poll again
    /// before waiting for more input. The last reply may exceed the batch budget.
    pub fn poll(
        &mut self,
        vfs: &mut LazyVfs<'a>,
        store: &impl ObjectStore<'a>,
        now_sec: u32,
        tx_out: &mut CapVec<u8>,
    ) -> Result<u32, ()> using alloc: Alloc<'a> {
        if self.over_limit {
            return Err(());
        }
        let mut handled = 0u32;
        let start = tx_out.len();
        let mut reply_body = Scratch::new();
        while tx_out.len() - start < 16 * MOST_RPC_RECORD_BYTES {
            let pending = self.rx_buf.0.as_slice().get(self.rx_pos..).ok_or(())?;
            let Some(header) = crate::read_array::<4>(pending) else {
                break;
            };
            let hdr = u32::from_be_bytes(header);
            let is_last = (hdr & 0x8000_0000) != 0;
            let frag_len = crate::index32(hdr & 0x7fff_ffff);
            if self.assembled.0.len().saturating_add(frag_len) > MOST_RPC_RECORD_BYTES {
                self.over_limit = true;
                return Err(());
            }
            let Some(fragment) = pending.get(4..4 + frag_len) else {
                break;
            };
            self.rx_pos += 4 + frag_len;

            let call = if self.assembled.0.is_empty() && is_last {
                // Fast path: single-fragment record (99.9% of NFSv3 RPCs), zero copy!
                fragment
            } else {
                with alloc = self.assembled.1 {
                    self.assembled.0.extend_from_slice(fragment);
                }
                if !is_last {
                    continue;
                }
                self.assembled.0.as_slice()
            };
            handle_rpc_call(call, vfs, store, now_sec, &mut reply_body);
            self.assembled.0.clear();
            if !reply_body.is_empty() {
                if reply_body.len() > MOST_RPC_RECORD_BYTES {
                    self.over_limit = true;
                    return Err(());
                }
                let Ok(len) = u32::try_from(reply_body.len()) else {
                    self.over_limit = true;
                    return Err(());
                };
                let rm = 0x8000_0000u32 | len;
                tx_out.extend_from_slice(&rm.to_be_bytes());
                tx_out.extend_from_slice(&reply_body);
            }
            handled = handled.saturating_add(1);
        }

        // Compact consumed prefix when half-empty.
        if self.rx_pos > 0 {
            if self.rx_pos == self.rx_buf.0.len() {
                self.rx_buf.0.clear();
                self.rx_pos = 0;
            } else if self.rx_pos >= 65536 {
                let rem = self.rx_buf.0.len() - self.rx_pos;
                self.rx_buf.0.copy_within(self.rx_pos.., 0);
                self.rx_buf.0.truncate(rem);
                self.rx_pos = 0;
            }
        }
        Ok(handled)
    }
}

/// Handle a single unframed SunRPC call payload and encode the unframed SunRPC reply into `out`.
pub fn handle_rpc_call<'a>(
    call: &[u8],
    vfs: &mut LazyVfs<'a>,
    store: &impl ObjectStore<'a>,
    now_sec: u32,
    out: &mut CapVec<u8>,
) using alloc: Alloc<'a> {
    out.clear();
    let mut r = XdrReader::new(call);
    let Some(xid) = r.u32() else { return };
    let Some(msg_type) = r.u32() else { return };
    if msg_type != RPC_CALL {
        return;
    }
    let Some(rpcvers) = r.u32() else { return };
    let Some(prog) = r.u32() else { return };
    let Some(vers) = r.u32() else { return };
    let Some(proc_id) = r.u32() else { return };
    // Skip `cred` and `verf` (`opaque_auth = flavor:u32 + opaque`).
    if call.len() > MOST_RPC_RECORD_BYTES || r.auth().is_none() || r.auth().is_none() {
        write_rpc_reply_header(xid, ACCEPT_GARBAGE_ARGS, out);
        return;
    }
    if rpcvers != RPC_VERSION {
        // RPC version mismatch.
        put_u32(out, xid);
        put_u32(out, RPC_REPLY);
        put_u32(out, 1); // MSG_DENIED
        put_u32(out, 0); // RPC_MISMATCH
        put_u32(out, RPC_VERSION);
        put_u32(out, RPC_VERSION);
        return;
    }

    match prog {
        PROG_MOUNT | PROG_NFS if vers != 3 => {
            write_rpc_reply_header(xid, ACCEPT_PROG_MISMATCH, out);
            put_u32(out, 3);
            put_u32(out, 3);
        }
        PROG_MOUNT => {
            if handle_mount3(xid, proc_id, &mut r, out).is_none() {
                out.clear();
                write_rpc_reply_header(xid, ACCEPT_GARBAGE_ARGS, out);
            }
        }
        PROG_NFS => {
            if handle_nfs3(xid, proc_id, &mut r, vfs, store, now_sec, out).is_none() {
                out.clear();
                write_rpc_reply_header(xid, ACCEPT_GARBAGE_ARGS, out);
            }
        }
        _ => {
            write_rpc_reply_header(xid, ACCEPT_PROG_UNAVAIL, out);
        }
    }
}

fn handle_mount3(xid: u32, proc_id: u32, r: &mut XdrReader<'_>, out: &mut CapVec<u8>) -> Option<()>
using alloc: Alloc<'_> {
    if matches!(proc_id, MNT_PROC_MNT | MNT_PROC_UMNT) && r.opaque()? != b"/" {
        return None;
    }
    if matches!(proc_id, MNT_PROC_NULL | MNT_PROC_MNT | MNT_PROC_UMNT | MNT_PROC_UMNTALL | MNT_PROC_EXPORT) {
        r.finish()?;
    }
    match proc_id {
        MNT_PROC_NULL => {
            write_rpc_reply_header(xid, ACCEPT_SUCCESS, out);
        }
        MNT_PROC_MNT => {
            write_rpc_reply_header(xid, ACCEPT_SUCCESS, out);
            put_u32(out, 0); // MNT3_OK
            put_fh(out, ROOT_INO);
            // auth_flavors: [AUTH_UNIX (1), AUTH_NONE (0)]
            put_u32(out, 2);
            put_u32(out, 1);
            put_u32(out, 0);
        }
        MNT_PROC_UMNT | MNT_PROC_UMNTALL => {
            write_rpc_reply_header(xid, ACCEPT_SUCCESS, out);
        }
        MNT_PROC_EXPORT => {
            write_rpc_reply_header(xid, ACCEPT_SUCCESS, out);
            put_u32(out, 1); // opt_next = Some
            put_opaque(out, b"/")?; // ex_dir
            put_u32(out, 0); // ex_groups = None (world/localhost)
            put_u32(out, 0); // next = None
        }
        _ => {
            write_rpc_reply_header(xid, ACCEPT_PROC_UNAVAIL, out);
        }
    }
    Some(())
}

// Decode all arguments before writing a reply. None signals malformed XDR to the caller.
fn handle_nfs3<'a>(
    xid: u32,
    proc_id: u32,
    r: &mut XdrReader<'_>,
    vfs: &mut LazyVfs<'a>,
    store: &impl ObjectStore<'a>,
    now_sec: u32,
    out: &mut CapVec<u8>,
) -> Option<()> using alloc: Alloc<'a> {
    match proc_id {
        NFS_PROC_NULL => {
            r.accept(xid, out)?;
        }

        NFS_PROC_GETATTR => {
            let ino = r.fh()?;
            r.accept(xid, out)?;
            match vfs.getattr(ino, store) {
                Ok(attr) => {
                    put_u32(out, NFS3_OK);
                    put_fattr3(out, attr);
                }
                Err(e) => put_u32(out, vfs_err_to_nfs3(e)),
            }
        }

        NFS_PROC_SETATTR => {
            let ino = r.fh()?;
            let sattr = r.sattr3(now_sec)?;
            // guard: sattrguard3 (bool + optional nfstime3)
            let guard = if r.boolean()? { Some(r.time()?) } else { None };
            r.accept(xid, out)?;
            if let Some(expected) = guard {
                match vfs.getattr(ino, store) {
                    Ok(attr) => {
                        if expected != (attr.ctime_sec, 0) {
                            put_u32(out, NFS3ERR_NOT_SYNC);
                            put_wcc_data(out, Some(attr));
                            return Some(());
                        }
                    }
                    Err(e) => {
                        put_u32(out, vfs_err_to_nfs3(e));
                        put_wcc_data(out, None);
                        return Some(());
                    }
                }
            }
            match vfs.setattr(ino, sattr.mode, sattr.size, sattr.mtime_sec, now_sec, store) {
                Ok(attr) => {
                    put_u32(out, NFS3_OK);
                    put_wcc_data(out, Some(attr));
                }
                Err(e) => {
                    put_u32(out, vfs_err_to_nfs3(e));
                    put_wcc_data(out, vfs.getattr(ino, store).ok());
                }
            }
        }

        NFS_PROC_LOOKUP => {
            let (dir_ino, name) = r.lookup_args()?;
            r.accept(xid, out)?;
            match vfs.lookup(dir_ino, name, store) {
                Ok((child_ino, child_attr)) => {
                    put_u32(out, NFS3_OK);
                    put_fh(out, child_ino);
                    put_post_op_attr(out, Some(child_attr));
                    put_post_op_attr(out, vfs.getattr(dir_ino, store).ok());
                }
                Err(e) => {
                    put_u32(out, vfs_err_to_nfs3(e));
                    put_post_op_attr(out, vfs.getattr(dir_ino, store).ok());
                }
            }
        }

        NFS_PROC_ACCESS => {
            let ino = r.fh()?;
            let want = r.u32()?;
            r.accept(xid, out)?;
            match vfs.getattr(ino, store) {
                Ok(attr) => {
                    let mut allowed = ACCESS3_READ | ACCESS3_LOOKUP;
                    if attr.kind == VfsKind::Dir || (attr.mode & 0o111 != 0) {
                        allowed |= ACCESS3_EXECUTE;
                    }
                    if !vfs.opts().read_only {
                        allowed |= ACCESS3_MODIFY | ACCESS3_EXTEND | ACCESS3_DELETE;
                    }
                    put_u32(out, NFS3_OK);
                    put_post_op_attr(out, Some(attr));
                    put_u32(out, want & allowed);
                }
                Err(e) => {
                    put_u32(out, vfs_err_to_nfs3(e));
                    put_post_op_attr(out, None);
                }
            }
        }

        NFS_PROC_READLINK => {
            let ino = r.fh()?;
            r.accept(xid, out)?;
            let mut target = Scratch::new();
            match vfs.readlink(ino, store, &mut target) {
                Ok(()) if target.len() > 1024 => {
                    put_u32(out, NFS3ERR_INVAL);
                    put_post_op_attr(out, vfs.getattr(ino, store).ok());
                }
                Ok(()) => {
                    put_u32(out, NFS3_OK);
                    put_post_op_attr(out, vfs.getattr(ino, store).ok());
                    put_opaque(out, &target)?;
                }
                Err(e) => {
                    put_u32(out, vfs_err_to_nfs3(e));
                    put_post_op_attr(out, vfs.getattr(ino, store).ok());
                }
            }
        }

        NFS_PROC_READ => {
            let ino = r.fh()?;
            let offset = r.u64()?;
            let count = r.u32()?;
            let clamped = usize::try_from(count.min(MAX_TRANSFER_BYTES)).ok()?;
            r.accept(xid, out)?;
            let mut data = Scratch::new();
            match vfs.read(ino, offset, clamped, store, &mut data) {
                Ok(eof) => {
                    put_u32(out, NFS3_OK);
                    put_post_op_attr(out, vfs.getattr(ino, store).ok());
                    put_u32(out, u32::try_from(data.len()).ok()?);
                    put_u32(out, u32::from(eof));
                    put_opaque(out, &data)?;
                }
                Err(e) => {
                    put_u32(out, vfs_err_to_nfs3(e));
                    put_post_op_attr(out, vfs.getattr(ino, store).ok());
                }
            }
        }

        NFS_PROC_WRITE => {
            let ino = r.fh()?;
            let offset = r.u64()?;
            let count = r.u32()?;
            let stable = r.u32()?;
            let data = r.opaque()?;
            if stable > 2 || count > MAX_TRANSFER_BYTES || data.len() != usize::try_from(count).ok()? {
                return None;
            }
            r.accept(xid, out)?;
            match vfs.write(ino, offset, data, now_sec, store) {
                Ok(attr) => {
                    put_u32(out, NFS3_OK);
                    put_wcc_data(out, Some(attr));
                    put_u32(out, count);
                    put_u32(out, 0); // UNSTABLE
                    out.extend_from_slice(&WRITE_VERF);
                }
                Err(e) => {
                    put_u32(out, vfs_err_to_nfs3(e));
                    put_wcc_data(out, vfs.getattr(ino, store).ok());
                }
            }
        }

        NFS_PROC_CREATE | NFS_PROC_MKDIR | NFS_PROC_SYMLINK => {
            let (dir_ino, name) = r.diropargs()?;
            let result = if proc_id == NFS_PROC_CREATE {
                let how = r.u32()?;
                let attrs = match how {
                    0 | 1 => r.sattr3(now_sec)?, // UNCHECKED or GUARDED
                    2 => {
                        r.fixed(8)?; // EXCLUSIVE createverf3
                        ParsedSattr3 { mode: None, size: None, mtime_sec: None }
                    }
                    _ => return None,
                };
                r.accept(xid, out)?;
                // A nonexclusive VFS create implicitly truncates. NFS UNCHECKED
                // may resize an existing file only when size was supplied.
                if attrs.size.unwrap_or(0) > crate::offset(vfs.opts().limits.most_file_bytes) {
                    Err(VfsError::NoSpc)
                } else {
                    let mode = attrs.mode.unwrap_or(0o644);
                    let created = vfs.create(dir_ino, name, mode, true, now_sec, store);
                    let file = if how == 0 && matches!(&created, Err(VfsError::Exist)) {
                        vfs.lookup(dir_ino, name, store)
                    } else {
                        created
                    };
                    file.and_then(|(ino, attr)| match attr.kind {
                        VfsKind::Dir => Err(VfsError::IsDir),
                        VfsKind::Symlink => Err(VfsError::Exist),
                        VfsKind::File => {
                            if attrs.mode.is_none() && attrs.size.is_none() && attrs.mtime_sec.is_none() {
                                Ok((ino, attr))
                            } else {
                                vfs.setattr(ino, attrs.mode, attrs.size, attrs.mtime_sec, now_sec, store)
                                    .map(|updated| (ino, updated))
                            }
                        }
                    })
                }
            } else {
                r.sattr3(now_sec)?;
                if proc_id == NFS_PROC_MKDIR {
                    r.accept(xid, out)?;
                    vfs.mkdir(dir_ino, name, now_sec, store)
                } else {
                    let target = r.opaque()?;
                    if target.len() > 1024 {
                        return None;
                    }
                    r.accept(xid, out)?;
                    vfs.symlink(dir_ino, name, target, now_sec, store)
                }
            };
            match result {
                Ok((child_ino, child_attr)) => {
                    put_u32(out, NFS3_OK);
                    put_u32(out, 1); // post_op_fh3 present
                    put_fh(out, child_ino);
                    put_post_op_attr(out, Some(child_attr));
                }
                Err(e) => put_u32(out, vfs_err_to_nfs3(e)),
            }
            put_wcc_data(out, vfs.getattr(dir_ino, store).ok());
        }

        NFS_PROC_REMOVE | NFS_PROC_RMDIR => {
            let (dir_ino, name) = r.diropargs()?;
            r.accept(xid, out)?;
            let result = if proc_id == NFS_PROC_REMOVE {
                vfs.remove(dir_ino, name, now_sec, store)
            } else {
                vfs.rmdir(dir_ino, name, now_sec, store)
            };
            put_u32(out, result.map_or_else(vfs_err_to_nfs3, |()| NFS3_OK));
            put_wcc_data(out, vfs.getattr(dir_ino, store).ok());
        }

        NFS_PROC_RENAME => {
            let (from_dir, from_name) = r.diropargs()?;
            let (to_dir, to_name) = r.diropargs()?;
            r.accept(xid, out)?;
            let result = vfs.rename(from_dir, from_name, to_dir, to_name, now_sec, store);
            put_u32(out, result.map_or_else(vfs_err_to_nfs3, |()| NFS3_OK));
            put_wcc_data(out, vfs.getattr(from_dir, store).ok());
            put_wcc_data(out, vfs.getattr(to_dir, store).ok());
        }

        NFS_PROC_READDIR | NFS_PROC_READDIRPLUS => {
            let dir_ino = r.fh()?;
            let cookie = r.u64()?;
            r.fixed(8)?; // cookieverf
            let plus = proc_id == NFS_PROC_READDIRPLUS;
            let (mut dir_budget, limit, extra) = if plus {
                (usize::try_from(r.u32()?).ok()?, 512, 88 + 16)
            } else {
                (usize::MAX, 2048, 0)
            };
            let count = usize::try_from(r.u32()?).ok()?;
            r.accept(xid, out)?;
            // Status, post_op_attr, cookie verifier, list terminator and EOF.
            let overhead = 4 + 88 + 8 + 8;
            let mut budget = count.saturating_sub(overhead);
            let max_entries = (budget / (28 + extra)).min(dir_budget / 28).clamp(1, limit);
            match vfs.readdir(dir_ino, cookie, max_entries, store) {
                Ok((entries, mut eof)) => {
                    let first = match entries.first() {
                        Some(e) => pad4(e.name.len())?.checked_add(24)?,
                        None => 0,
                    };
                    if count < overhead || first > dir_budget || first > budget.saturating_sub(extra) {
                        put_u32(out, NFS3ERR_TOOSMALL);
                        put_post_op_attr(out, vfs.getattr(dir_ino, store).ok());
                        return Some(());
                    }
                    put_u32(out, NFS3_OK);
                    put_post_op_attr(out, vfs.getattr(dir_ino, store).ok());
                    out.extend_from_slice(&[0u8; 8]); // cookieverf
                    for e in entries.iter() {
                        let size = pad4(e.name.len())?.checked_add(24)?;
                        let total = size.checked_add(extra)?;
                        if size > dir_budget || total > budget {
                            eof = false;
                            break;
                        }
                        dir_budget -= size;
                        budget -= total;
                        put_u32(out, 1); // value_follows
                        put_u64(out, e.ino);
                        put_opaque(out, e.name.as_bytes())?;
                        put_u64(out, e.cookie);
                        if plus {
                            put_post_op_attr(out, Some(e.attr));
                            put_u32(out, 1); // name_handle present
                            put_fh(out, e.ino);
                        }
                    }
                    put_u32(out, 0); // end of list
                    put_u32(out, u32::from(eof));
                }
                Err(e) => {
                    put_u32(out, vfs_err_to_nfs3(e));
                    put_post_op_attr(out, vfs.getattr(dir_ino, store).ok());
                }
            }
        }

        NFS_PROC_FSSTAT => {
            let ino = r.fh()?;
            r.accept(xid, out)?;
            if !put_fs_status(out, vfs.getattr(ino, store)) {
                return Some(());
            }
            let total_bytes: u64 = 1u64 << 40; // 1 TiB virtual capacity
            let free_bytes: u64 = if vfs.opts().read_only { 0 } else { total_bytes / 2 };
            put_u64(out, total_bytes);
            put_u64(out, free_bytes);
            put_u64(out, free_bytes);
            let total = crate::offset(vfs.opts().limits.most_inodes);
            let free = total.saturating_sub(vfs.stats().total_inodes);
            put_u64(out, total);
            put_u64(out, free);
            put_u64(out, free);
            put_u32(out, 0); // invarsec
        }

        NFS_PROC_FSINFO => {
            let ino = r.fh()?;
            r.accept(xid, out)?;
            if !put_fs_status(out, vfs.getattr(ino, store)) {
                return Some(());
            }
            put_u32(out, MAX_TRANSFER_BYTES); // rtmax
            put_u32(out, 65_536); // rtpref
            put_u32(out, 4096); // rtmult
            put_u32(out, MAX_TRANSFER_BYTES); // wtmax
            put_u32(out, 65_536); // wtpref
            put_u32(out, 4096); // wtmult
            put_u32(out, 65_536); // dtpref
            put_u64(out, crate::offset(vfs.opts().limits.most_file_bytes)); // maxfilesize
            put_u32(out, 1); // time_delta.seconds
            put_u32(out, 0); // time_delta.nseconds
            put_u32(out, 0x001a); // FSF3_SYMLINK | FSF3_HOMOGENEOUS | FSF3_CANSETTIME
        }

        NFS_PROC_PATHCONF => {
            let ino = r.fh()?;
            r.accept(xid, out)?;
            if !put_fs_status(out, vfs.getattr(ino, store)) {
                return Some(());
            }
            put_u32(out, 32_767); // linkmax
            put_u32(out, 255); // name_max
            put_u32(out, 1); // no_trunc = true
            put_u32(out, 1); // chown_restricted = true
            put_u32(out, 0); // case_insensitive = false
            put_u32(out, 1); // case_preserving = true
        }

        NFS_PROC_COMMIT => {
            // COMMIT3res carries only WCC and the same verifier as WRITE.
            let ino = r.fh()?;
            r.u64()?;
            r.u32()?;
            r.accept(xid, out)?;
            match vfs.getattr(ino, store) {
                Ok(attr) => {
                    put_u32(out, NFS3_OK);
                    put_wcc_data(out, Some(attr));
                    out.extend_from_slice(&WRITE_VERF);
                }
                Err(e) => {
                    put_u32(out, vfs_err_to_nfs3(e));
                    put_wcc_data(out, None);
                }
            }
        }

        _ => {
            write_rpc_reply_header(xid, ACCEPT_PROC_UNAVAIL, out);
        }
    }
    Some(())
}

fn vfs_err_to_nfs3(e: VfsError) -> u32 {
    match e {
        VfsError::NoEnt => NFS3ERR_NOENT,
        VfsError::Exist => NFS3ERR_EXIST,
        VfsError::NotDir => NFS3ERR_NOTDIR,
        VfsError::IsDir => NFS3ERR_ISDIR,
        VfsError::NotEmpty => NFS3ERR_NOTEMPTY,
        VfsError::ReadOnly => NFS3ERR_ROFS,
        VfsError::Inval => NFS3ERR_INVAL,
        VfsError::NameTooLong => NFS3ERR_NAMETOOLONG,
        VfsError::NoSpc => NFS3ERR_NOSPC,
        VfsError::Io(_) => NFS3ERR_IO,
    }
}

// ---------------------------------------------------------------------------
// XDR Reader & Writer Primitives (RFC 4506)
// ---------------------------------------------------------------------------

struct ParsedSattr3 {
    mode: Option<u32>,
    size: Option<u64>,
    mtime_sec: Option<u32>,
}

struct XdrReader<'b> {
    buf: &'b [u8],
    at: usize,
}

impl<'b> XdrReader<'b> {
    fn new(buf: &'b [u8]) -> XdrReader<'b> {
        XdrReader { buf, at: 0 }
    }

    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_be_bytes(self.fixed(4)?.try_into().ok()?))
    }

    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_be_bytes(self.fixed(8)?.try_into().ok()?))
    }

    fn fixed(&mut self, len: usize) -> Option<&'b [u8]> {
        let end = self.at.checked_add(len)?;
        let next = end.checked_add((4 - (len & 3)) & 3)?;
        if self.buf.get(end..next)?.iter().any(|&b| b != 0) {
            return None;
        }
        let s = self.buf.get(self.at..end)?;
        self.at = next;
        Some(s)
    }

    fn auth(&mut self) -> Option<()> {
        let flavor = self.u32()?;
        let body = self.opaque()?;
        (body.len() <= 400 && (flavor != 0 || body.is_empty())).then_some(())
    }

    fn finish(&self) -> Option<()> {
        (self.at == self.buf.len()).then_some(())
    }

    fn accept(&self, xid: u32, out: &mut CapVec<u8>) -> Option<()> using alloc: Alloc<'_> {
        self.finish()?;
        write_rpc_reply_header(xid, ACCEPT_SUCCESS, out);
        Some(())
    }

    fn boolean(&mut self) -> Option<bool> {
        match self.u32()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    fn time(&mut self) -> Option<(u32, u32)> {
        let sec = self.u32()?;
        let nsec = self.u32()?;
        (nsec < 1_000_000_000).then_some((sec, nsec))
    }

    fn opaque(&mut self) -> Option<&'b [u8]> {
        let len = usize::try_from(self.u32()?).ok()?;
        self.fixed(len)
    }

    fn fh(&mut self) -> Option<u64> {
        Some(u64::from_be_bytes(self.opaque()?.try_into().ok()?))
    }

    fn lookup_args(&mut self) -> Option<(u64, &'b str)> {
        let dir_ino = self.fh()?;
        let name_bytes = self.opaque()?;
        if name_bytes.len() > 255 {
            return None;
        }
        let name = core::str::from_utf8(name_bytes).ok()?;
        if name != "." && name != ".." && !crate::valid_worktree_component(name_bytes) {
            return None;
        }
        Some((dir_ino, name))
    }

    fn diropargs(&mut self) -> Option<(u64, &'b str)> {
        let (dir_ino, name) = self.lookup_args()?;
        if name == "." || name == ".." {
            return None;
        }
        Some((dir_ino, name))
    }

    fn sattr3(&mut self, now_sec: u32) -> Option<ParsedSattr3> {
        // mode
        let mode = if self.boolean()? { Some(self.u32()?) } else { None };
        // uid
        if self.boolean()? {
            self.u32()?;
        }
        // gid
        if self.boolean()? {
            self.u32()?;
        }
        // size
        let size = if self.boolean()? { Some(self.u64()?) } else { None };
        // atime (0=DONT_CHANGE, 1=SET_TO_SERVER_TIME, 2=SET_TO_CLIENT_TIME)
        match self.u32()? {
            0 | 1 => {}
            2 => {
                self.time()?;
            }
            _ => return None,
        }
        // mtime
        let mtime_sec = match self.u32()? {
            0 => None,
            1 => Some(now_sec),
            2 => Some(self.time()?.0),
            _ => return None,
        };
        Some(ParsedSattr3 { mode, size, mtime_sec })
    }
}

#[inline]
fn pad4(len: usize) -> Option<usize> {
    len.checked_add(3).map(|v| v & !3)
}

#[inline]
fn put_u32(out: &mut CapVec<u8>, v: u32) using alloc: Alloc<'_> {
    out.extend_from_slice(&v.to_be_bytes());
}

#[inline]
fn put_u64(out: &mut CapVec<u8>, v: u64) using alloc: Alloc<'_> {
    out.extend_from_slice(&v.to_be_bytes());
}

fn put_opaque(out: &mut CapVec<u8>, data: &[u8]) -> Option<()> using alloc: Alloc<'_> {
    put_u32(out, u32::try_from(data.len()).ok()?);
    out.extend_from_slice(data);
    let pad = (4 - (data.len() & 3)) & 3;
    for _ in 0..pad {
        out.push(0);
    }
    Some(())
}

fn put_fh(out: &mut CapVec<u8>, ino: u64) using alloc: Alloc<'_> {
    put_u32(out, 8);
    out.extend_from_slice(&ino.to_be_bytes());
}

fn write_rpc_reply_header(xid: u32, accept_stat: u32, out: &mut CapVec<u8>) using alloc: Alloc<'_> {
    put_u32(out, xid);
    put_u32(out, RPC_REPLY);
    put_u32(out, MSG_ACCEPTED);
    put_u32(out, 0); // AUTH_NONE flavor
    put_u32(out, 0); // AUTH_NONE len
    put_u32(out, accept_stat);
}

fn put_fattr3(out: &mut CapVec<u8>, a: VfsAttr) using alloc: Alloc<'_> {
    let ftype = match a.kind {
        VfsKind::File => NF3REG,
        VfsKind::Dir => NF3DIR,
        VfsKind::Symlink => NF3LNK,
    };
    let blocks = a.size / 4096 + u64::from(a.size % 4096 != 0);
    let used = blocks.saturating_mul(4096);
    put_u32(out, ftype);
    put_u32(out, a.mode & 0o7777);
    put_u32(out, a.nlink);
    put_u32(out, a.uid);
    put_u32(out, a.gid);
    put_u64(out, a.size);
    put_u64(out, used);
    put_u32(out, 0); // rdev.specdata1
    put_u32(out, 0); // rdev.specdata2
    put_u64(out, 1); // fsid
    put_u64(out, a.ino); // fileid
    put_u32(out, a.mtime_sec); // atime.sec
    put_u32(out, 0); // atime.nsec
    put_u32(out, a.mtime_sec); // mtime.sec
    put_u32(out, 0); // mtime.nsec
    put_u32(out, a.ctime_sec); // ctime.sec
    put_u32(out, 0); // ctime.nsec
}

fn put_post_op_attr(out: &mut CapVec<u8>, attr: Option<VfsAttr>) using alloc: Alloc<'_> {
    match attr {
        Some(a) => {
            put_u32(out, 1);
            put_fattr3(out, a);
        }
        None => put_u32(out, 0),
    }
}

fn put_fs_status(out: &mut CapVec<u8>, result: Result<VfsAttr, VfsError>) -> bool using alloc: Alloc<'_> {
    match result {
        Ok(attr) => {
            put_u32(out, NFS3_OK);
            put_post_op_attr(out, Some(attr));
            true
        }
        Err(e) => {
            put_u32(out, vfs_err_to_nfs3(e));
            put_post_op_attr(out, None);
            false
        }
    }
}

fn put_wcc_data(out: &mut CapVec<u8>, post: Option<VfsAttr>) using alloc: Alloc<'_> {
    put_u32(out, 0); // pre_op_attr = None
    put_post_op_attr(out, post);
}
