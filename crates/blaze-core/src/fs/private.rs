//! [`crate::Effect::Private`]: a directory made the user's alone, and checked to be with
//! everything under it.
//!
//! On Unix that is each file's owner and mode. The directory is made 0o700 and kept so, so what
//! blaze writes in it is reached by no one else whatever the umask gave each file; a file under
//! it is refused for being another user's or anyone's to write, and for its group's to write
//! while the directory lets its group in. On Windows it is the owner and the access list: a
//! directory made under the user's profile inherits one that lets in the user, the system and
//! the administrators, and one that lets anyone else write is refused.

use std::{io, path::Path};

use blaze_own::Share;

use crate::{Access, FileName};

/// Checks that a single directory `dir` (without walking its children or mutating its mode)
/// belongs to the current user, is not writable by group or others, and on macOS has no extended
/// ACL entries (`ACL_TYPE_EXTENDED`, issue #1617). Returns `Err(NotFound)` if `dir` does not
/// exist yet.
pub fn check_dir_private(dir: &Path) -> io::Result<Access> {
    os::check_single(dir)
}

/// `#![no_std]`-friendly wrapper around [`check_dir_private`] for `bstd::fs::Fs::home`: checks
/// `<home>/<folder>` on the host filesystem, returning `None` when absent or `Access::Alone`,
/// or `Some((full_path, access))` when the directory is not private to this user (wrong owner,
/// group/other write bits, macOS extended ACL, or unreadable metadata).
pub fn check_home_dir_private(home: &str, folder: &str) -> Option<(std::string::String, Access)> {
    let full = Path::new(home).join(folder);
    match check_dir_private(&full) {
        Ok(Access::Alone) => None,
        Ok(access) => Some((full.to_string_lossy().into_owned(), access)),
        Err(err) if err.kind() == io::ErrorKind::NotFound => None,
        Err(_) => Some((full.to_string_lossy().into_owned(), Access::Unknown)),
    }
}

/// See [`crate::Effect::Private`]. `dir` is the path of `name`.
pub(crate) fn private(dir: &Path, name: &FileName) -> io::Result<Option<(FileName, Access)>> {
    os::make(dir)?;
    let (access, gate) = os::top(dir)?;
    if access != Access::Alone {
        // clone: the refusal names the directory
        return Ok(Some((name.share(), access)));
    }
    os::close(dir)?;
    let start = name.as_str().len() + 1;
    // clone: the listing's name of the store, a refcount.
    for (file, _) in super::list(dir, &crate::DirName::Named(name.share()))? {
        // alloc: once per file of the store, at its open
        let relative = file.as_str().get(start..).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, "invalid store-relative name")
        })?;
        let path = dir.join(relative);
        match os::under(&path, &gate) {
            Ok(Access::Alone) => {}
            Ok(access) => return Ok(Some((file, access))),
            // Removed since it was listed: there is nothing of it to trust.
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            // alloc: an error path
            Err(error) => {
                return Err(io::Error::new(error.kind(), format!("{}: {error}", path.display())));
            }
        }
    }
    Ok(None)
}

#[cfg(unix)]
mod os {
    use std::{
        io,
        os::unix::fs::{DirBuilderExt as _, MetadataExt as _, PermissionsExt as _},
        path::Path,
    };

    use blaze_sys::posix::types::uid_t;
    use crate::Access;

    /// What the bits of a file under the directory must not have, and whose it must be.
    pub(super) struct Gate {
        user: uid_t,
        refused: u32,
    }

    pub(super) fn make(dir: &Path) -> io::Result<()> {
        std::fs::DirBuilder::new().recursive(true).mode(0o700).create(dir)
    }

    /// Checks `dir` alone (owner, group/other write bits, and on macOS extended ACL) without
    /// mutating permissions or recursing into children.
    pub(super) fn check_single(dir: &Path) -> io::Result<Access> {
        let meta = std::fs::metadata(dir)?;
        let user = crate::raw::euid();
        let access = of(&meta, user, 0o022);
        if access != Access::Alone {
            return Ok(access);
        }
        check_acl(dir)
    }

    /// The directory's access, and what of a file's bits under it lets someone else write it:
    /// others' always, the group's while the directory lets its group through. Also takes the
    /// group's and others' bits off the directory in one `metadata` call when already needed.
    pub(super) fn top(dir: &Path) -> io::Result<(Access, Gate)> {
        let meta = std::fs::metadata(dir)?;
        let user = crate::raw::euid();
        let mode = meta.mode();
        let refused = if mode & 0o010 != 0 { 0o022 } else { 0o002 };
        let mut access = of(&meta, user, 0o022);
        if access == Access::Alone {
            access = check_acl(dir)?;
        }
        if access == Access::Alone && mode & 0o077 != 0 {
            let mut permissions = meta.permissions();
            permissions.set_mode(mode & !0o077);
            std::fs::set_permissions(dir, permissions)?;
        }
        Ok((access, Gate { user, refused }))
    }

    /// Already closed in [`top`] when `Access::Alone`.
    pub(super) fn close(_dir: &Path) -> io::Result<()> {
        Ok(())
    }

    pub(super) fn under(path: &Path, gate: &Gate) -> io::Result<Access> {
        let access = of(&std::fs::metadata(path)?, gate.user, gate.refused);
        if access != Access::Alone {
            return Ok(access);
        }
        check_acl(path)
    }

    /// On macOS, refuses any path carrying an extended ACL (`ACL_TYPE_EXTENDED`, issue #1617)
    /// because an inherited ACL can grant read/write/connect access that POSIX `0700` hides.
    #[cfg(target_os = "macos")]
    fn check_acl(path: &Path) -> io::Result<Access> {
        let Ok(cpath) = std::ffi::CString::new(path.as_os_str().as_encoded_bytes()) else {
            return Ok(Access::Unknown);
        };
        match blaze_sys::macos::has_extended_acl(&cpath) {
            Ok(true) => Ok(Access::ExtendedAcl),
            Ok(false) => Ok(Access::Alone),
            Err(errno) => Err(io::Error::from_raw_os_error(i32::from(errno.raw()))),
        }
    }

    #[cfg(not(target_os = "macos"))]
    fn check_acl(_path: &Path) -> io::Result<Access> {
        Ok(Access::Alone)
    }

    fn of(meta: &std::fs::Metadata, user: uid_t, refused: u32) -> Access {
        if meta.uid() != user {
            Access::OtherUser
        } else if meta.mode() & refused != 0 {
            Access::OthersWrite
        } else {
            Access::Alone
        }
    }
}

#[cfg(windows)]
/// Check the open handle before reading or writing secret bytes. Unlike a directory
/// integrity check, no permission (including read access) is allowed to other users.
pub fn check_secret_file(file: &std::fs::File) -> io::Result<()> {
    os::require_private_handle(file)
}

#[cfg(windows)]
#[expect(unsafe_code, reason = "GetSecurityInfo, the token's user and the access list's entries")]
mod os {
    use std::{
        ffi::c_void,
        fs::OpenOptions,
        io,
        os::windows::{fs::OpenOptionsExt as _, io::AsRawHandle as _},
        path::Path,
        ptr,
    };

    use blaze_sys::windows::{
        Handle,
        foundation::{CloseHandle, ERROR_INSUFFICIENT_BUFFER, ERROR_SUCCESS, LocalFree},
        fs::{FILE_FLAG_BACKUP_SEMANTICS, READ_CONTROL},
        security::{
            ACL, DACL_SECURITY_INFORMATION, EqualSid, GetAce, GetSecurityInfo,
            GetTokenInformation, IsWellKnownSid, OWNER_SECURITY_INFORMATION, PSID, SE_FILE_OBJECT,
            TOKEN_QUERY, TOKEN_USER, TokenUser, WinBuiltinAdministratorsSid,
            WinCreatorOwnerRightsSid, WinLocalSystemSid,
        },
        threading::{GetCurrentProcess, OpenProcessToken},
    };

    use crate::Access;

    /// The kinds of entry that let someone in and that keep someone out. Any other kind lets in
    /// on a condition this does not evaluate, and is taken to let in.
    const ALLOWED: u8 = 0;
    const DENIED: u8 = 1;
    /// An entry with this is for what is made in a directory and not for the directory.
    const INHERIT_ONLY: u8 = 0x8;

    /// What changes a file or what is in a directory, or who may: writing and appending (in a
    /// directory, adding a file and adding a directory), deleting it or what is in it, changing
    /// its list or its owner, and the generic rights that stand for those.
    const WRITES: u32 =
        0x2 | 0x4 | 0x40 | 0x0001_0000 | 0x0004_0000 | 0x0008_0000 | 0x4000_0000 | 0x1000_0000;

    /// The identifier of the user the process runs as, in the buffer that holds it: a
    /// `TOKEN_USER` at its start, in words so that it is aligned.
    pub(super) struct Gate(Vec<u64>);

    impl Gate {
        fn user(&self) -> PSID {
            // SAFETY: the buffer holds what `GetTokenInformation` wrote, which starts with a
            // `TOKEN_USER`; its `Sid` points into the buffer, which lives as long as `self`.
            unsafe { (*self.0.as_ptr().cast::<TOKEN_USER>()).User.Sid }
        }
    }

    /// A handle that is closed when this is dropped.
    struct Token(Handle);

    impl Drop for Token {
        fn drop(&mut self) {
            // SAFETY: the handle was opened by `OpenProcessToken` and is closed once, here.
            unsafe { CloseHandle(self.0) };
        }
    }

    /// What `GetSecurityInfo` allocated, freed when this is dropped.
    struct Descriptor(*mut c_void);

    impl Drop for Descriptor {
        fn drop(&mut self) {
            // SAFETY: the pointer came from `GetSecurityInfo`, which says to free it so; once.
            unsafe { LocalFree(self.0) };
        }
    }

    pub(super) fn make(dir: &Path) -> io::Result<()> {
        std::fs::create_dir_all(dir)
    }

    pub(super) fn check_single(dir: &Path) -> io::Result<Access> {
        let gate = Gate(user()?);
        of(dir, &gate)
    }

    pub(super) fn top(dir: &Path) -> io::Result<(Access, Gate)> {
        let gate = Gate(user()?);
        Ok((of(dir, &gate)?, gate))
    }

    /// Nothing: a directory's list is what it inherited, and one that lets others in is refused.
    pub(super) fn close(_: &Path) -> io::Result<()> {
        Ok(())
    }

    pub(super) fn under(path: &Path, gate: &Gate) -> io::Result<Access> {
        of(path, gate)
    }

    fn user() -> io::Result<Vec<u64>> {
        let mut token = Handle::NULL;
        // SAFETY: `GetCurrentProcess` takes nothing and returns the process's pseudo-handle,
        // which needs no closing; `token` is where the token's handle goes.
        if !unsafe { OpenProcessToken(GetCurrentProcess(), TOKEN_QUERY, &mut token) }.is_true() {
            return Err(io::Error::last_os_error());
        }
        let token = Token(token);
        let mut len = 0;
        // SAFETY: with no buffer the call only says how long one has to be, in `len`.
        let probe = unsafe { GetTokenInformation(token.0, TokenUser, ptr::null_mut(), 0, &mut len) };
        if probe.is_true() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "TokenUser probe returned no user"));
        }
        let error = io::Error::last_os_error();
        if error.raw_os_error() != Some(i32::try_from(ERROR_INSUFFICIENT_BUFFER).map_err(io::Error::other)?) {
            return Err(error);
        }
        let room = len;
        let bytes = usize::try_from(room).map_err(io::Error::other)?;
        if bytes < size_of::<TOKEN_USER>() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "short TOKEN_USER buffer"));
        }
        // alloc: once per check, the token's user
        let words = crate::chunks_for(bytes, size_of::<u64>());
        let mut buffer = Vec::new();
        buffer.try_reserve_exact(words).map_err(io::Error::other)?;
        buffer.resize(words, 0u64);
        // SAFETY: the aligned buffer holds at least the original `room` bytes.
        let got = unsafe {
            GetTokenInformation(token.0, TokenUser, buffer.as_mut_ptr().cast(), room, &mut len)
        };
        if !got.is_true() {
            return Err(io::Error::last_os_error());
        }
        if len > room || usize::try_from(len).map_err(io::Error::other)? < size_of::<TOKEN_USER>() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid TOKEN_USER length"));
        }
        Ok(buffer)
    }

    /// Whether `sid` is the user, the system or the administrators.
    ///
    /// # Safety
    ///
    /// `sid` and `user` point at valid identifiers.
    unsafe fn trusted(sid: PSID, user: PSID) -> bool {
        // SAFETY: both are valid identifiers, by the caller.
        unsafe {
            EqualSid(sid, user).is_true()
                || IsWellKnownSid(sid, WinLocalSystemSid).is_true()
                || IsWellKnownSid(sid, WinBuiltinAdministratorsSid).is_true()
        }
    }

    fn of(path: &Path, gate: &Gate) -> io::Result<Access> {
        let file = OpenOptions::new()
            .access_mode(READ_CONTROL)
            .custom_flags(FILE_FLAG_BACKUP_SEMANTICS)
            .open(path)?;
        handle_access(&file, gate, WRITES)
    }

    pub(super) fn require_private_handle(file: &std::fs::File) -> io::Result<()> {
        let gate = Gate(user()?);
        match handle_access(file, &gate, u32::MAX)? {
            Access::Alone => Ok(()),
            _ => Err(io::Error::from(io::ErrorKind::PermissionDenied)),
        }
    }

    fn handle_access(file: &std::fs::File, gate: &Gate, refused: u32) -> io::Result<Access> {
        let user = gate.user();
        let (mut owner, mut list): (PSID, *mut ACL) = (ptr::null_mut(), ptr::null_mut());
        let mut descriptor = ptr::null_mut();
        // SAFETY: the handle is of an open file, opened with `READ_CONTROL`; the three pointers
        // are where the owner, the list and the descriptor that holds both are put.
        let status = unsafe {
            GetSecurityInfo(
                Handle::from_raw(file.as_raw_handle()),
                SE_FILE_OBJECT,
                OWNER_SECURITY_INFORMATION | DACL_SECURITY_INFORMATION,
                &mut owner,
                ptr::null_mut(),
                &mut list,
                ptr::null_mut(),
                &mut descriptor,
            )
        };
        if status != ERROR_SUCCESS {
            return Ok(Access::Unknown);
        }
        let _descriptor = Descriptor(descriptor);
        // SAFETY: `owner` is in the descriptor, which is alive, and `user` in the gate's buffer.
        if owner.is_null() || !unsafe { trusted(owner, user) } {
            return Ok(Access::OtherUser);
        }
        // No list at all lets everyone do everything.
        if list.is_null() {
            return Ok(Access::OthersWrite);
        }
        // SAFETY: `list` is in the descriptor, which is alive.
        let entries = unsafe { (*list).AceCount };
        for at in 0..u32::from(entries) {
            let mut entry: *mut c_void = ptr::null_mut();
            // SAFETY: `list` is a valid list and `at` is below its count of entries.
            if !unsafe { GetAce(list, at, &mut entry) }.is_true() {
                return Ok(Access::Unknown);
            }
            if entry.is_null() {
                return Ok(Access::Unknown);
            }
            // SAFETY: GetAce returns a live ACE_HEADER. Only its four bytes are common.
            let [kind, flags, lo, hi] = unsafe { entry.cast::<[u8; 4]>().read_unaligned() };
            let size = usize::from(u16::from_le_bytes([lo, hi]));
            if kind == DENIED || flags & INHERIT_ONLY != 0 {
                continue;
            }
            if size < 8 {
                return Ok(Access::Unknown);
            }
            // SAFETY: the checked entry contains four mask bytes after the header.
            let mask = unsafe { entry.byte_add(4).cast::<u32>().read_unaligned() };
            if mask & refused == 0 {
                continue;
            }
            if kind != ALLOWED || size < 16 {
                return Ok(Access::Unknown);
            }
            // SAFETY: ACCESS_ALLOWED_ACE has its SID at byte 8. The eight-byte SID
            // header fits, including its subauthority count at byte 1.
            let sid: PSID = unsafe { entry.byte_add(8) };
            // SAFETY: the SID header is in the live entry as checked above.
            let count = unsafe { sid.cast::<u8>().add(1).read() };
            if 16 + usize::from(count) * size_of::<u32>() > size {
                return Ok(Access::Unknown);
            }
            // SAFETY: `sid` is in the list, which the descriptor keeps alive, and `user` in the
            // gate's buffer; the owner's own rights are the owner's, who was found trusted.
            let known =
                unsafe { trusted(sid, user) || IsWellKnownSid(sid, WinCreatorOwnerRightsSid).is_true() };
            if !known {
                return Ok(Access::OthersWrite);
            }
        }
        Ok(Access::Alone)
    }
}

#[cfg(test)]
mod tests;
