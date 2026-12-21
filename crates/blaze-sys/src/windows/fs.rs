//! Files, directories and names: `Win32::Storage::FileSystem`, declared from the Win32 API
//! reference (fileapi.h, winbase.h, minwinbase.h, winnt.h) as windows-sys 0.61.2 has them.
//!
//! The declarations keep the Win32 names and the windows-sys aliases (`FILE_SHARE_MODE`,
//! `FILE_FLAGS_AND_ATTRIBUTES`, ...); a handle is a [`Handle`], a `BOOL` a [`Bool`]. Below them
//! is a small set of typed wrappers for the calls the tree makes most, each taking a
//! [`WideCStr`] for a path, so a path without its NUL is a refusal at construction and not a
//! read past the end.

use core::ffi::c_void;
use core::mem::{MaybeUninit, align_of, size_of};

use super::foundation::FILETIME;
use super::io::{LPOVERLAPPED_COMPLETION_ROUTINE, OVERLAPPED, checked_count};
use super::security::SECURITY_ATTRIBUTES;
use super::{Bool, GUID, Handle, PCWSTR, PWSTR, WinError, clamp_usize_to_u32, u32_to_usize};

// ---- Aliases ---------------------------------------------------------------------------------

/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ACCESS_RIGHTS
pub type FILE_ACCESS_RIGHTS = u32;
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ACTION
pub type FILE_ACTION = u32;
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_CREATION_DISPOSITION
pub type FILE_CREATION_DISPOSITION = u32;
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_FLAGS_AND_ATTRIBUTES
pub type FILE_FLAGS_AND_ATTRIBUTES = u32;
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ID_TYPE
pub type FILE_ID_TYPE = i32;
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_INFO_BY_HANDLE_CLASS
pub type FILE_INFO_BY_HANDLE_CLASS = i32;
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_NOTIFY_CHANGE
pub type FILE_NOTIFY_CHANGE = u32;
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_SHARE_MODE
pub type FILE_SHARE_MODE = u32;
/// replaces windows_sys::Win32::Storage::FileSystem::GETFINALPATHNAMEBYHANDLE_FLAGS
pub type GETFINALPATHNAMEBYHANDLE_FLAGS = u32;
/// replaces windows_sys::Win32::Storage::FileSystem::MOVE_FILE_FLAGS
pub type MOVE_FILE_FLAGS = u32;

// ---- Constants -------------------------------------------------------------------------------

/// `CREATE_NEW` (fileapi.h): create, failing if the file exists.
/// replaces windows_sys::Win32::Storage::FileSystem::CREATE_NEW
pub const CREATE_NEW: FILE_CREATION_DISPOSITION = 1u32;
/// `CREATE_ALWAYS` (fileapi.h): create or truncate an existing file.
/// replaces windows_sys::Win32::Storage::FileSystem::CREATE_ALWAYS
pub const CREATE_ALWAYS: FILE_CREATION_DISPOSITION = 2u32;
/// `OPEN_EXISTING` (fileapi.h).
/// replaces windows_sys::Win32::Storage::FileSystem::OPEN_EXISTING
pub const OPEN_EXISTING: FILE_CREATION_DISPOSITION = 3u32;
/// `OPEN_ALWAYS` (fileapi.h): open, creating it if absent.
/// replaces windows_sys::Win32::Storage::FileSystem::OPEN_ALWAYS
pub const OPEN_ALWAYS: FILE_CREATION_DISPOSITION = 4u32;
/// `TRUNCATE_EXISTING` (fileapi.h): open an existing file and truncate it to zero bytes.
/// replaces windows_sys::Win32::Storage::FileSystem::TRUNCATE_EXISTING
pub const TRUNCATE_EXISTING: FILE_CREATION_DISPOSITION = 5u32;

/// `ExtendedFileIdType` (winbase.h): a `FILE_ID_DESCRIPTOR` holding a `FILE_ID_128`.
/// replaces windows_sys::Win32::Storage::FileSystem::ExtendedFileIdType
pub const ExtendedFileIdType: FILE_ID_TYPE = 2i32;

/// `FILE_ACTION_ADDED` (winnt.h): a `FILE_NOTIFY_INFORMATION` action.
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ACTION_ADDED
pub const FILE_ACTION_ADDED: FILE_ACTION = 1u32;
/// `FILE_ACTION_REMOVED` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ACTION_REMOVED
pub const FILE_ACTION_REMOVED: FILE_ACTION = 2u32;
/// `FILE_ACTION_MODIFIED` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ACTION_MODIFIED
pub const FILE_ACTION_MODIFIED: FILE_ACTION = 3u32;
/// `FILE_ACTION_RENAMED_OLD_NAME` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ACTION_RENAMED_OLD_NAME
pub const FILE_ACTION_RENAMED_OLD_NAME: FILE_ACTION = 4u32;
/// `FILE_ACTION_RENAMED_NEW_NAME` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ACTION_RENAMED_NEW_NAME
pub const FILE_ACTION_RENAMED_NEW_NAME: FILE_ACTION = 5u32;

/// `DELETE` (winnt.h): standard right to delete or rename an object.
/// replaces windows_sys::Win32::Storage::FileSystem::DELETE
pub const DELETE: FILE_ACCESS_RIGHTS = 0x0001_0000u32;

/// `FILE_LIST_DIRECTORY` (winnt.h; the same bit as `FILE_READ_DATA`).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_LIST_DIRECTORY
pub const FILE_LIST_DIRECTORY: FILE_ACCESS_RIGHTS = 1u32;
/// `FILE_APPEND_DATA` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_APPEND_DATA
pub const FILE_APPEND_DATA: FILE_ACCESS_RIGHTS = 4u32;
/// `FILE_TRAVERSE` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_TRAVERSE
pub const FILE_TRAVERSE: FILE_ACCESS_RIGHTS = 32u32;
/// `FILE_READ_ATTRIBUTES` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_READ_ATTRIBUTES
pub const FILE_READ_ATTRIBUTES: FILE_ACCESS_RIGHTS = 128u32;
/// `FILE_WRITE_ATTRIBUTES` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_WRITE_ATTRIBUTES
pub const FILE_WRITE_ATTRIBUTES: FILE_ACCESS_RIGHTS = 256u32;
/// `READ_CONTROL` (winnt.h): read the security descriptor, owner and DACL.
/// replaces windows_sys::Win32::Storage::FileSystem::READ_CONTROL
pub const READ_CONTROL: FILE_ACCESS_RIGHTS = 131072u32;
/// `FILE_READ_DATA` (winnt.h): read a file's data, or a pipe's.
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_READ_DATA
pub const FILE_READ_DATA: FILE_ACCESS_RIGHTS = 1u32;
/// `FILE_WRITE_DATA` (winnt.h): write a file's data, or a pipe's.
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_WRITE_DATA
pub const FILE_WRITE_DATA: FILE_ACCESS_RIGHTS = 2u32;
/// `SYNCHRONIZE` (winnt.h): wait on the object.
/// replaces windows_sys::Win32::Storage::FileSystem::SYNCHRONIZE
pub const SYNCHRONIZE: FILE_ACCESS_RIGHTS = 1048576u32;
/// `FILE_ALL_ACCESS` (winnt.h): every right a file or pipe has.
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ALL_ACCESS
pub const FILE_ALL_ACCESS: FILE_ACCESS_RIGHTS = 2032127u32;

/// `FILE_ATTRIBUTE_READONLY` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ATTRIBUTE_READONLY
pub const FILE_ATTRIBUTE_READONLY: FILE_FLAGS_AND_ATTRIBUTES = 1u32;
/// `FILE_ATTRIBUTE_DIRECTORY` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ATTRIBUTE_DIRECTORY
pub const FILE_ATTRIBUTE_DIRECTORY: FILE_FLAGS_AND_ATTRIBUTES = 16u32;
/// `FILE_ATTRIBUTE_NORMAL` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ATTRIBUTE_NORMAL
pub const FILE_ATTRIBUTE_NORMAL: FILE_FLAGS_AND_ATTRIBUTES = 128u32;
/// `FILE_ATTRIBUTE_REPARSE_POINT` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ATTRIBUTE_REPARSE_POINT
pub const FILE_ATTRIBUTE_REPARSE_POINT: FILE_FLAGS_AND_ATTRIBUTES = 1024u32;
/// `PIPE_ACCESS_INBOUND` (winbase.h): `CreateNamedPipeW`'s open mode, client to server.
/// replaces windows_sys::Win32::Storage::FileSystem::PIPE_ACCESS_INBOUND
pub const PIPE_ACCESS_INBOUND: FILE_FLAGS_AND_ATTRIBUTES = 1u32;
/// `PIPE_ACCESS_OUTBOUND` (winbase.h): server to client.
/// replaces windows_sys::Win32::Storage::FileSystem::PIPE_ACCESS_OUTBOUND
pub const PIPE_ACCESS_OUTBOUND: FILE_FLAGS_AND_ATTRIBUTES = 2u32;
/// `PIPE_ACCESS_DUPLEX` (winbase.h): both ways.
/// replaces windows_sys::Win32::Storage::FileSystem::PIPE_ACCESS_DUPLEX
pub const PIPE_ACCESS_DUPLEX: FILE_FLAGS_AND_ATTRIBUTES = 3u32;
/// `SECURITY_IDENTIFICATION` (winbase.h): `CreateFileW` of a pipe's client: the server may
/// identify the client, never act as it.
/// replaces windows_sys::Win32::Storage::FileSystem::SECURITY_IDENTIFICATION
pub const SECURITY_IDENTIFICATION: FILE_FLAGS_AND_ATTRIBUTES = 65536u32;
/// `SECURITY_SQOS_PRESENT` (winbase.h): the `SECURITY_*` impersonation level is given.
/// replaces windows_sys::Win32::Storage::FileSystem::SECURITY_SQOS_PRESENT
pub const SECURITY_SQOS_PRESENT: FILE_FLAGS_AND_ATTRIBUTES = 1048576u32;
/// `FILE_FLAG_FIRST_PIPE_INSTANCE` (winbase.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_FLAG_FIRST_PIPE_INSTANCE
pub const FILE_FLAG_FIRST_PIPE_INSTANCE: FILE_FLAGS_AND_ATTRIBUTES = 524288u32;
/// `FILE_FLAG_OPEN_REPARSE_POINT` (winbase.h): open the link, not its target.
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_FLAG_OPEN_REPARSE_POINT
pub const FILE_FLAG_OPEN_REPARSE_POINT: FILE_FLAGS_AND_ATTRIBUTES = 2097152u32;
/// `FILE_FLAG_BACKUP_SEMANTICS` (winbase.h): needed to open a directory.
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_FLAG_BACKUP_SEMANTICS
pub const FILE_FLAG_BACKUP_SEMANTICS: FILE_FLAGS_AND_ATTRIBUTES = 33554432u32;
/// `FILE_FLAG_SEQUENTIAL_SCAN` (winbase.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_FLAG_SEQUENTIAL_SCAN
pub const FILE_FLAG_SEQUENTIAL_SCAN: FILE_FLAGS_AND_ATTRIBUTES = 134217728u32;
/// `FILE_FLAG_OVERLAPPED` (winbase.h): asynchronous IO, completed on a port or an event.
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_FLAG_OVERLAPPED
pub const FILE_FLAG_OVERLAPPED: FILE_FLAGS_AND_ATTRIBUTES = 1073741824u32;

/// `INVALID_FILE_ATTRIBUTES` (fileapi.h): `GetFileAttributesW`'s failure.
/// replaces windows_sys::Win32::Storage::FileSystem::INVALID_FILE_ATTRIBUTES
pub const INVALID_FILE_ATTRIBUTES: u32 = 4294967295u32;

/// `FileBasicInfo` (minwinbase.h): `FILE_BASIC_INFO`.
/// replaces windows_sys::Win32::Storage::FileSystem::FileBasicInfo
pub const FileBasicInfo: FILE_INFO_BY_HANDLE_CLASS = 0i32;
/// `FileEndOfFileInfo` (minwinbase.h): `FILE_END_OF_FILE_INFO`.
/// replaces windows_sys::Win32::Storage::FileSystem::FileEndOfFileInfo
pub const FileEndOfFileInfo: FILE_INFO_BY_HANDLE_CLASS = 6i32;
/// `FileAttributeTagInfo` (minwinbase.h): `FILE_ATTRIBUTE_TAG_INFO`.
/// replaces windows_sys::Win32::Storage::FileSystem::FileAttributeTagInfo
pub const FileAttributeTagInfo: FILE_INFO_BY_HANDLE_CLASS = 9i32;
/// `FileIdBothDirectoryInfo` (minwinbase.h): a run of `FILE_ID_BOTH_DIR_INFO`.
/// replaces windows_sys::Win32::Storage::FileSystem::FileIdBothDirectoryInfo
pub const FileIdBothDirectoryInfo: FILE_INFO_BY_HANDLE_CLASS = 10i32;
/// `FileIdBothDirectoryRestartInfo` (minwinbase.h): as above, from the directory's start.
/// replaces windows_sys::Win32::Storage::FileSystem::FileIdBothDirectoryRestartInfo
pub const FileIdBothDirectoryRestartInfo: FILE_INFO_BY_HANDLE_CLASS = 11i32;
/// `FileIdInfo` (minwinbase.h): `FILE_ID_INFO`.
/// replaces windows_sys::Win32::Storage::FileSystem::FileIdInfo
pub const FileIdInfo: FILE_INFO_BY_HANDLE_CLASS = 18i32;
/// `FileDispositionInfoEx` (minwinbase.h): `FILE_DISPOSITION_INFO_EX` (Windows 10 1709+, POSIX delete).
/// replaces windows_sys::Win32::Storage::FileSystem::FileDispositionInfoEx
pub const FileDispositionInfoEx: FILE_INFO_BY_HANDLE_CLASS = 21i32;
/// `FileRenameInfoEx` (minwinbase.h): `FILE_RENAME_INFO` with flags (Windows 10 1709+, POSIX rename).
/// replaces windows_sys::Win32::Storage::FileSystem::FileRenameInfoEx
pub const FileRenameInfoEx: FILE_INFO_BY_HANDLE_CLASS = 22i32;

/// `FILE_DISPOSITION_FLAG_DELETE` (winbase.h).
pub const FILE_DISPOSITION_FLAG_DELETE: u32 = 0x0000_0001u32;
/// `FILE_DISPOSITION_FLAG_POSIX_SEMANTICS` (winbase.h): unlink immediately even if handles are open.
pub const FILE_DISPOSITION_FLAG_POSIX_SEMANTICS: u32 = 0x0000_0002u32;
/// `FILE_RENAME_FLAG_REPLACE_IF_EXISTS` (winbase.h).
pub const FILE_RENAME_FLAG_REPLACE_IF_EXISTS: u32 = 0x0000_0001u32;
/// `FILE_RENAME_FLAG_POSIX_SEMANTICS` (winbase.h).
pub const FILE_RENAME_FLAG_POSIX_SEMANTICS: u32 = 0x0000_0002u32;

/// NT `CreateDisposition` values for `NtCreateFile` (wdm.h).
pub const FILE_OPEN: u32 = 1u32;
pub const FILE_CREATE: u32 = 2u32;
pub const FILE_OPEN_IF: u32 = 3u32;
pub const FILE_OVERWRITE: u32 = 4u32;
pub const FILE_OVERWRITE_IF: u32 = 5u32;

/// NT `CreateOptions` flags for `NtCreateFile` (wdm.h).
pub const FILE_DIRECTORY_FILE: u32 = 0x0000_0001u32;
pub const FILE_SYNCHRONOUS_IO_NONALERT: u32 = 0x0000_0020u32;
pub const FILE_NON_DIRECTORY_FILE: u32 = 0x0000_0040u32;
pub const FILE_OPEN_FOR_BACKUP_INTENT: u32 = 0x0000_4000u32;
pub const FILE_OPEN_REPARSE_POINT: u32 = 0x0020_0000u32;

/// `NtFlushBuffersFileEx` flags (wdm.h).
pub const FLUSH_FLAGS_FILE_DATA_ONLY: u32 = 1u32;
pub const FLUSH_FLAGS_NO_SYNC: u32 = 2u32;
pub const FLUSH_FLAGS_FILE_DATA_SYNC_ONLY: u32 = 4u32;

/// `FILE_NAME_NORMALIZED` (fileapi.h): `GetFinalPathNameByHandleW`'s default.
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_NAME_NORMALIZED
pub const FILE_NAME_NORMALIZED: GETFINALPATHNAMEBYHANDLE_FLAGS = 0u32;
/// `VOLUME_NAME_DOS` (fileapi.h): `C:\...`.
/// replaces windows_sys::Win32::Storage::FileSystem::VOLUME_NAME_DOS
pub const VOLUME_NAME_DOS: GETFINALPATHNAMEBYHANDLE_FLAGS = 0u32;
/// `VOLUME_NAME_GUID` (fileapi.h): `\\?\Volume{...}\...`.
/// replaces windows_sys::Win32::Storage::FileSystem::VOLUME_NAME_GUID
pub const VOLUME_NAME_GUID: GETFINALPATHNAMEBYHANDLE_FLAGS = 1u32;
/// `VOLUME_NAME_NT` (fileapi.h): `\Device\HarddiskVolumeN\...`.
/// replaces windows_sys::Win32::Storage::FileSystem::VOLUME_NAME_NT
pub const VOLUME_NAME_NT: GETFINALPATHNAMEBYHANDLE_FLAGS = 2u32;

/// `FILE_NOTIFY_CHANGE_FILE_NAME` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_NOTIFY_CHANGE_FILE_NAME
pub const FILE_NOTIFY_CHANGE_FILE_NAME: FILE_NOTIFY_CHANGE = 1u32;
/// `FILE_NOTIFY_CHANGE_DIR_NAME` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_NOTIFY_CHANGE_DIR_NAME
pub const FILE_NOTIFY_CHANGE_DIR_NAME: FILE_NOTIFY_CHANGE = 2u32;
/// `FILE_NOTIFY_CHANGE_ATTRIBUTES` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_NOTIFY_CHANGE_ATTRIBUTES
pub const FILE_NOTIFY_CHANGE_ATTRIBUTES: FILE_NOTIFY_CHANGE = 4u32;
/// `FILE_NOTIFY_CHANGE_SIZE` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_NOTIFY_CHANGE_SIZE
pub const FILE_NOTIFY_CHANGE_SIZE: FILE_NOTIFY_CHANGE = 8u32;
/// `FILE_NOTIFY_CHANGE_LAST_WRITE` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_NOTIFY_CHANGE_LAST_WRITE
pub const FILE_NOTIFY_CHANGE_LAST_WRITE: FILE_NOTIFY_CHANGE = 16u32;
/// `FILE_NOTIFY_CHANGE_CREATION` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_NOTIFY_CHANGE_CREATION
pub const FILE_NOTIFY_CHANGE_CREATION: FILE_NOTIFY_CHANGE = 64u32;

/// `FILE_SHARE_READ` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_SHARE_READ
pub const FILE_SHARE_READ: FILE_SHARE_MODE = 1u32;
/// `FILE_SHARE_WRITE` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_SHARE_WRITE
pub const FILE_SHARE_WRITE: FILE_SHARE_MODE = 2u32;
/// `FILE_SHARE_DELETE` (winnt.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_SHARE_DELETE
pub const FILE_SHARE_DELETE: FILE_SHARE_MODE = 4u32;

/// `MOVEFILE_REPLACE_EXISTING` (winbase.h).
/// replaces windows_sys::Win32::Storage::FileSystem::MOVEFILE_REPLACE_EXISTING
pub const MOVEFILE_REPLACE_EXISTING: MOVE_FILE_FLAGS = 1u32;
/// `MOVEFILE_WRITE_THROUGH` (winbase.h): return only once the move is on disk.
/// replaces windows_sys::Win32::Storage::FileSystem::MOVEFILE_WRITE_THROUGH
pub const MOVEFILE_WRITE_THROUGH: MOVE_FILE_FLAGS = 8u32;

/// `LOCK_FILE_FLAGS` (fileapi.h): `LockFileEx`'s flags.
/// replaces windows_sys::Win32::Storage::FileSystem::LOCK_FILE_FLAGS
pub type LOCK_FILE_FLAGS = u32;
/// `LOCKFILE_FAIL_IMMEDIATELY` (minwinbase.h): return `ERROR_LOCK_VIOLATION` instead of waiting.
/// replaces windows_sys::Win32::Storage::FileSystem::LOCKFILE_FAIL_IMMEDIATELY
pub const LOCKFILE_FAIL_IMMEDIATELY: LOCK_FILE_FLAGS = 1u32;
/// `LOCKFILE_EXCLUSIVE_LOCK` (minwinbase.h): exclusive write lock (otherwise shared read lock).
/// replaces windows_sys::Win32::Storage::FileSystem::LOCKFILE_EXCLUSIVE_LOCK
pub const LOCKFILE_EXCLUSIVE_LOCK: LOCK_FILE_FLAGS = 2u32;

// ---- Structures ------------------------------------------------------------------------------

/// `FILETIME` zero, for the `Default`s below (not every `FILETIME` declaration derives one).
const NO_TIME: FILETIME = FILETIME { dwLowDateTime: 0, dwHighDateTime: 0 };

/// `BY_HANDLE_FILE_INFORMATION` (fileapi.h): `GetFileInformationByHandle`'s answer.
/// replaces windows_sys::Win32::Storage::FileSystem::BY_HANDLE_FILE_INFORMATION
#[repr(C)]
#[derive(Clone, Copy)]
pub struct BY_HANDLE_FILE_INFORMATION {
    pub dwFileAttributes: u32,
    pub ftCreationTime: FILETIME,
    pub ftLastAccessTime: FILETIME,
    pub ftLastWriteTime: FILETIME,
    pub dwVolumeSerialNumber: u32,
    pub nFileSizeHigh: u32,
    pub nFileSizeLow: u32,
    pub nNumberOfLinks: u32,
    pub nFileIndexHigh: u32,
    pub nFileIndexLow: u32,
}

impl Default for BY_HANDLE_FILE_INFORMATION {
    fn default() -> Self {
        BY_HANDLE_FILE_INFORMATION {
            dwFileAttributes: 0,
            ftCreationTime: NO_TIME,
            ftLastAccessTime: NO_TIME,
            ftLastWriteTime: NO_TIME,
            dwVolumeSerialNumber: 0,
            nFileSizeHigh: 0,
            nFileSizeLow: 0,
            nNumberOfLinks: 0,
            nFileIndexHigh: 0,
            nFileIndexLow: 0,
        }
    }
}

/// `FILE_ATTRIBUTE_TAG_INFO` (winbase.h): the attributes and, for a reparse point, its tag.
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ATTRIBUTE_TAG_INFO
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct FILE_ATTRIBUTE_TAG_INFO {
    pub FileAttributes: u32,
    pub ReparseTag: u32,
}

/// `FILE_BASIC_INFO` (winbase.h): the four times (100 ns since 1601) and the attributes.
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_BASIC_INFO
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct FILE_BASIC_INFO {
    pub CreationTime: i64,
    pub LastAccessTime: i64,
    pub LastWriteTime: i64,
    pub ChangeTime: i64,
    pub FileAttributes: u32,
}

/// `FILE_END_OF_FILE_INFO` (winbase.h): a file's length, set by `SetFileInformationByHandle`.
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_END_OF_FILE_INFO
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct FILE_END_OF_FILE_INFO {
    pub EndOfFile: i64,
}

/// `FILE_ID_128` (winnt.h): a 128-bit file id (ReFS; NTFS ids fit in its low 64 bits).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ID_128
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct FILE_ID_128 {
    pub Identifier: [u8; 16],
}

/// `FILE_ID_BOTH_DIR_INFO` (winbase.h): one entry of a directory read by
/// `GetFileInformationByHandleEx`; `FileName` is the first of `FileNameLength` bytes, and the
/// next entry is `NextEntryOffset` bytes on (0 for the last).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ID_BOTH_DIR_INFO
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct FILE_ID_BOTH_DIR_INFO {
    pub NextEntryOffset: u32,
    pub FileIndex: u32,
    pub CreationTime: i64,
    pub LastAccessTime: i64,
    pub LastWriteTime: i64,
    pub ChangeTime: i64,
    pub EndOfFile: i64,
    pub AllocationSize: i64,
    pub FileAttributes: u32,
    pub FileNameLength: u32,
    pub EaSize: u32,
    pub ShortNameLength: i8,
    pub ShortName: [u16; 12],
    pub FileId: i64,
    pub FileName: [u16; 1],
}

/// `FILE_ID_DESCRIPTOR` (winbase.h): `OpenFileById`'s id, of the kind `Type` names.
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ID_DESCRIPTOR
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct FILE_ID_DESCRIPTOR {
    pub dwSize: u32,
    pub Type: FILE_ID_TYPE,
    pub Anonymous: FILE_ID_DESCRIPTOR_0,
}

/// `FILE_ID_DESCRIPTOR`'s unnamed union (winbase.h).
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ID_DESCRIPTOR_0
#[repr(C)]
#[derive(Clone, Copy)]
pub union FILE_ID_DESCRIPTOR_0 {
    pub FileId: i64,
    pub ObjectId: GUID,
    pub ExtendedFileId: FILE_ID_128,
}

impl Default for FILE_ID_DESCRIPTOR_0 {
    fn default() -> Self {
        // The widest member, so all 16 bytes are zero.
        FILE_ID_DESCRIPTOR_0 { ExtendedFileId: FILE_ID_128 { Identifier: [0; 16] } }
    }
}

/// `FILE_ID_INFO` (winbase.h): the volume's serial and the file's 128-bit id.
/// replaces windows_sys::Win32::Storage::FileSystem::FILE_ID_INFO
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct FILE_ID_INFO {
    pub VolumeSerialNumber: u64,
    pub FileId: FILE_ID_128,
}

/// `WIN32_FIND_DATAW` (minwinbase.h): one entry of `FindFirstFileW`/`FindNextFileW`.
/// replaces windows_sys::Win32::Storage::FileSystem::WIN32_FIND_DATAW
#[repr(C)]
#[derive(Clone, Copy)]
pub struct WIN32_FIND_DATAW {
    pub dwFileAttributes: u32,
    pub ftCreationTime: FILETIME,
    pub ftLastAccessTime: FILETIME,
    pub ftLastWriteTime: FILETIME,
    pub nFileSizeHigh: u32,
    pub nFileSizeLow: u32,
    pub dwReserved0: u32,
    pub dwReserved1: u32,
    pub cFileName: [u16; 260],
    pub cAlternateFileName: [u16; 14],
}

impl Default for WIN32_FIND_DATAW {
    fn default() -> Self {
        WIN32_FIND_DATAW {
            dwFileAttributes: 0,
            ftCreationTime: NO_TIME,
            ftLastAccessTime: NO_TIME,
            ftLastWriteTime: NO_TIME,
            nFileSizeHigh: 0,
            nFileSizeLow: 0,
            dwReserved0: 0,
            dwReserved1: 0,
            cFileName: [0; 260],
            cAlternateFileName: [0; 14],
        }
    }
}

// Win32 API: fileapi.h, winbase.h, minwinbase.h, winnt.h. LLP64: x86-64 and arm64 Windows
// lay these out alike.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
const _: () = {
    assert!(size_of::<BY_HANDLE_FILE_INFORMATION>() == 52);
    assert!(align_of::<BY_HANDLE_FILE_INFORMATION>() == 4);
    assert!(core::mem::offset_of!(BY_HANDLE_FILE_INFORMATION, dwFileAttributes) == 0);
    assert!(core::mem::offset_of!(BY_HANDLE_FILE_INFORMATION, ftCreationTime) == 4);
    assert!(core::mem::offset_of!(BY_HANDLE_FILE_INFORMATION, ftLastAccessTime) == 12);
    assert!(core::mem::offset_of!(BY_HANDLE_FILE_INFORMATION, ftLastWriteTime) == 20);
    assert!(core::mem::offset_of!(BY_HANDLE_FILE_INFORMATION, dwVolumeSerialNumber) == 28);
    assert!(core::mem::offset_of!(BY_HANDLE_FILE_INFORMATION, nFileSizeHigh) == 32);
    assert!(core::mem::offset_of!(BY_HANDLE_FILE_INFORMATION, nFileSizeLow) == 36);
    assert!(core::mem::offset_of!(BY_HANDLE_FILE_INFORMATION, nNumberOfLinks) == 40);
    assert!(core::mem::offset_of!(BY_HANDLE_FILE_INFORMATION, nFileIndexHigh) == 44);
    assert!(core::mem::offset_of!(BY_HANDLE_FILE_INFORMATION, nFileIndexLow) == 48);

    assert!(size_of::<FILE_ATTRIBUTE_TAG_INFO>() == 8);
    assert!(align_of::<FILE_ATTRIBUTE_TAG_INFO>() == 4);
    assert!(core::mem::offset_of!(FILE_ATTRIBUTE_TAG_INFO, ReparseTag) == 4);

    assert!(size_of::<FILE_BASIC_INFO>() == 40);
    assert!(align_of::<FILE_BASIC_INFO>() == 8);
    assert!(core::mem::offset_of!(FILE_BASIC_INFO, LastAccessTime) == 8);
    assert!(core::mem::offset_of!(FILE_BASIC_INFO, LastWriteTime) == 16);
    assert!(core::mem::offset_of!(FILE_BASIC_INFO, ChangeTime) == 24);
    assert!(core::mem::offset_of!(FILE_BASIC_INFO, FileAttributes) == 32);

    assert!(size_of::<FILE_END_OF_FILE_INFO>() == 8);
    assert!(align_of::<FILE_END_OF_FILE_INFO>() == 8);

    assert!(size_of::<FILE_ID_128>() == 16);
    assert!(align_of::<FILE_ID_128>() == 1);

    assert!(size_of::<FILE_ID_BOTH_DIR_INFO>() == 112);
    assert!(align_of::<FILE_ID_BOTH_DIR_INFO>() == 8);
    assert!(core::mem::offset_of!(FILE_ID_BOTH_DIR_INFO, FileIndex) == 4);
    assert!(core::mem::offset_of!(FILE_ID_BOTH_DIR_INFO, CreationTime) == 8);
    assert!(core::mem::offset_of!(FILE_ID_BOTH_DIR_INFO, LastWriteTime) == 24);
    assert!(core::mem::offset_of!(FILE_ID_BOTH_DIR_INFO, ChangeTime) == 32);
    assert!(core::mem::offset_of!(FILE_ID_BOTH_DIR_INFO, EndOfFile) == 40);
    assert!(core::mem::offset_of!(FILE_ID_BOTH_DIR_INFO, AllocationSize) == 48);
    assert!(core::mem::offset_of!(FILE_ID_BOTH_DIR_INFO, FileAttributes) == 56);
    assert!(core::mem::offset_of!(FILE_ID_BOTH_DIR_INFO, FileNameLength) == 60);
    assert!(core::mem::offset_of!(FILE_ID_BOTH_DIR_INFO, EaSize) == 64);
    assert!(core::mem::offset_of!(FILE_ID_BOTH_DIR_INFO, ShortNameLength) == 68);
    assert!(core::mem::offset_of!(FILE_ID_BOTH_DIR_INFO, ShortName) == 70);
    assert!(core::mem::offset_of!(FILE_ID_BOTH_DIR_INFO, FileId) == 96);
    assert!(core::mem::offset_of!(FILE_ID_BOTH_DIR_INFO, FileName) == 104);

    assert!(size_of::<FILE_ID_DESCRIPTOR_0>() == 16);
    assert!(align_of::<FILE_ID_DESCRIPTOR_0>() == 8);
    assert!(size_of::<FILE_ID_DESCRIPTOR>() == 24);
    assert!(align_of::<FILE_ID_DESCRIPTOR>() == 8);
    assert!(core::mem::offset_of!(FILE_ID_DESCRIPTOR, Type) == 4);
    assert!(core::mem::offset_of!(FILE_ID_DESCRIPTOR, Anonymous) == 8);

    assert!(size_of::<FILE_ID_INFO>() == 24);
    assert!(align_of::<FILE_ID_INFO>() == 8);
    assert!(core::mem::offset_of!(FILE_ID_INFO, FileId) == 8);

    assert!(size_of::<WIN32_FIND_DATAW>() == 592);
    assert!(align_of::<WIN32_FIND_DATAW>() == 4);
    assert!(core::mem::offset_of!(WIN32_FIND_DATAW, ftLastWriteTime) == 20);
    assert!(core::mem::offset_of!(WIN32_FIND_DATAW, nFileSizeHigh) == 28);
    assert!(core::mem::offset_of!(WIN32_FIND_DATAW, nFileSizeLow) == 32);
    assert!(core::mem::offset_of!(WIN32_FIND_DATAW, cFileName) == 44);
    assert!(core::mem::offset_of!(WIN32_FIND_DATAW, cAlternateFileName) == 564);
};

// ---- Functions -------------------------------------------------------------------------------

// SAFETY: fileapi.h and winbase.h use WINAPI, 32-bit DWORD/BOOL, pointer-sized
// handles and pointers to the C records above. Raw buffer lifetimes are the caller's.
#[link(name = "kernel32", kind = "raw-dylib")]
unsafe extern "system" {
    /// `CreateDirectoryW` (fileapi.h).
    /// replaces windows_sys::Win32::Storage::FileSystem::CreateDirectoryW
    pub fn CreateDirectoryW(lppathname: PCWSTR, lpsecurityattributes: *const SECURITY_ATTRIBUTES) -> Bool;

    /// `CreateFileW` (fileapi.h): [`Handle::INVALID`] on failure.
    /// replaces windows_sys::Win32::Storage::FileSystem::CreateFileW
    pub fn CreateFileW(
        lpfilename: PCWSTR,
        dwdesiredaccess: u32,
        dwsharemode: FILE_SHARE_MODE,
        lpsecurityattributes: *const SECURITY_ATTRIBUTES,
        dwcreationdisposition: FILE_CREATION_DISPOSITION,
        dwflagsandattributes: FILE_FLAGS_AND_ATTRIBUTES,
        htemplatefile: Handle,
    ) -> Handle;

    /// `DeleteFileW` (fileapi.h).
    /// replaces windows_sys::Win32::Storage::FileSystem::DeleteFileW
    pub fn DeleteFileW(lpfilename: PCWSTR) -> Bool;

    /// `FindClose` (fileapi.h): ends a `FindFirstFileW` search.
    /// replaces windows_sys::Win32::Storage::FileSystem::FindClose
    pub fn FindClose(hfindfile: Handle) -> Bool;

    /// `FindFirstFileW` (fileapi.h): [`Handle::INVALID`] on failure.
    /// replaces windows_sys::Win32::Storage::FileSystem::FindFirstFileW
    pub fn FindFirstFileW(lpfilename: PCWSTR, lpfindfiledata: *mut WIN32_FIND_DATAW) -> Handle;

    /// `FindNextFileW` (fileapi.h): false with `ERROR_NO_MORE_FILES` at the end.
    /// replaces windows_sys::Win32::Storage::FileSystem::FindNextFileW
    pub fn FindNextFileW(hfindfile: Handle, lpfindfiledata: *mut WIN32_FIND_DATAW) -> Bool;

    /// `GetFileAttributesW` (fileapi.h): [`INVALID_FILE_ATTRIBUTES`] on failure.
    /// replaces windows_sys::Win32::Storage::FileSystem::GetFileAttributesW
    pub fn GetFileAttributesW(lpfilename: PCWSTR) -> u32;

    /// `GetFileInformationByHandle` (fileapi.h).
    /// replaces windows_sys::Win32::Storage::FileSystem::GetFileInformationByHandle
    pub fn GetFileInformationByHandle(hfile: Handle, lpfileinformation: *mut BY_HANDLE_FILE_INFORMATION) -> Bool;

    /// `GetFileInformationByHandleEx` (winbase.h): the structure the class names.
    /// replaces windows_sys::Win32::Storage::FileSystem::GetFileInformationByHandleEx
    pub fn GetFileInformationByHandleEx(
        hfile: Handle,
        fileinformationclass: FILE_INFO_BY_HANDLE_CLASS,
        lpfileinformation: *mut c_void,
        dwbuffersize: u32,
    ) -> Bool;

    /// `GetFileSizeEx` (fileapi.h).
    /// replaces windows_sys::Win32::Storage::FileSystem::GetFileSizeEx
    pub fn GetFileSizeEx(hfile: Handle, lpfilesize: *mut i64) -> Bool;

    /// `GetFinalPathNameByHandleW` (fileapi.h): the length written without the NUL, or the
    /// length needed with it when the buffer is short, or 0 on failure.
    /// replaces windows_sys::Win32::Storage::FileSystem::GetFinalPathNameByHandleW
    pub fn GetFinalPathNameByHandleW(
        hfile: Handle,
        lpszfilepath: PWSTR,
        cchfilepath: u32,
        dwflags: GETFINALPATHNAMEBYHANDLE_FLAGS,
    ) -> u32;

    /// `GetFullPathNameW` (fileapi.h): as `GetFinalPathNameByHandleW`'s count.
    /// replaces windows_sys::Win32::Storage::FileSystem::GetFullPathNameW
    pub fn GetFullPathNameW(lpfilename: PCWSTR, nbufferlength: u32, lpbuffer: PWSTR, lpfilepart: *mut PWSTR) -> u32;

    /// `GetLongPathNameW` (fileapi.h): as `GetFinalPathNameByHandleW`'s count.
    /// replaces windows_sys::Win32::Storage::FileSystem::GetLongPathNameW
    pub fn GetLongPathNameW(lpszshortpath: PCWSTR, lpszlongpath: PWSTR, cchbuffer: u32) -> u32;

    /// `GetVolumeInformationByHandleW` (fileapi.h).
    /// replaces windows_sys::Win32::Storage::FileSystem::GetVolumeInformationByHandleW
    pub fn GetVolumeInformationByHandleW(
        hfile: Handle,
        lpvolumenamebuffer: PWSTR,
        nvolumenamesize: u32,
        lpvolumeserialnumber: *mut u32,
        lpmaximumcomponentlength: *mut u32,
        lpfilesystemflags: *mut u32,
        lpfilesystemnamebuffer: PWSTR,
        nfilesystemnamesize: u32,
    ) -> Bool;

    /// `MoveFileExW` (winbase.h).
    /// replaces windows_sys::Win32::Storage::FileSystem::MoveFileExW
    pub fn MoveFileExW(lpexistingfilename: PCWSTR, lpnewfilename: PCWSTR, dwflags: MOVE_FILE_FLAGS) -> Bool;

    /// `OpenFileById` (winbase.h): [`Handle::INVALID`] on failure.
    /// replaces windows_sys::Win32::Storage::FileSystem::OpenFileById
    pub fn OpenFileById(
        hvolumehint: Handle,
        lpfileid: *const FILE_ID_DESCRIPTOR,
        dwdesiredaccess: u32,
        dwsharemode: FILE_SHARE_MODE,
        lpsecurityattributes: *const SECURITY_ATTRIBUTES,
        dwflagsandattributes: FILE_FLAGS_AND_ATTRIBUTES,
    ) -> Handle;

    /// `ReadDirectoryChangesW` (winbase.h): with an `OVERLAPPED`, completes on the port.
    /// replaces windows_sys::Win32::Storage::FileSystem::ReadDirectoryChangesW
    pub fn ReadDirectoryChangesW(
        hdirectory: Handle,
        lpbuffer: *mut c_void,
        nbufferlength: u32,
        bwatchsubtree: Bool,
        dwnotifyfilter: FILE_NOTIFY_CHANGE,
        lpbytesreturned: *mut u32,
        lpoverlapped: *mut OVERLAPPED,
        lpcompletionroutine: LPOVERLAPPED_COMPLETION_ROUTINE,
    ) -> Bool;

    /// `ReadFile` (fileapi.h).
    /// replaces windows_sys::Win32::Storage::FileSystem::ReadFile
    pub fn ReadFile(
        hfile: Handle,
        lpbuffer: *mut u8,
        nnumberofbytestoread: u32,
        lpnumberofbytesread: *mut u32,
        lpoverlapped: *mut OVERLAPPED,
    ) -> Bool;

    /// `RemoveDirectoryW` (fileapi.h): an empty directory.
    /// replaces windows_sys::Win32::Storage::FileSystem::RemoveDirectoryW
    pub fn RemoveDirectoryW(lppathname: PCWSTR) -> Bool;

    /// `SetFileAttributesW` (fileapi.h).
    /// replaces windows_sys::Win32::Storage::FileSystem::SetFileAttributesW
    pub fn SetFileAttributesW(lpfilename: PCWSTR, dwfileattributes: FILE_FLAGS_AND_ATTRIBUTES) -> Bool;

    /// `SetFileCompletionNotificationModes` (winbase.h): `FILE_SKIP_*` flags.
    /// replaces windows_sys::Win32::Storage::FileSystem::SetFileCompletionNotificationModes
    pub fn SetFileCompletionNotificationModes(filehandle: Handle, flags: u8) -> Bool;

    /// `SetFileInformationByHandle` (fileapi.h): the structure the class names.
    /// replaces windows_sys::Win32::Storage::FileSystem::SetFileInformationByHandle
    pub fn SetFileInformationByHandle(
        hfile: Handle,
        fileinformationclass: FILE_INFO_BY_HANDLE_CLASS,
        lpfileinformation: *const c_void,
        dwbuffersize: u32,
    ) -> Bool;

    /// `SetFileTime` (fileapi.h): a null time is left as it is.
    /// replaces windows_sys::Win32::Storage::FileSystem::SetFileTime
    pub fn SetFileTime(
        hfile: Handle,
        lpcreationtime: *const FILETIME,
        lplastaccesstime: *const FILETIME,
        lplastwritetime: *const FILETIME,
    ) -> Bool;

    /// `WriteFile` (fileapi.h).
    /// replaces windows_sys::Win32::Storage::FileSystem::WriteFile
    pub fn WriteFile(
        hfile: Handle,
        lpbuffer: *const u8,
        nnumberofbytestowrite: u32,
        lpnumberofbyteswritten: *mut u32,
        lpoverlapped: *mut OVERLAPPED,
    ) -> Bool;

    /// `FlushFileBuffers` (fileapi.h): flushes buffered writes to the backing storage.
    /// replaces windows_sys::Win32::Storage::FileSystem::FlushFileBuffers
    pub fn FlushFileBuffers(hfile: Handle) -> Bool;

    /// `LockFileEx` (fileapi.h): locks a byte range of an open file.
    /// replaces windows_sys::Win32::Storage::FileSystem::LockFileEx
    pub fn LockFileEx(
        hfile: Handle,
        dwflags: LOCK_FILE_FLAGS,
        dwreserved: u32,
        nnumberofbytestolocklow: u32,
        nnumberofbytestolockhigh: u32,
        lpoverlapped: *mut OVERLAPPED,
    ) -> Bool;

    /// `UnlockFileEx` (fileapi.h): releases a byte-range lock acquired with `LockFileEx`.
    /// replaces windows_sys::Win32::Storage::FileSystem::UnlockFileEx
    pub fn UnlockFileEx(
        hfile: Handle,
        dwreserved: u32,
        nnumberofbytestounlocklow: u32,
        nnumberofbytestounlockhigh: u32,
        lpoverlapped: *mut OVERLAPPED,
    ) -> Bool;

    /// `GetTempPathW` (fileapi.h): writes the directory designated for temporary files into
    /// `lpbuffer` (`u16` code units). Returns the length written (excluding NUL), or the required
    /// buffer size (including NUL) if `nbufferlength` is too small, or `0` on failure.
    /// replaces windows_sys::Win32::Storage::FileSystem::GetTempPathW
    pub fn GetTempPathW(nbufferlength: u32, lpbuffer: PWSTR) -> u32;
}

/// `FILE_DISPOSITION_INFO_EX` (winbase.h): flags for POSIX-semantics handle deletion.
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct FILE_DISPOSITION_INFO_EX {
    pub Flags: u32,
}

/// `FILE_NOTIFY_INFORMATION` (winnt.h): one variable-length change record from `ReadDirectoryChangesW`.
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct FILE_NOTIFY_INFORMATION {
    pub NextEntryOffset: u32,
    pub Action: FILE_ACTION,
    pub FileNameLength: u32,
    pub FileName: [u16; 1],
}

const _: () = {
    assert!(size_of::<FILE_DISPOSITION_INFO_EX>() == 4 && align_of::<FILE_DISPOSITION_INFO_EX>() == 4);
    assert!(size_of::<FILE_NOTIFY_INFORMATION>() == 16 && align_of::<FILE_NOTIFY_INFORMATION>() == 4);
    assert!(core::mem::offset_of!(FILE_NOTIFY_INFORMATION, NextEntryOffset) == 0);
    assert!(core::mem::offset_of!(FILE_NOTIFY_INFORMATION, Action) == 4);
    assert!(core::mem::offset_of!(FILE_NOTIFY_INFORMATION, FileNameLength) == 8);
    assert!(core::mem::offset_of!(FILE_NOTIFY_INFORMATION, FileName) == 12);
};

// SAFETY: winbase.h pairs `FileDispositionInfoEx` with `FILE_DISPOSITION_INFO_EX` (one `u32`).
unsafe impl FileInformation for FILE_DISPOSITION_INFO_EX {
    const CLASS: FILE_INFO_BY_HANDLE_CLASS = FileDispositionInfoEx;
}

/// NT FILE_INFORMATION_CLASS for FILE_ID_BOTH_DIR_INFO records.
pub const FileIdBothDirectoryInformation: i32 = 37;

// SAFETY: NTAPI uses the system ABI with 32-bit ULONG/NTSTATUS, HANDLE and
// pointers to the winternl.h records. Callers supply the storage for each request.
#[link(name = "ntdll", kind = "raw-dylib")]
unsafe extern "system" {
    /// Keep the aligned directory output, optional filter, APC context and status
    /// block live through completion, including when the call returns STATUS_PENDING.
    pub fn NtQueryDirectoryFileEx(
        file: Handle,
        event: Handle,
        apc: Option<unsafe extern "system" fn(*mut c_void, *mut super::foundation::IO_STATUS_BLOCK, u32)>,
        context: *mut c_void,
        status: *mut super::foundation::IO_STATUS_BLOCK,
        buffer: *mut c_void,
        length: u32,
        information_class: i32,
        query_flags: u32,
        filter: *const super::foundation::UNICODE_STRING,
    ) -> super::NTSTATUS;

    /// NtReadFile (winternl.h). Keep the buffer and status block live until completion.
    pub fn NtReadFile(
        file: Handle,
        event: Handle,
        apc: Option<unsafe extern "system" fn(*mut c_void, *mut super::foundation::IO_STATUS_BLOCK, u32)>,
        context: *const c_void,
        status: *mut super::foundation::IO_STATUS_BLOCK,
        buffer: *mut c_void,
        length: u32,
        offset: *const i64,
        key: *const u32,
    ) -> super::NTSTATUS;

    /// NtWriteFile (winternl.h). Keep the buffer and status block live until completion.
    pub fn NtWriteFile(
        file: Handle,
        event: Handle,
        apc: Option<unsafe extern "system" fn(*mut c_void, *mut super::foundation::IO_STATUS_BLOCK, u32)>,
        context: *const c_void,
        status: *mut super::foundation::IO_STATUS_BLOCK,
        buffer: *const c_void,
        length: u32,
        offset: *const i64,
        key: *const u32,
    ) -> super::NTSTATUS;

    fn NtQueryInformationFile(
        filehandle: Handle,
        iostatusblock: *mut super::foundation::IO_STATUS_BLOCK,
        fileinformation: *mut c_void,
        length: u32,
        fileinformationclass: i32,
    ) -> super::NTSTATUS;

    /// `NtCreateFile` (winternl.h): handle-relative file/directory open via `OBJECT_ATTRIBUTES::RootDirectory`.
    pub fn NtCreateFile(
        filehandle: *mut Handle,
        desiredaccess: u32,
        objectattributes: *const super::foundation::OBJECT_ATTRIBUTES,
        iostatusblock: *mut super::foundation::IO_STATUS_BLOCK,
        allocationsize: *const i64,
        fileattributes: u32,
        shareaccess: FILE_SHARE_MODE,
        createdisposition: u32,
        createoptions: u32,
        eabuffer: *const c_void,
        ealength: u32,
    ) -> super::NTSTATUS;

    /// `NtFlushBuffersFileEx` (wdm.h): barrier (`FLUSH_FLAGS_FILE_DATA_SYNC_ONLY`) or data-only flush.
    pub fn NtFlushBuffersFileEx(
        filehandle: Handle,
        flags: u32,
        parameters: *const c_void,
        parameterssize: u32,
        iostatusblock: *mut super::foundation::IO_STATUS_BLOCK,
    ) -> super::NTSTATUS;
}

// ---- Typed wrappers --------------------------------------------------------------------------

/// A NUL-terminated UTF-16 string a call reads: a path, a pipe's or a mapping's name. Made only
/// from units that end in their one NUL, so the pointer a call takes ends where the slice does.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WideCStr<'a>(&'a [u16]);

impl<'a> WideCStr<'a> {
    /// The string, when `units` ends in a NUL and holds no other; `None` otherwise.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn new(units: &'a [u16]) -> Option<WideCStr<'a>> {
        let (last, text) = units.split_last()?;
        if *last != 0 || text.contains(&0) {
            return None;
        }
        Some(WideCStr(units))
    }

    /// The pointer a declaration takes.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn as_ptr(self) -> PCWSTR {
        self.0.as_ptr()
    }

    /// The units, the NUL included.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn units_with_nul(self) -> &'a [u16] {
        self.0
    }
}

/// `CreateFileW` with no security attributes and no template: the opened handle, which the
/// caller closes (`foundation::CloseHandle`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn create_file(
    path: WideCStr<'_>,
    access: u32,
    share: FILE_SHARE_MODE,
    disposition: FILE_CREATION_DISPOSITION,
    flags: FILE_FLAGS_AND_ATTRIBUTES,
) -> Result<Handle, WinError> {
    // SAFETY: `path` is NUL-terminated within its slice (`WideCStr`); a null security pointer
    // and a null template are documented as "none"; the other arguments are numbers.
    let handle = unsafe {
        CreateFileW(path.as_ptr(), access, share, core::ptr::null(), disposition, flags, Handle::NULL)
    };
    if handle.is_invalid() { Err(WinError::last()) } else { Ok(handle) }
}

/// `GetFileAttributesW`: the attributes of what `path` names (following no link but the last
/// component's, as the call does).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn get_file_attributes(path: WideCStr<'_>) -> Result<FILE_FLAGS_AND_ATTRIBUTES, WinError> {
    // SAFETY: `path` is NUL-terminated within its slice; the call reads only it.
    let attributes = unsafe { GetFileAttributesW(path.as_ptr()) };
    if attributes == INVALID_FILE_ATTRIBUTES { Err(WinError::last()) } else { Ok(attributes) }
}

/// `GetFileSizeEx`: the file's length in bytes.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn get_file_size(file: Handle) -> Result<u64, WinError> {
    let mut size = 0i64;
    // SAFETY: `size` is a live `i64` the call writes; a handle that is not an open file is the
    // call's own error.
    unsafe { GetFileSizeEx(file, &mut size) }.ok()?;
    if size < 0 {
        return Err(WinError(super::foundation::ERROR_INVALID_DATA));
    }
    Ok(u64::from_ne_bytes(size.to_ne_bytes()))
}

/// A fixed-size structure `GetFileInformationByHandleEx` and `SetFileInformationByHandle` take
/// under one class: the class is the type's, so a structure cannot be passed under another's.
///
/// # Safety
///
/// `Self` must have the exact fixed layout for `CLASS`, with all bit patterns valid
/// (including zero). No variable tails or embedded pointers are permitted. The setter
/// must never modify its input or require preconditions beyond valid field values.
pub unsafe trait FileInformation: Copy {
    /// The class the structure goes with.
    const CLASS: FILE_INFO_BY_HANDLE_CLASS;
}

// SAFETY: FileBasicInfo uses four LARGE_INTEGERs and a DWORD in this C layout.
unsafe impl FileInformation for FILE_BASIC_INFO {
    const CLASS: FILE_INFO_BY_HANDLE_CLASS = FileBasicInfo;
}
// SAFETY: FileEndOfFileInfo uses one LARGE_INTEGER, represented by i64.
unsafe impl FileInformation for FILE_END_OF_FILE_INFO {
    const CLASS: FILE_INFO_BY_HANDLE_CLASS = FileEndOfFileInfo;
}
// SAFETY: FileAttributeTagInfo contains exactly two DWORDs, both unrestricted u32.
unsafe impl FileInformation for FILE_ATTRIBUTE_TAG_INFO {
    const CLASS: FILE_INFO_BY_HANDLE_CLASS = FileAttributeTagInfo;
}
// SAFETY: FileIdInfo contains a u64 serial and 16 identifier bytes, with no pointers.
unsafe impl FileInformation for FILE_ID_INFO {
    const CLASS: FILE_INFO_BY_HANDLE_CLASS = FileIdInfo;
}

#[blaze::noalloc]
#[blaze::nopanic]
fn information_size<T: FileInformation>() -> Result<u32, WinError> {
    let Ok(size) = u32::try_from(size_of::<T>()) else {
        return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER));
    };
    Ok(size)
}

/// `GetFileInformationByHandleEx` for one fixed-size structure.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn get_file_information<T: FileInformation>(file: Handle) -> Result<T, WinError> {
    let size = information_size::<T>()?;
    let mut info = MaybeUninit::<T>::zeroed();
    // SAFETY: FileInformation pairs the class with this aligned fixed-size record.
    // The synchronous query has exclusive access to its full checked byte size.
    unsafe {
        GetFileInformationByHandleEx(file, T::CLASS, info.as_mut_ptr().cast(), size)
    }
    .ok()?;
    // SAFETY: the call succeeded. All fields started zeroed, including any left
    // untouched by the filesystem, and FileInformation permits every bit pattern.
    Ok(unsafe { info.assume_init() })
}

/// `SetFileInformationByHandle` for one fixed-size structure.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn set_file_information<T: FileInformation>(file: Handle, info: &T) -> Result<(), WinError> {
    let size = information_size::<T>()?;
    // SAFETY: FileInformation matches the class to this fixed, pointer-free record.
    // The setter only reads it during the call, within the checked byte count.
    unsafe {
        SetFileInformationByHandle(
            file,
            T::CLASS,
            core::ptr::from_ref(info).cast(),
            size,
        )
    }
    .ok()
}

/// `MoveFileExW`: atomically replaces `to` with `from` (`MOVEFILE_REPLACE_EXISTING`, optionally
/// with `MOVEFILE_WRITE_THROUGH`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn move_file_replace(from: WideCStr<'_>, to: WideCStr<'_>, write_through: bool) -> Result<(), WinError> {
    let flags = if write_through {
        MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH
    } else {
        MOVEFILE_REPLACE_EXISTING
    };
    // SAFETY: both `from` and `to` are NUL-terminated UTF-16 slices (`WideCStr`).
    unsafe { MoveFileExW(from.as_ptr(), to.as_ptr(), flags) }.ok()
}

/// `DeleteFileW`: unlinks the file at `path`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn delete_file(path: WideCStr<'_>) -> Result<(), WinError> {
    // SAFETY: `path` is NUL-terminated within its slice (`WideCStr`).
    unsafe { DeleteFileW(path.as_ptr()) }.ok()
}

/// `FlushFileBuffers`: flushes buffered writes on `file` to backing storage.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn flush_file_buffers(file: Handle) -> Result<(), WinError> {
    // SAFETY: `FlushFileBuffers` takes a handle and reads no caller memory.
    unsafe { FlushFileBuffers(file) }.ok()
}

/// `LockFileEx`: acquires a shared or exclusive byte-range lock on `file` at `[offset, offset + len)`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn lock_file_range(
    file: Handle,
    offset: u64,
    len: u64,
    exclusive: bool,
    nonblocking: bool,
) -> Result<(), WinError> {
    let mut flags: LOCK_FILE_FLAGS = 0;
    if exclusive {
        flags |= LOCKFILE_EXCLUSIVE_LOCK;
    }
    if nonblocking {
        flags |= LOCKFILE_FAIL_IMMEDIATELY;
    }
    change_lock(file, offset, len, Some(flags))
}

#[blaze::noalloc]
#[blaze::nopanic]
fn change_lock(file: Handle, offset: u64, len: u64, lock: Option<LOCK_FILE_FLAGS>) -> Result<(), WinError> {
    // Duplicate the same file object so the handle cannot be recycled during a wait.
    let owned = super::foundation::duplicate_handle(file, false)?;
    let file = owned.handle();
    let event = private_event()?;
    let mut ov = private_operation(&event, offset);
    let operation = core::ptr::addr_of_mut!(ov);
    let (lo, hi) = split_u64(len);
    let result = match lock {
        // SAFETY: reserved is zero. The tagged private event suppresses IOCP
        // packets and the operation stays at this address through the wait.
        Some(flags) => unsafe { LockFileEx(file, flags, 0, lo, hi, operation) },
        // SAFETY: the same initialized offset and tagged event stay live until
        // any pending unlock completes. The reserved argument is zero.
        None => unsafe { UnlockFileEx(file, 0, lo, hi, operation) },
    };
    finish_lock(result.ok(), || {
        let mut bytes = 0;
        // SAFETY: wait on the exact operation submitted above before its stack frame ends.
        unsafe { super::io::GetOverlappedResult(file, operation, core::ptr::addr_of_mut!(bytes), Bool::TRUE) }.ok()
    })
}

#[blaze::noalloc]
#[blaze::nopanic]
fn finish_lock<#[blaze::noalloc] #[blaze::nopanic] F: FnOnce() -> Result<(), WinError>>(
    result: Result<(), WinError>,
    wait: F,
) -> Result<(), WinError> {
    match result {
        Err(error) if error.code() == super::foundation::ERROR_IO_PENDING => wait(),
        Err(error) => Err(error),
        Ok(()) => Ok(()),
    }
}

#[cfg(test)]
#[test]
fn pending_lock_waits_for_the_final_result_only() {
    let pending = WinError(super::foundation::ERROR_IO_PENDING);
    let conflict = WinError(super::foundation::ERROR_LOCK_VIOLATION);
    assert_eq!(finish_lock(Err(pending), || Ok(())), Ok(()));
    assert_eq!(finish_lock(Err(pending), || Err(conflict)), Err(conflict));
    assert_eq!(finish_lock(Err(conflict), || Ok(())), Err(conflict));
    assert_eq!(finish_lock(Ok(()), || Err(conflict)), Ok(()));
}

/// `UnlockFileEx`: releases a byte-range lock on `file` at `[offset, offset + len)`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn unlock_file_range(file: Handle, offset: u64, len: u64) -> Result<(), WinError> {
    change_lock(file, offset, len, None)
}

/// A raw handle may be asynchronous or be closed and recycled between the mode
/// check and I/O. Keep a private duplicate of the same file object for both.
#[blaze::noalloc]
#[blaze::nopanic]
fn synchronous_file(file: Handle) -> Result<super::OwnedHandle, WinError> {
    const FILE_MODE_INFORMATION: i32 = 16;
    const FILE_SYNCHRONOUS_IO_ALERT: u32 = 0x10;
    let owned = super::foundation::duplicate_handle(file, false)?;
    let mut mode = 0u32;
    let mut iosb = super::foundation::IO_STATUS_BLOCK {
        Anonymous: super::foundation::IO_STATUS_BLOCK_0 { Status: super::foundation::STATUS_SUCCESS },
        Information: 0,
    };
    // SAFETY: FileModeInformation is one ULONG. NT query-information requests
    // complete synchronously even on asynchronous files, so neither output escapes.
    let status = unsafe {
        NtQueryInformationFile(
            owned.handle(),
            core::ptr::addr_of_mut!(iosb),
            core::ptr::addr_of_mut!(mode).cast(),
            4,
            FILE_MODE_INFORMATION,
        )
    };
    super::foundation::check_ntstatus(status)?;
    if mode & (FILE_SYNCHRONOUS_IO_ALERT | FILE_SYNCHRONOUS_IO_NONALERT) == 0 {
        return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER));
    }
    Ok(owned)
}

/// Synchronous `ReadFile` into `dst` (at most `u32::MAX` bytes per call).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn read_file_sync(file: Handle, dst: &mut [u8]) -> Result<usize, WinError> {
    let owned = synchronous_file(file)?;
    let want = clamp_usize_to_u32(dst.len());
    let mut got = 0u32;
    // SAFETY: the checked synchronous duplicate cannot retain the writable prefix
    // of dst or the separate count output after this call with null OVERLAPPED.
    unsafe {
        ReadFile(owned.handle(), dst.as_mut_ptr(), want, core::ptr::addr_of_mut!(got), core::ptr::null_mut())
    }
    .ok()?;
    checked_count(got, want)
}

/// Synchronous `WriteFile` from `src` (at most `u32::MAX` bytes per call).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn write_file_sync(file: Handle, src: &[u8]) -> Result<usize, WinError> {
    let owned = synchronous_file(file)?;
    let want = clamp_usize_to_u32(src.len());
    let mut wrote = 0u32;
    // SAFETY: the checked synchronous duplicate cannot retain the readable prefix
    // of src or the separate count output after this call with null OVERLAPPED.
    unsafe {
        WriteFile(owned.handle(), src.as_ptr(), want, core::ptr::addr_of_mut!(wrote), core::ptr::null_mut())
    }
    .ok()?;
    checked_count(wrote, want)
}

/// `GetTempPathW`: writes the system temporary directory path into `buf` (UTF-16 code units,
/// NUL-terminated) and returns the count of code units excluding the trailing NUL.
///
/// Returns `Err(WinError(ERROR_INSUFFICIENT_BUFFER))` if `buf` is too small.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn get_temp_path(buf: &mut [u16]) -> Result<usize, WinError> {
    let cap = clamp_usize_to_u32(buf.len());
    // SAFETY: `buf` holds `cap` writable `u16` units.
    let len = unsafe { GetTempPathW(cap, buf.as_mut_ptr()) };
    if len == 0 {
        return Err(WinError::last());
    }
    if len >= cap {
        return Err(WinError(super::foundation::ERROR_INSUFFICIENT_BUFFER));
    }
    Ok(u32_to_usize(len))
}

#[blaze::noalloc]
#[blaze::nopanic]
const fn split_u64(v: u64) -> (u32, u32) {
    let [b0, b1, b2, b3, b4, b5, b6, b7] = v.to_le_bytes();
    (u32::from_le_bytes([b0, b1, b2, b3]), u32::from_le_bytes([b4, b5, b6, b7]))
}

/// Strictly opens `rel_utf16` beneath directory handle `dir` via `ntdll::NtCreateFile`.
///
/// Rejects empty paths, embedded NULs, leading `\`/`/`, drive/stream colons (`:`), `..` parent
/// traversals, and `.` or empty segments before calling the kernel. Forbid file-ID
/// lookup and reparsing during traversal, and open the final link itself.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn open_beneath(
    dir: Handle,
    rel_utf16: &[u16],
    access: u32,
    share: FILE_SHARE_MODE,
    disposition: u32,
    create_options: u32,
) -> Result<Handle, WinError> {
    const FILE_OPEN_BY_FILE_ID: u32 = 0x0000_2000;
    const OBJ_DONT_REPARSE: u32 = 0x0000_1000;
    if create_options & FILE_OPEN_BY_FILE_ID != 0 {
        return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER));
    }
    if crate::win_pure::validate_beneath_relative_utf16(rel_utf16).is_err() {
        return Err(WinError(super::foundation::ERROR_BAD_PATHNAME));
    }
    let byte_len = match u16::try_from(core::mem::size_of_val(rel_utf16)) {
        Ok(n) => n,
        Err(_) => return Err(WinError(super::foundation::ERROR_FILENAME_EXCED_RANGE)),
    };
    let name = super::foundation::UNICODE_STRING {
        Length: byte_len,
        MaximumLength: byte_len,
        Buffer: rel_utf16.as_ptr().cast_mut(),
    };
    let obj_len = match u32::try_from(size_of::<super::foundation::OBJECT_ATTRIBUTES>()) {
        Ok(n) => n,
        Err(_) => return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER)),
    };
    let oa = super::foundation::OBJECT_ATTRIBUTES {
        Length: obj_len,
        RootDirectory: dir,
        ObjectName: core::ptr::addr_of!(name),
        Attributes: super::foundation::OBJ_CASE_INSENSITIVE | OBJ_DONT_REPARSE,
        SecurityDescriptor: core::ptr::null_mut(),
        SecurityQualityOfService: core::ptr::null_mut(),
    };
    let mut iosb = super::foundation::IO_STATUS_BLOCK {
        Anonymous: super::foundation::IO_STATUS_BLOCK_0 { Status: super::foundation::STATUS_SUCCESS },
        Information: 0,
    };
    let mut out = Handle::NULL;
    // SAFETY: oa borrows the counted name, whose Buffer NT only reads for byte_len
    // bytes. Create completes before returning, with separate handle and status
    // outputs and no optional allocation-size or EA buffers.
    let status = unsafe {
        NtCreateFile(
            core::ptr::addr_of_mut!(out),
            access,
            core::ptr::addr_of!(oa),
            core::ptr::addr_of_mut!(iosb),
            core::ptr::null(),
            FILE_ATTRIBUTE_NORMAL,
            share,
            disposition,
            create_options | FILE_OPEN_REPARSE_POINT,
            core::ptr::null(),
            0,
        )
    };
    super::foundation::check_ntstatus(status)?;
    if out.is_null() || out.is_invalid() {
        return Err(WinError(super::foundation::ERROR_INVALID_HANDLE));
    }
    Ok(out)
}

/// Positioned synchronous read (`ReadFile` with `OVERLAPPED` offset). Returns `Ok(0)` at EOF.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn read_at(file: Handle, offset: u64, dst: &mut [u8]) -> Result<usize, WinError> {
    if dst.is_empty() {
        return Ok(0);
    }
    let owned = super::foundation::duplicate_handle(file, false)?;
    PositionedIo::new(&owned)?.read_at(offset, dst)
}

/// Positioned synchronous write (`WriteFile` with `OVERLAPPED` offset).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn write_at(file: Handle, offset: u64, src: &[u8]) -> Result<usize, WinError> {
    if src.is_empty() {
        return Ok(0);
    }
    let owned = super::foundation::duplicate_handle(file, false)?;
    PositionedIo::new(&owned)?.write_at(offset, src)
}

/// One worker's positioned I/O on a synchronous or overlapped file. Its event is private to the worker,
/// so simultaneous operations never wait on another worker's completion.
pub(crate) struct PositionedIo<'a> {
    file: &'a super::OwnedHandle,
    event: super::OwnedHandle,
}

enum Transfer<'a> {
    Read(&'a mut [u8]),
    Write(&'a [u8]),
}

#[blaze::noalloc]
#[blaze::nopanic]
fn private_event() -> Result<super::OwnedHandle, WinError> {
    // SAFETY: null name and attributes request a private event with default security.
    let event = unsafe {
        super::threading::CreateEventW(core::ptr::null(), Bool::TRUE, Bool::FALSE, core::ptr::null())
    };
    if event.is_null() {
        return Err(WinError::last());
    }
    // SAFETY: CreateEventW returned a new open handle owned by this caller.
    Ok(unsafe { super::OwnedHandle::from_raw(event) })
}

#[blaze::noalloc]
#[blaze::nopanic]
fn private_operation(event: &super::OwnedHandle, offset: u64) -> OVERLAPPED {
    let (lo, hi) = split_u64(offset);
    // The low bit suppresses IOCP packets carrying the address of a stack request,
    // including on immediate completion. Only the untagged owner closes the event.
    // CreateEventW returns an aligned kernel handle, so adding one sets only bit zero.
    let tagged = Handle::from_raw(event.handle().raw().cast::<u8>().wrapping_add(1).cast());
    let mut operation = OVERLAPPED { hEvent: tagged, ..OVERLAPPED::default() };
    operation.Anonymous.Anonymous.Offset = lo;
    operation.Anonymous.Anonymous.OffsetHigh = hi;
    operation
}

impl<'a> PositionedIo<'a> {
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub(crate) fn new(file: &'a super::OwnedHandle) -> Result<Self, WinError> {
        Ok(Self { file, event: private_event()? })
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn transfer(&mut self, offset: u64, buffer: Transfer<'_>) -> Result<usize, WinError> {
        let mut operation = private_operation(&self.event, offset);
        let operation = core::ptr::addr_of_mut!(operation);
        let file = self.file.handle();
        let want;
        let call = match buffer {
            Transfer::Read(dst) => {
                want = clamp_usize_to_u32(dst.len());
                // SAFETY: dst is exclusive for want bytes through completion below.
                // The fixed, tagged OVERLAPPED permits a null count pointer.
                unsafe { ReadFile(file, dst.as_mut_ptr(), want, core::ptr::null_mut(), operation) }
            }
            Transfer::Write(src) => {
                want = clamp_usize_to_u32(src.len());
                // SAFETY: src remains readable for want bytes through completion
                // below. The fixed, tagged OVERLAPPED permits a null count pointer.
                unsafe { WriteFile(file, src.as_ptr(), want, core::ptr::null_mut(), operation) }
            }
        };
        if !call.is_true() {
            let error = WinError::last();
            if error.code() != super::foundation::ERROR_IO_PENDING {
                return Err(error);
            }
        }
        let mut done = 0u32;
        // SAFETY: this exact request succeeded or is pending. The file, exclusive
        // event, buffer and unmoved operation outlive the wait and done is writable.
        unsafe { super::io::GetOverlappedResult(file, operation, core::ptr::addr_of_mut!(done), Bool::TRUE) }.ok()?;
        checked_count(done, want)
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub(crate) fn read_at(&mut self, offset: u64, dst: &mut [u8]) -> Result<usize, WinError> {
        match self.transfer(offset, Transfer::Read(dst)) {
            Err(error) if error.code() == super::foundation::ERROR_HANDLE_EOF => Ok(0),
            result => result,
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub(crate) fn write_at(&mut self, offset: u64, src: &[u8]) -> Result<usize, WinError> {
        self.transfer(offset, Transfer::Write(src))
    }
}

/// `NtFlushBuffersFileEx(FLUSH_FLAGS_FILE_DATA_SYNC_ONLY)`: data-sync barrier ordering prior
/// writes without flushing unrelated metadata.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn flush_data_sync(file: Handle) -> Result<(), WinError> {
    let mut iosb = super::foundation::IO_STATUS_BLOCK {
        Anonymous: super::foundation::IO_STATUS_BLOCK_0 { Status: super::foundation::STATUS_SUCCESS },
        Information: 0,
    };
    // SAFETY: NtFlushBuffersFileEx is synchronous even for overlapped files.
    // iosb is a live exclusive output and the reserved parameters are null/zero.
    let status = unsafe {
        NtFlushBuffersFileEx(
            file,
            FLUSH_FLAGS_FILE_DATA_SYNC_ONLY,
            core::ptr::null(),
            0,
            core::ptr::addr_of_mut!(iosb),
        )
    };
    super::foundation::check_ntstatus(status)
}

/// `SetFileInformationByHandle(FileEndOfFileInfo)`: sets a file's logical byte length.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn set_end_of_file(file: Handle, len: u64) -> Result<(), WinError> {
    let eof = match i64::try_from(len) {
        Ok(v) => v,
        Err(_) => return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER)),
    };
    let info = FILE_END_OF_FILE_INFO { EndOfFile: eof };
    set_file_information(file, &info)
}

/// `CreateDirectoryW`: creates a directory at `path` with default security attributes.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn create_directory(path: WideCStr<'_>) -> Result<(), WinError> {
    // SAFETY: `path` is NUL-terminated within its slice (`WideCStr`); null security attributes are default.
    super::foundation::check_bool(unsafe { CreateDirectoryW(path.as_ptr(), core::ptr::null()) })
}

/// `RemoveDirectoryW`: removes an empty directory at `path`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn remove_directory(path: WideCStr<'_>) -> Result<(), WinError> {
    // SAFETY: `path` is NUL-terminated within its slice (`WideCStr`).
    super::foundation::check_bool(unsafe { RemoveDirectoryW(path.as_ptr()) })
}

/// `SetFileInformationByHandle(FileDispositionInfoEx)`: marks an open handle (opened with `DELETE`)
/// for POSIX-semantics unlink immediately on close.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn dispose_posix(file: Handle) -> Result<(), WinError> {
    let info = FILE_DISPOSITION_INFO_EX {
        Flags: FILE_DISPOSITION_FLAG_DELETE | FILE_DISPOSITION_FLAG_POSIX_SEMANTICS,
    };
    set_file_information(file, &info)
}

/// `DeviceIoControl(FSCTL_DUPLICATE_EXTENTS_TO_FILE)`: zero-copy ReFS/Dev Drive block clone.
///
/// Never falls back to copying bytes (Rule 3): on filesystems without block cloning (NTFS/FAT),
/// Windows returns `ERROR_INVALID_FUNCTION` / `ERROR_NOT_SUPPORTED` / `ERROR_NOT_SAME_DEVICE`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn duplicate_extents(
    source: Handle,
    target: Handle,
    source_offset: u64,
    target_offset: u64,
    byte_count: u64,
) -> Result<(), WinError> {
    let src_off = match i64::try_from(source_offset) {
        Ok(v) => v,
        Err(_) => return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER)),
    };
    let dst_off = match i64::try_from(target_offset) {
        Ok(v) => v,
        Err(_) => return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER)),
    };
    let count = match i64::try_from(byte_count) {
        Ok(v) => v,
        Err(_) => return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER)),
    };
    let req = super::io::DUPLICATE_EXTENTS_DATA {
        FileHandle: source,
        SourceFileOffset: src_off,
        TargetFileOffset: dst_off,
        ByteCount: count,
    };
    let in_size = match u32::try_from(size_of::<super::io::DUPLICATE_EXTENTS_DATA>()) {
        Ok(n) => n,
        Err(_) => return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER)),
    };
    let owned = synchronous_file(target)?;
    let mut returned = 0u32;
    // SAFETY: the checked synchronous target permits null OVERLAPPED. The FSCTL
    // reads the matching record of in_size bytes and writes only the count.
    super::foundation::check_bool(unsafe {
        super::io::DeviceIoControl(
            owned.handle(),
            super::io::FSCTL_DUPLICATE_EXTENTS_TO_FILE,
            core::ptr::addr_of!(req).cast(),
            in_size,
            core::ptr::null_mut(),
            0,
            core::ptr::addr_of_mut!(returned),
            core::ptr::null_mut(),
        )
    })
}

/// Opens the Windows null device (`NUL`) for reading (`writable = false`) or writing
/// (`writable = true`), optionally inheritable by child processes.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn open_null_device(writable: bool, inheritable: bool) -> Result<super::OwnedHandle, WinError> {
    let nul_w: [u16; 4] = [u16::from(b'N'), u16::from(b'U'), u16::from(b'L'), 0];
    let sa_len = match u32::try_from(size_of::<SECURITY_ATTRIBUTES>()) {
        Ok(n) => n,
        Err(_) => return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER)),
    };
    let sa = SECURITY_ATTRIBUTES {
        nLength: sa_len,
        lpSecurityDescriptor: core::ptr::null_mut(),
        bInheritHandle: Bool::from(inheritable),
    };
    let access = if writable {
        super::foundation::GENERIC_WRITE
    } else {
        super::foundation::GENERIC_READ
    };
    // SAFETY: `nul_w` is a NUL-terminated UTF-16 device name and `sa` is live for the call.
    let handle = unsafe {
        CreateFileW(
            nul_w.as_ptr(),
            access,
            FILE_SHARE_READ | FILE_SHARE_WRITE,
            core::ptr::addr_of!(sa),
            OPEN_EXISTING,
            0,
            Handle::NULL,
        )
    };
    if handle.is_invalid() {
        return Err(WinError::last());
    }
    // SAFETY: `CreateFileW` just returned a newly opened kernel handle uniquely owned here.
    Ok(unsafe { super::OwnedHandle::from_raw(handle) })
}
