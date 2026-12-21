const std = @import("std");
const workspace = @import("../workspace/mod.zig");
const resolve = @import("../resolve/mod.zig");
const lexer = @import("../../front/lexer.zig");
const parser = @import("../../front/parser/mod.zig");
const cas = @import("../../cas.zig");

// windows-sys generates its API with include! and windows_link::link!.
// Supply the ABI declarations as Rust so normal scopes, layouts, signatures,
// aliases and foreign symbol lowering apply to every consumer.
pub fn register(gpa: std.mem.Allocator, ws: *workspace.Workspace, res: *resolve.ResolveResult) !void {
    const name = ws.interner.lookup("windows_sys") orelse return;
    for (ws.crates.items(.name), ws.crates.items(.root_file)) |krate, fi| {
        if (krate != name or fi >= ws.files.len) continue;
        var old = ws.files.get(fi);
        // The generated root declares an out-of-line Win32 module. Only
        // complete a missing edge, preserving real bindings when loaded.
        const module = for (old.ast.rootItems()) |node| {
            const row = old.ast.nodes.get(node);
            if (row.tag != .item_mod or row.rhs != parser.null_node or ws.lookupModFile(fi, node) != null) continue;
            if (std.mem.eql(u8, old.lexed.slice(old.src, row.main_tok + 1), "Win32")) break row.main_tok;
        } else continue;
        const starts = old.lexed.tokens.items(.start);
        const src = try std.mem.concat(gpa, u8, &.{ old.src[0..starts[module]], declarations, old.src[starts[module + 2] + 1 ..] });
        errdefer gpa.free(src);
        var lexed = try lexer.lex(gpa, src);
        errdefer lexed.deinit(gpa);
        var ast = try parser.parse(gpa, src, &lexed.tokens);
        errdefer ast.deinit(gpa);
        ws.files.set(fi, .{ .path = old.path, .crate_id = old.crate_id, .src = src, .lexed = lexed, .ast = ast, .owns_src = true, .content_id = cas.hashDomain("blaze.src.v1", src) });
        errdefer ws.files.set(fi, old);
        const next = try resolve.resolveWorkspace(gpa, ws);
        res.deinit(gpa);
        res.* = next;
        if (!old.batch_owned) {
            old.ast.deinit(gpa);
            old.lexed.deinit(gpa);
            if (old.owns_src) gpa.free(old.src);
        }
    }
}

pub const declarations =
    \\mod Win32 {
    \\ pub mod Foundation {
    \\  pub type HANDLE = *mut core::ffi::c_void;
    \\  pub const NO_ERROR: u32 = 0;
    \\  #[repr(C)] pub struct FILETIME { pub dwLowDateTime: u32, pub dwHighDateTime: u32 }
    \\  extern "system" { pub fn GetLastError() -> u32; }
    \\ }
    \\ pub mod Storage { pub mod FileSystem {
    \\  use super::super::Foundation::{HANDLE, FILETIME};
    \\  pub const FILE_FLAG_BACKUP_SEMANTICS: u32 = 0x02000000;
    \\  pub const FILE_ATTRIBUTE_HIDDEN: u32 = 2;
    \\  pub const FILE_TYPE_DISK: u32 = 1;
    \\  pub const FILE_TYPE_CHAR: u32 = 2;
    \\  pub const FILE_TYPE_PIPE: u32 = 3;
    \\  #[repr(C)] pub struct BY_HANDLE_FILE_INFORMATION {
    \\   pub dwFileAttributes: u32, pub ftCreationTime: FILETIME, pub ftLastAccessTime: FILETIME,
    \\   pub ftLastWriteTime: FILETIME, pub dwVolumeSerialNumber: u32, pub nFileSizeHigh: u32,
    \\   pub nFileSizeLow: u32, pub nNumberOfLinks: u32, pub nFileIndexHigh: u32, pub nFileIndexLow: u32,
    \\  }
    \\  extern "system" {
    \\   pub fn GetFileInformationByHandle(h: HANDLE, info: *mut BY_HANDLE_FILE_INFORMATION) -> i32;
    \\   pub fn GetFileType(h: HANDLE) -> u32;
    \\  }
    \\ } }
    \\ pub mod System {
    \\  pub mod Console {
    \\   use super::super::Foundation::HANDLE;
    \\   pub const ENABLE_VIRTUAL_TERMINAL_PROCESSING: u32 = 4;
    \\   pub const FOREGROUND_BLUE: u16 = 1;
    \\   pub const FOREGROUND_GREEN: u16 = 2;
    \\   pub const FOREGROUND_RED: u16 = 4;
    \\   pub const FOREGROUND_INTENSITY: u16 = 8;
    \\   #[repr(C)] pub struct COORD { pub X:i16, pub Y:i16 }
    \\   #[repr(C)] pub struct SMALL_RECT { pub Left:i16, pub Top:i16, pub Right:i16, pub Bottom:i16 }
    \\   #[repr(C)] pub struct CONSOLE_SCREEN_BUFFER_INFO {
    \\    pub dwSize:COORD, pub dwCursorPosition:COORD, pub wAttributes:u16,
    \\    pub srWindow:SMALL_RECT, pub dwMaximumWindowSize:COORD,
    \\   }
    \\   extern "system" {
    \\    pub fn GetConsoleMode(h: HANDLE, mode: *mut u32) -> i32;
    \\    pub fn SetConsoleMode(h: HANDLE, mode: u32) -> i32;
    \\    pub fn GetConsoleScreenBufferInfo(h: HANDLE, info: *mut CONSOLE_SCREEN_BUFFER_INFO) -> i32;
    \\    pub fn SetConsoleTextAttribute(h: HANDLE, attributes: u16) -> i32;
    \\   }
    \\  }
    \\  pub mod SystemInformation {
    \\   pub type COMPUTER_NAME_FORMAT = i32;
    \\   pub const ComputerNameNetBIOS:i32 = 0;
    \\   pub const ComputerNameDnsHostname:i32 = 1;
    \\   pub const ComputerNameDnsDomain:i32 = 2;
    \\   pub const ComputerNameDnsFullyQualified:i32 = 3;
    \\   pub const ComputerNamePhysicalNetBIOS:i32 = 4;
    \\   pub const ComputerNamePhysicalDnsHostname:i32 = 5;
    \\   pub const ComputerNamePhysicalDnsDomain:i32 = 6;
    \\   pub const ComputerNamePhysicalDnsFullyQualified:i32 = 7;
    \\   extern "system" { pub fn GetComputerNameExW(format:i32, buf:*mut u16, len:*mut u32) -> i32; }
    \\  }
    \\ }
    \\}
;
