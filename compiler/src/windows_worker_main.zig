//! Entry point for `blaze-host-worker.exe`, rooted in `src/` so `windows_box.zig` can import `fast/os_fast.zig`.
pub const main = @import("rust/host/windows_worker.zig").main;
