/// A runtime may advertise parallel workers only when every shared primitive
/// is ready. The single comptime decision keeps partial configurations serial.
pub const RuntimeCaps = struct {
    real_threads: bool,
    thread_safe_alloc: bool,
    real_mutex: bool,
    real_arc: bool,

    pub fn parallelEnabled(comptime caps: RuntimeCaps) bool {
        return caps.real_threads and caps.thread_safe_alloc and caps.real_mutex and caps.real_arc;
    }
};

pub const parallelEnabled = RuntimeCaps.parallelEnabled;

pub const CURRENT: RuntimeCaps = .{
    .real_threads = true,
    .thread_safe_alloc = true,
    .real_mutex = true,
    .real_arc = true,
};
