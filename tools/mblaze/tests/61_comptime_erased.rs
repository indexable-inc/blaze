#[rustc_comptime]
fn erased_runtime_call(value: u32) -> u32 {
    only_available_at_comptime(value)
}

#[rustc_comptime]
fn unused_erased() -> u32 {
    also_only_available_at_comptime()
}

unsafe extern "C" {
    fn getchar() -> i32;
}

fn main() {
    let mode = unsafe { getchar() };
    if mode == 1 {
        let _ = erased_runtime_call(41);
    }
    assert!(mode == 0);
}
