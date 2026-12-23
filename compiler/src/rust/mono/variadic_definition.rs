use core::ffi::{VaList, c_int, c_long};

type Check = unsafe extern "C" fn(*const i32, ...) -> i32;

unsafe fn tail(args: &mut VaList<'_>, p: *const i32) -> bool {
    unsafe {
        let mut n = 1i32;
        while n <= 9 {
            if args.next_arg::<c_int>() != -n || args.next_arg::<f64>() != n as f64 + 0.5 {
                return false;
            }
            n += 1;
        }
        args.next_arg::<c_long>() == -29
            && args.next_arg::<*const i32>() == p
            && args.next_arg::<i64>() == 1i64 << 40
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn blaze_check_args(p: *const i32, mut args: ...) -> i32 {
    unsafe {
        if args.next_arg::<f64>() != -0.25 || args.next_arg::<c_long>() != 21 {
            return 0;
        }
        let mut copy = args.clone();
        if !tail(&mut copy, p) { return 0; }
        tail(&mut args, p) as i32
    }
}

unsafe extern "C" {
    #[link_name = "blaze_check_args"]
    fn linked(p: *const i32, ...) -> i32;
}

macro_rules! check {
    ($f:ident, $p:ident) => {
        unsafe {
            $f($p, -0.25, 21 as c_long, -1, 1.5, -2, 2.5, -3, 3.5, -4, 4.5, -5, 5.5,
               -6, 6.5, -7, 7.5, -8, 8.5, -9, 9.5, -29 as c_long, $p, 1i64 << 40)
        }
    };
}

fn indirect(f: Check, p: *const i32) -> i32 {
    check!(f, p)
}

fn run() -> i32 {
    let x = 17;
    let p = &x as *const i32;
    check!(blaze_check_args, p) + 2 * indirect(blaze_check_args, p) + 4 * check!(linked, p)
}
