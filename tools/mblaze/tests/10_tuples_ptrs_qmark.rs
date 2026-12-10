type Coord = (i64, i64);
type Maybe<T> = Option<T>;

static SCALE: i64 = 10;
static mut HITS: i64 = 0;

fn make_coord(x: i64, y: i64) -> Coord {
    (x * SCALE, y * SCALE)
}

fn non_zero(x: i64) -> Maybe<i64> {
    if x == 0 {
        None
    } else {
        Some(x)
    }
}

fn opt_chain(a: i64, b: i64) -> Maybe<i64> {
    let x: i64 = non_zero(a)?;
    let y: i64 = non_zero(b)?;
    Some(x + y)
}

fn checked_sub(a: i64, b: i64) -> Result<i64, i64> {
    if b > a {
        Err(-99)
    } else {
        Ok(a - b)
    }
}

fn res_chain(a: i64, b: i64, c: i64) -> Result<i64, i64> {
    let ab: i64 = checked_sub(a, b)?;
    let abc: i64 = checked_sub(ab, c)?;
    Ok(abc)
}

fn main() {
    let c: Coord = make_coord(3, 4);
    let (cx, cy) = c;
    let t_sum: i64 = c.0 + c.1 + cx + cy;

    let mut alloc: MbBumpAlloc = MbBumpAlloc::new();
    let buf: &mut [u64] = alloc.alloc_u64(3);
    let p: *mut u64 = buf.as_mut_ptr();
    let null_p: *const u64 = 0 as *const u64;
    let ptr_val: u64 = unsafe {
        HITS += 1;
        p.write(11u64);
        p.add(1).write(22u64);
        p.add(2).write(33u64);
        let q: *const u64 = p as *const u64;
        let addr: usize = q as usize;
        let roundtrip: *const u64 = addr as *const u64;
        *roundtrip + roundtrip.add(1).read() + roundtrip.add(2).read()
    };
    let is_n: bool = null_p.is_null();
    alloc.free();

    let o_ok: i64 = match opt_chain(5, 7) { Some(v) => v, None => -1 };
    let o_no: i64 = match opt_chain(5, 0) { Some(v) => v, None => -1 };
    let r_ok: i64 = match res_chain(20, 5, 3) { Ok(v) => v, Err(e) => e };
    let r_er: i64 = match res_chain(20, 25, 3) { Ok(v) => v, Err(e) => e };

    println!("tup = {}, ptr = ({}, {}, {}), q = ({}, {}, {}, {})",
             t_sum, ptr_val, is_n, HITS, o_ok, o_no, r_ok, r_er);
}
