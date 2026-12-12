// Rung-1 test 11: macro_rules!, if let / while let / let-else, nested/or/@/rest patterns,
// const blocks, matches!, debug_assert!, and thread_local!.

macro_rules! sum_all {
    ($($x:expr),*) => {
        0i64 $(+ ($x))*
    };
}

macro_rules! define_counter {
    ($name:ident, $ty:ty) => {
        struct $name {
            val: $ty,
        }
        impl $name {
            fn new(v: $ty) -> Self {
                $name { val: v }
            }
            fn get(&self) -> $ty {
                self.val
            }
        }
    };
}

define_counter!(MyCounter, i64);

enum InnerErr {
    Code(i64),
    Empty,
}

enum LoadResult {
    Ok(i64),
    Err(InnerErr),
}

struct Triple {
    a: i64,
    b: i64,
    c: i64,
}

thread_local! {
    static TLS_COUNT: core::cell::Cell<u64> = core::cell::Cell::new(7u64);
}

fn unwrap_or_neg(res: LoadResult) -> i64 {
    let LoadResult::Ok(v) = res else {
        return -1i64;
    };
    v
}

fn classify(x: i64) -> i64 {
    match x {
        1 | 2 | 3 => 10i64,
        n @ 10 | n @ 20 => n * 2i64,
        _ => 0i64,
    }
}

fn main() {
    // The stage-1 scanner uses this shape to recognize a literal prefix.
    let prefix = true;
    let outline = false;
    let brace = false;
    let stop = if prefix || outline && brace { true } else { false };
    assert!(stop);
    let mut entered = false;
    while !entered || outline && brace {
        entered = true;
    }
    assert!(entered);
    let guarded = match 1i64 {
        1 if prefix || outline && brace => true,
        _ => false,
    };
    assert!(guarded);
    if (prefix || outline) && let Some(n) = Some(3i64) && n > 2 {
        assert!(n == 3);
    } else {
        panic!("lost let-chain binding");
    }

    let c = MyCounter::new(const { 20i64 + 22i64 });
    let s = sum_all!(1i64, 2i64, 3i64, 4i64);
    assert!(s == 10i64);
    debug_assert!(c.get() == 42i64);

    // Nested pattern in if let with && guard
    let r = LoadResult::Err(InnerErr::Code(99i64));
    let mut extracted = 0i64;
    if let LoadResult::Err(InnerErr::Code(code)) = r && code > 50i64 {
        extracted = code;
    }

    // while let loop
    let mut cur = Option::Some(4i64);
    let mut countdown_sum = 0i64;
    while let Option::Some(n) = cur {
        countdown_sum += n;
        if n > 1i64 {
            cur = Option::Some(n - 1i64);
        } else {
            cur = Option::None;
        }
    }

    // Struct rest pattern
    let t = Triple { a: 5i64, b: 9i64, c: 11i64 };
    let Triple { a, .. } = t;

    // let ... else
    let u1 = unwrap_or_neg(LoadResult::Ok(15i64));
    let u2 = unwrap_or_neg(LoadResult::Err(InnerErr::Empty));

    // matches! + or-patterns + @ binding
    let m_ok = if matches!(classify(2i64), 10i64) { 1i64 } else { 0i64 };
    let at_val = classify(20i64);

    // thread_local!
    let tls_before = TLS_COUNT.with(|cell| cell.get());
    let before_ref: &u64 = tls_before.borrow();
    let updated: Result<(), std::thread::AccessError> =
        TLS_COUNT.try_with(|cell| cell.set(*before_ref + 3u64));
    assert!(updated.is_ok());
    let tls_after = TLS_COUNT.try_with(core::cell::Cell::get).ok().unwrap();

    println!("counter={}", c.get());
    println!("sum={}", s);
    println!("nested={}", extracted);
    println!("while_let={}", countdown_sum);
    println!("rest_a={}", a);
    println!("let_else={} {}", u1, u2);
    println!("or_at={} {}", m_ok, at_val);
    println!("tls={}", tls_after);
}
