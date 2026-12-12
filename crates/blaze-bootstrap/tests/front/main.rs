macro_rules! make_sum {
    ($name:ident) => {
        fn $name() -> i32 {
            helper::add_two!(2)
        }
    };
}

make_sum!(sum);

macro_rules! run_add_two {
    () => {{
        use helper::add_two;
        fn input() -> i32 {
            2
        }
        add_two!(input())
    }};
}

fn via_import() -> i32 {
    run_add_two!()
}

#[cfg(not(unix))]
compile_error!("the Stage 1 smoke requires a Unix target");

fn main() {
    assert!(cfg!(unix));
    let _ = env!("CARGO_PKG_NAME");
    let _ = option_env!("CARGO_PKG_VERSION");
    let _ = file!();
    let _ = module_path!();
    assert!(line!() > 0);
    assert!(column!() > 0);
    let _ = include_str!("Cargo.toml");
    let x = 2 + 2;
    assert!(x == 4);
    assert!(sum() == x);
    assert!(via_import() == x);
    helper::check_local_lengths_and_defaults();
    helper::check_projected_field();
    println!("hello");
    println!("{}{}", concat!(stringify!(sum), " = "), format_args!("{}", x));
}
