//! Exercise direct and forwarded argv with the standalone inspect binary.

const INSPECT_SAMPLE: &str = "#![blaze::records]
#![blaze::error_unions]
#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = \"sized\"]
trait Sized {}

#[lang = \"copy\"]
trait Copy {}

impl Copy for u8 {}
impl Copy for u32 {}
impl Copy for i32 {}
impl Copy for bool {}

enum Infallible {}

enum ControlFlow<B, C> {
    #[lang = \"Continue\"]
    Continue(C),
    #[lang = \"Break\"]
    Break(B),
}

#[lang = \"from\"]
trait From<T> {
    fn from(value: T) -> Self;
}

impl<T> From<T> for T {
    fn from(value: T) -> Self {
        value
    }
}

trait FromResidual<R = <Self as Try>::Residual> {
    #[lang = \"from_residual\"]
    fn from_residual(residual: R) -> Self;
}

trait Try: FromResidual {
    type Output;
    type Residual;
    #[lang = \"branch\"]
    fn branch(self) -> ControlFlow<Self::Residual, Self::Output>;
}

enum Result<T, E> {
    Ok(T),
    Err(E),
}

impl<T, E> Try for Result<T, E> {
    type Output = T;
    type Residual = Result<Infallible, E>;
    fn branch(self) -> ControlFlow<Self::Residual, Self::Output> {
        match self {
            Result::Ok(v) => ControlFlow::Continue(v),
            Result::Err(e) => ControlFlow::Break(Result::Err(e)),
        }
    }
}

impl<T, E, F: From<E>> FromResidual<Result<Infallible, E>> for Result<T, F> {
    fn from_residual(residual: Result<Infallible, E>) -> Self {
        match residual {
            Result::Err(e) => Result::Err(From::from(e)),
            Result::Ok(x) => match x {},
        }
    }
}

struct ErrA(u32);
struct ErrB(u32);
struct ErrC(u32);

fn read(mode: u32) -> Result<u32, _> {
    if mode == 1 {
        Result::Err(ErrA(10))
    } else {
        Result::Ok(mode)
    }
}

fn parse(x: u32) -> Result<u32, _> {
    if x == 2 {
        Result::Err(ErrB(20))
    } else {
        Result::Ok(x + 1)
    }
}

pub fn load(mode: u32) -> Result<u32, _> {
    if mode == 3 {
        return Result::Err(ErrC(30));
    }
    let a = read(mode)?;
    let b = parse(a)?;
    Result::Ok(b)
}

fn sum_def(r: { a: u32, b: u32 = 32 }) -> u32 {
    r.a + r.b
}

fn read_host(r: { host: u32 }) -> u32 {
    r.host
}

pub fn demo(mode: u32) -> u32 {
    let x = sum_def({ a: 10u32 });
    let wide = { host: 20u32, port: 8080u32, tls: true };
    let y = read_host(wide);
    let z = match load(mode) {
        Result::Ok(v) => v,
        Result::Err(e) => match e {
            a: ErrA => a.0 + 1,
            rest => match rest {
                b: ErrB => b.0 + 2,
                c => c.0 + 3,
            },
        },
    };
    x + y + z
}
";

#[test]
fn inspect_command_emits_annotated_hints_and_json() {
    let ws = std::env::temp_dir().join(format!("blaze-tool-inspect-{}", std::process::id()));
    std::fs::create_dir(&ws).expect("create inspect workspace");
    std::fs::write(ws.join("sample.rs"), INSPECT_SAMPLE).expect("write sample");
    let inspect = |args: &[&str]| {
        let result = std::process::Command::new(env!("CARGO_BIN_EXE_blaze-inspect"))
            .args(args)
            .current_dir(&ws)
            .env("HOME", &ws)
            .env("PWD", &ws)
            .output()
            .expect("start blaze-inspect");
        assert!(result.status.success(), "{args:?} failed: {result:?}");
        String::from_utf8(result.stdout).expect("UTF-8 report")
    };

    // 1. Default LLM view output on the full file (header, outline, annotated source).
    let ann = inspect(&["sample.rs"]);
    assert!(ann.contains("# sample.rs (lines 1-127 of 127"), "missing header:\n{}", ann);
    assert!(ann.contains("> semantic-hints: complete"), "missing semantic status:\n{}", ann);
    assert!(ann.contains("## Outline") && ann.contains("`pub fn load(mode: u32) -> Result<u32, _>`"), "missing load in outline:\n{}", ann);
    assert!(ann.contains("## Source"), "missing source section:\n{}", ann);
    assert!(ann.contains("/* = "), "missing inferred return hint:\n{}", ann);
    assert!(ann.contains("/* ? ErrA */"), "missing ? ErrA hint:\n{}", ann);
    assert!(ann.contains("/*: u32*/"), "missing binding hint:\n{}", ann);
    assert!(ann.contains("/* ..defaults: b: u32 */"), "missing record default hint:\n{}", ann);
    assert!(ann.contains("/* project -> { host: u32 } */"), "missing record projection coercion hint:\n{}", ann);
    assert!(ann.contains("rest/*: ") && ann.contains("c/*: ErrC*/"), "missing union residual narrowing hints:\n{}", ann);

    // 2. Filtered JSON output (`sample.rs::load --json`).
    let json = inspect(&["inspect", "sample.rs::load", "--json"]);
    assert!(json.contains("\"outline\": ["), "missing outline array:\n{}", json);
    assert!(json.contains("\"hints\": ["), "missing hints array:\n{}", json);
    assert!(json.contains("\"name\": \"load\""), "missing load outline item:\n{}", json);
    assert!(!json.contains("\"name\": \"demo\""), "filter should exclude demo:\n{}", json);
    assert!(json.contains("\"kind\": \"inferred_return\""), "missing inferred_return hint:\n{}", json);
    assert!(json.contains("\"label\": \"= "), "missing inferred return label:\n{}", json);
    assert!(json.contains("\"kind\": \"try_propagate\""), "missing try_propagate hint:\n{}", json);
    assert!(json.contains("\"kind\": \"binding\""), "missing binding hint:\n{}", json);

    // 3. Opt-out flags (`--no-coercions --no-defaults`).
    let stripped = inspect(&["inspect", "sample.rs::demo", "--no-coercions", "--no-defaults"]);
    assert!(!stripped.contains("project ->"), "--no-coercions must omit coercions:\n{}", stripped);
    assert!(!stripped.contains("..defaults:"), "--no-defaults must omit defaults:\n{}", stripped);
    assert!(stripped.contains("/*: u32*/"), "bindings should remain enabled:\n{}", stripped);

    std::fs::remove_dir_all(&ws).expect("remove inspect workspace");
    println!("=== ANNOTATED SAMPLE (demo + load) ===\n{}", ann);
    println!("=== JSON SAMPLE (load) ===\n{}", json);
}
