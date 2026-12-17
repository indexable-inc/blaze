mod doc {
    pub(crate) const NONE: u32 = u32::MAX;
    pub(crate) const TITLE: &str = "title";
}

mod parse {
    use crate::doc::{NONE, TITLE};

    pub fn is_heading(name: Option<&str>) -> bool {
        matches!(name, Some(TITLE | "heading"))
    }

    pub fn first_child() -> u32 {
        let mut first = NONE;
        let mut last = NONE;
        for id in 0u32..2u32 {
            match last {
                NONE => first = id,
                _ => {}
            }
            last = id;
        }
        first
    }
}

enum Form { Unit, Named { id: u8 } }
fn singleton_id(items: &[(u8, Form)]) -> u8 {
    match items {
        [(_, Form::Named { id })] => *id,
        [] | [(_, Form::Unit)] | [_, _, ..] => 0u8,
    }
}
struct Entry { form: Form, flag: bool }

fn single_unit(items: &[Entry]) -> bool {
    match items {
        [Entry { form: Form::Unit, flag }] => *flag,
        [] | [Entry { form: Form::Named { .. }, .. }] | [_, _, ..] => false,
    }
}

fn invoke(mut f: impl FnMut(u32)) { f(7); }

fn main() {
    // The Ok pattern precedes the first constraint on the error type.
    let mut state = Ok(false);
    invoke(|a| {
        if matches!(state, Ok(false)) { state = Err(a); }
    });
    assert!(matches!(state, Err(7)));
    assert!(parse::is_heading(Some("title")));
    assert!(!parse::is_heading(Some("body")));
    assert!(single_unit(&[Entry { form: Form::Unit, flag: true }]));
    assert!(singleton_id(&[(0u8, Form::Named { id: 5u8 })]) == 5u8);
    assert!(!single_unit(&[Entry { form: Form::Named { id: 3 }, flag: true }]));
    assert!(is_zero_sized(Some(Ty(0))));
    assert!(!is_zero_sized(Some(Ty(1))));
    assert_eq!(parse::first_child(), 0u32);
}

#[derive(PartialEq, Eq)]
struct Ty(u16);
impl Ty {
    const NONE: Ty = Ty(0);
}

fn is_zero_sized(ty: Option<Ty>) -> bool {
    match ty {
        Some(Ty::NONE) => true,
        _ => false,
    }
}
