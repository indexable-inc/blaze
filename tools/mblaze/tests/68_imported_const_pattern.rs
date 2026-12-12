mod doc {
    pub(crate) const NONE: u32 = u32::MAX;
}

mod parse {
    use crate::doc::NONE;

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

fn main() {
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
