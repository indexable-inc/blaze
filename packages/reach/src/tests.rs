use blaze_cell::Token;
use crate::{Acyclic, AnyCell, NoCapability, Shares, none};

struct Tree {
    kids: Vec<Tree>,
    name: String,
}

const _: () = assert!(none::<Tree, AnyCell>());

#[test]
fn derived_properties_hold_of_tree() {
    fn acyclic<T: ?Sized + Acyclic>() {}
    fn no_capability<T: ?Sized + NoCapability>() {}

    acyclic::<Tree>();
    no_capability::<(u8, Tree)>();
}

/// Parts are split, read and joined with the arithmetic in their types, and the handle that
/// holds every part gives the value back.
#[test]
fn shares_split_join_and_give_the_whole_back() {
    let total = Token::scope(|token| {
        let all: Shares<Tree, _, 4, 4> = Shares::new(token, Tree { kids: Vec::new(), name: "root".to_owned() });
        let (one, three) = all.split::<1, 3>();
        let (two, last) = three.split::<2, 1>();
        assert_eq!((one.name.as_str(), two.name.as_str(), last.kids.len()), ("root", "root", 0));
        let three: Shares<Tree, _, 3, 4> = one.join(two);
        let mut all: Shares<Tree, _, 4, 4> = three.join(last);
        all.get_mut().name.push('!');
        all.whole().name
    });
    assert_eq!(total, "root!");
}
