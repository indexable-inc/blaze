#[derive(PartialEq)]
enum Token {
    End,
    Word(u8),
}

struct Key(u8, u8);

#[derive(PartialEq)]
struct Empty;

impl PartialEq for Key {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl PartialEq<u8> for Key {
    fn eq(&self, other: &u8) -> bool {
        self.1 == *other
    }
}

struct Owned {
    key: u8,
    drops: *mut u32,
}

impl Drop for Owned {
    fn drop(&mut self) {
        unsafe { *self.drops += 1; }
    }
}

impl PartialEq for Owned {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}

fn check_array_nth() {
    let mut skipped = 0u32;
    let mut yielded = 0u32;
    let mut remaining = 0u32;
    let mut expected_drops = 0u32;
    {
        let expected = Owned { key: 0, drops: &mut expected_drops as *mut u32 };
        let mut iter = [
            Owned { key: 1, drops: &mut skipped as *mut u32 },
            Owned { key: 2, drops: &mut yielded as *mut u32 },
            Owned { key: 3, drops: &mut remaining as *mut u32 },
        ].into_iter().peekable();
        assert!(iter.next_if_eq(&expected).is_none());
        assert_eq!(skipped, 0u32);
        let second = iter.nth(1);
        assert!(second.is_some());
        assert_eq!(skipped, 1u32);
        assert_eq!(yielded, 0u32);
        core::mem::drop(second);
        assert_eq!(yielded, 1u32);
        assert_eq!(remaining, 0u32);
    }
    assert_eq!(skipped, 1u32);
    assert_eq!(yielded, 1u32);
    assert_eq!(remaining, 1u32);
    assert_eq!(expected_drops, 1u32);
}

fn check_temporary() {
    let mut drops = 0u32;
    let mut expected_drops = 0u32;
    {
        let expected = Owned { key: 1, drops: &mut expected_drops as *mut u32 };
        let rejected = core::iter::once(Owned { key: 2, drops: &mut drops as *mut u32 })
            .peekable().next_if_eq(&expected);
        assert!(rejected.is_none());
        assert_eq!(drops, 1u32);
        assert_eq!(expected_drops, 0u32);
    }
    assert_eq!(drops, 1u32);
    assert_eq!(expected_drops, 1u32);
}

fn check_skipped() {
    let mut drops = 0u32;
    let mut expected_drops = 0u32;
    {
        let expected = Owned { key: 1, drops: &mut expected_drops as *mut u32 };
        let mut iter = core::iter::once(Owned { key: 2, drops: &mut drops as *mut u32 }).peekable();
        let rejected = iter.next_if_eq(&expected);
        assert!(rejected.is_none());
        assert_eq!(drops, 0u32);
        let end = iter.nth(1);
        assert!(end.is_none());
        assert_eq!(drops, 1u32);

        // Exhaustion on the second skip must not drop the first item again.
        let mut skipped = core::iter::once(Owned { key: 3, drops: &mut drops as *mut u32 }).skip(2);
        let after_skip = skipped.next();
        assert!(after_skip.is_none());
        assert_eq!(drops, 2u32);
    }
    assert_eq!(drops, 2u32);
    assert_eq!(expected_drops, 1u32);
}

fn check_owned(accept: bool) {
    let mut drops = 0u32;
    let mut expected_drops = 0u32;
    {
        let mut expected = Owned { key: 1, drops: &mut expected_drops as *mut u32 };
        let mut iter = core::iter::once(Owned { key: 2, drops: &mut drops as *mut u32 }).peekable();
        let rejected = iter.next_if_eq(&expected);
        assert!(rejected.is_none());
        assert_eq!(drops, 0u32);
        if accept {
            expected.key = 2;
            let accepted = iter.next_if_eq(&expected);
            assert!(accepted.is_some());
            core::mem::drop(accepted);
            assert_eq!(drops, 1u32);
        }
    }
    assert_eq!(drops, 1u32);
    assert_eq!(expected_drops, 1u32);
}

fn main() {
    #[derive(PartialEq)]
    struct LocalKey(u8);
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum LocalToken { End, Word }

    let mut local = core::iter::once(LocalKey(7)).peekable();
    assert!(local.next_if_eq(&LocalKey(7)).is_some());
    let word = LocalToken::Word;
    let mut local_tokens = core::iter::once(word.clone()).peekable();
    assert!(local_tokens.next_if_eq(&LocalToken::End).is_none());
    assert!(local_tokens.next_if_eq(&word).is_some());

    check_array_nth();
    check_temporary();
    check_owned(false);
    check_owned(true);
    check_skipped();
    let mut drops = 0u32;
    {
        let iter = core::iter::once(Owned { key: 1, drops: &mut drops as *mut u32 });
        core::mem::drop(iter);
        assert_eq!(drops, 1u32);
        let mut iter = core::iter::once(Owned { key: 2, drops: &mut drops as *mut u32 }).peekable();
        assert!(iter.peek().is_some());
        let last = iter.next_back();
        assert!(last.is_some());
        core::mem::drop(last);
        assert_eq!(drops, 2u32);
    }
    assert_eq!(drops, 2u32);

    let words = ["(", "word", ")"];
    let mut tokens = words.iter().copied().peekable();
    assert!(tokens.next_if_eq(&")").is_none());
    assert!(tokens.next_if_eq(&"(").is_some());
    assert!(tokens.next_if_eq(&"word").is_some());
    assert!(tokens.next_if_eq(&")").is_some());
    assert!(tokens.next_if_eq(&")").is_none());

    let a = [1u8, 2, 3];
    let b = [1u8, 2];
    let mut slices = core::iter::once(&a[..2]).peekable();
    assert!(slices.next_if_eq(&&a[..]).is_none());
    assert!(slices.next_if_eq(&&b[..]).is_some());

    let mut variants = core::iter::once(Token::Word(9)).peekable();
    assert!(variants.next_if_eq(&Token::End).is_none());
    assert!(variants.next_if_eq(&Token::Word(8)).is_none());
    assert!(variants.next_if_eq(&Token::Word(9)).is_some());

    let keys = [Key(1, 2)];
    let mut iter = keys.iter().peekable();
    assert!(iter.next_if_eq(&&Key(2, 2)).is_none());
    assert!(iter.next_if_eq(&&Key(1, 3)).is_some());

    let mut mixed = core::iter::once(Key(1, 2)).peekable();
    assert!(mixed.next_if_eq(&1u8).is_none());
    assert!(mixed.next_if_eq(&2u8).is_some());
    let mut refs = keys.iter().peekable();
    assert!(refs.next_if_eq(&&2u8).is_some());

    let mut empty = core::iter::once(Empty).peekable();
    assert!(empty.next_if_eq(&Empty).is_some());
}
