//! twin of shares_join.rs: the result holds both parts, so it compiles.
use blaze_cell::Token;
use blaze_reach::Shares;

pub fn run() {
    Token::scope(|token| {
        let all: Shares<u32, _, 2, 2> = Shares::new(token, 7);
        let (one, other) = all.split::<1, 1>();
        let both: Shares<u32, _, 2, 2> = one.join(other);
        let _ = both.whole();
    });
}
