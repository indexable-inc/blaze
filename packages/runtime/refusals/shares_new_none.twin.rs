//! twin of shares_new_none.rs: one part, so it compiles.
use blaze_cell::Token;
use blaze_reach::Shares;

pub fn run() {
    Token::scope(|token| {
        let one: Shares<u32, _, 1, 1> = Shares::new(token, 7);
        let _ = one.whole();
    });
}
