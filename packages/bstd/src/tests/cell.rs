//! Token cells: one token reads and writes every cell of its kind, and the token behind one
//! `Lock` guards them all across threads. That two live `get_mut` through one token do not
//! compile is `refusals/token_two_borrows.rs`, compiled by `tests/refusals.rs`.

use super::{root, world};
use crate::{
    Plant,
    cell::{Token, TokenCell},
    sync::Lock,
};

#[test]
fn a_token_behind_one_lock_guards_every_cell_across_threads() {
    const THREADS: u32 = 4;
    const EACH: u32 = 100;
    let (a, b) = Token::scope(|token| {
        let a = TokenCell::new(0u32);
        let b = TokenCell::new(0u64);
        let lock = Lock::new("bstd.tests.token", token);
        std::thread::scope(|threads| {
            for _ in 0..THREADS {
                threads.spawn(|| {
                    // A context is its thread's own (`Cx` is not `Send`). Each thread waits
                    // for the lock under the root of a world of its own.
                    let io = world(29, Plant::None);
                    let cx = root(&io);
                    for _ in 0..EACH {
                        match lock.lock(&cx) {
                            Ok(mut token) => {
                                *a.get_mut(&mut *token) += 1;
                                *b.get_mut(&mut *token) += 2;
                            }
                            // A thread holds the lock for two additions: a wait that ends
                            // at the root's deadline is the test's failure.
                            Err(stopped) => panic!("the token's lock, held for two additions: {stopped}"),
                        }
                    }
                });
            }
        });
        (a.into_inner(), b.into_inner())
    });
    assert_eq!((a, b), (THREADS * EACH, u64::from(THREADS * EACH) * 2));
}
