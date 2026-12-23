#![no_std]

// A callback parameter can express a nonempty row in blaze-2027.
pub fn evaluate<T>(move body: fn() -> T / {panic, diverge, unbounded}) -> T {
    body()
}
