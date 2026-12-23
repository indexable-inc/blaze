// In src/lib.rs add #[cfg(test)] #[path = "../compile_fail/clock.rs"] mod clock;
// Run blaze test packages/memo. Expect a forbidden effect in the callback to evaluate.
// The descriptor deliberately claims purity. Only the instantiated body counts.
use crate::{AskError, Handle, Question, Store};
use blaze_reflect::{CodeDigest, FnInfo, ReflectFn};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Clock;

impl ReflectFn for Clock {
    const INFO: FnInfo = FnInfo {
        name: "clock",
        params: &[],
        return_ty: "Result<u32, AskError<u32, Self>>",
        is_pure: true,
        code_digest: CodeDigest::from_bytes([2; 32]),
    };
}

impl Question<u32, u32> for Clock {
    fn compute(self, _: &mut Handle<'_, u32, u32, Self>, _: u32) -> Result<u32, AskError<u32, Self>> {
        Ok(if std::time::SystemTime::now() == std::time::UNIX_EPOCH { 0 } else { 1 })
    }
}

#[test]
fn cannot_read_clock() {
    let space = blaze_own::Inline::<1024>::new();
    let erased = blaze_own::Erased::new(&space);
    let mut store = Store::new(erased.handle(), 1).expect("store");
    let _ = store.ask(Clock, 0);
    store.free();
}
