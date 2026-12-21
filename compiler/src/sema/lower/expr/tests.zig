const root = @import("../../lower.zig");
const std = root.std;

test "generic Borrow collects references from slices of references and boxes" {
    const source =
        \\use std::borrow::Borrow;
        \\struct S { x: i32, y: i32 }
        \\fn addr(h: &&S) -> usize {
        \\    let borrowed: &S = h.borrow();
        \\    borrowed as *const S as usize
        \\}
        \\#[inline(never)]
        \\fn sum_refs(items: &[&S]) -> i32 { items[0].x + items[1].y }
        \\fn read<H: Borrow<S>>(slice: &[H]) -> i32 {
        \\    let v = slice.iter().map(|h| h.borrow()).collect::<Vec<&S>>();
        \\    sum_refs(&v)
        \\}
        \\#[test] fn check() {
        \\    let a = S { x: 11, y: 17 };
        \\    let b = S { x: 23, y: 31 };
        \\    let refs = [&a, &b];
        \\    assert_eq!(addr(&refs[0]), &a as *const S as usize);
        \\    assert_eq!(read(&refs), 42);
        \\    let boxes = [Box::new(b), Box::new(a)];
        \\    assert_eq!(read(&boxes), 40);
        \\}
    ;
    try runCheck("borrow_slice", source);
}

test "raw pointers compare addresses before metadata without reading pointees" {
    try runCheck("raw_pointer_comparison",
        \\#[test] fn check() {
        \\    let bytes = [97u8, 0, 97];
        \\    let start = bytes.as_ptr();
        \\    let end = unsafe { start.add(1) };
        \\    assert!(start < end);
        \\    assert!(start <= end);
        \\    assert!(end > start);
        \\    assert!(!(start >= end));
        \\    assert!(start == start);
        \\    assert!(start != end);
        \\    let first = &bytes[0..1] as *const [u8];
        \\    let last = &bytes[2..3] as *const [u8];
        \\    let both = &bytes[0..2] as *const [u8];
        \\    assert!(first != last);
        \\    assert!(!(first == last));
        \\    assert!(first < both);
        \\    assert!(first != both);
        \\    assert!(both < last);
        \\}
    );
}

test "labeled continue from inner while rechecks outer while condition" {
    try runCheck("labeled_continue",
        \\#[test] fn check() {
        \\    let mut i = 0;
        \\    let mut visits = 0;
        \\    'outer: while i < 3 {
        \\        i += 1;
        \\        let mut j = 0;
        \\        while j < 2 {
        \\            j += 1;
        \\            visits += 1;
        \\            continue 'outer;
        \\        }
        \\        visits += 10;
        \\    }
        \\    assert_eq!(visits, 3);
        \\}
    );
}

test "labeled continue from nested slice iterators" {
    try runCheck("labeled_iter_continue",
        \\#[test] fn check() {
        \\    let slice: &[i32] = &[1, 2, 3];
        \\    let inner: &[i32] = &[1, 3];
        \\    let mut sum = 0;
        \\    'outer: for x in slice.iter() {
        \\        for y in inner.iter() {
        \\            if *x == *y { continue 'outer; }
        \\        }
        \\        sum += *x;
        \\    }
        \\    assert_eq!(sum, 2);
        \\}
    );
}

fn runCheck(name: []const u8, source: []const u8) !void {
    const jit = @import("../../../codegen/jit.zig");
    const arm = @import("../../../codegen/aarch64.zig");
    const opt = @import("../../../ir/opt.zig");
    const gpa = std.testing.allocator;
    var ws = try root.workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, name, source, .{ .include_tests = true });
    defer ws.deinit(gpa);
    var res = try root.resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try root.typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    var out = try root.lowerWorkspace(gpa, &ws, &res, &tc, .{
        .test_mode = true,
        .test_filter = "check",
        .test_panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
    });
    defer out.deinit(gpa);
    try std.testing.expectEqual(1, out.test_fns.items.len);
    _ = try opt.optimizeModule(gpa, &out.module);
    try opt.validateModule(gpa, &out.module);
    var compiled = try arm.compileModule(gpa, &out.module, .native);
    defer compiled.deinit(gpa);
    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();
    try std.testing.expect(try arena.callTestWithTimeout(out.test_fns.items[0].fn_id, 5000) == .passed);
}

test "live regression Arc<dyn SubTrait> default method borrows the original descriptor" {
    try runCheck("arc_iter_borrow",
        \\use std::sync::Arc;
        \\struct Iter<'a, T> { owner: &'a T }
        \\trait Base {
        \\    fn value(&self) -> usize;
        \\    fn iter(&self) -> Result<Iter<'_, Self>, usize> where Self: Sized {
        \\        Ok(Iter { owner: self })
        \\    }
        \\}
        \\trait SubTrait: Base {}
        \\struct Source { n: usize }
        \\impl Base for Source { fn value(&self) -> usize { self.n } }
        \\impl SubTrait for Source {}
        \\impl Base for Arc<dyn SubTrait> {
        \\    fn value(&self) -> usize { (**self).value() }
        \\}
        \\impl<'a, T: Base> Iter<'a, T> {
        \\    fn next(&mut self) -> Option<usize> { Some(self.owner.value()) }
        \\}
        \\struct Outer<'a>(Iter<'a, Arc<dyn SubTrait>>);
        \\struct Core { source: Arc<dyn SubTrait> }
        \\fn make(core: &Core) -> Outer<'_> { Outer(core.source.iter().unwrap()) }
        \\fn dirty_stack(i: usize) -> u64 {
        \\    let words = [0x5555555555555555u64; 128];
        \\    words[i]
        \\}
        \\#[test] fn check() {
        \\    let source: Arc<dyn SubTrait> = Arc::new(Source { n: 42 });
        \\    let core = Core { source };
        \\    let mut outer = make(&core);
        \\    assert_eq!(dirty_stack(17), 0x5555555555555555u64);
        \\    assert_eq!(outer.0.next().unwrap(), 42usize);
        \\}
    );
}

test "live regression Option<u64> field receives a clean inferred Some payload" {
    try runCheck("option_payload",
        \\struct Core { line_number: Option<u64> }
        \\fn dirty_stack(i: usize) -> u64 {
        \\    let words = [0x5555555555555555u64; 128];
        \\    words[i]
        \\}
        \\fn make(flag: bool) -> Core {
        \\    let n = if flag { Some(1) } else { None };
        \\    Core { line_number: n }
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(dirty_stack(17), 0x5555555555555555u64);
        \\    let core = make(true);
        \\    assert_eq!(core.line_number.unwrap(), 1u64);
        \\}
    );
}

test "live regression tuple field into Vec preserves length and first byte" {
    try runCheck("tuple_into_vec",
        \\use std::ops::Deref;
        \\struct Inner(Vec<u8>);
        \\impl Deref for Inner {
        \\    type Target = Vec<u8>;
        \\    fn deref(&self) -> &Self::Target { &self.0 }
        \\}
        \\impl From<Inner> for Vec<u8> {
        \\    fn from(inner: Inner) -> Self { inner.0 }
        \\}
        \\struct Separator(Inner);
        \\impl Separator {
        \\    fn into_bytes(self) -> Vec<u8> { self.0.into() }
        \\}
        \\#[test] fn check() {
        \\    let v = Separator(Inner(vec![b':'])).into_bytes();
        \\    assert_eq!(v.len(), 1usize);
        \\    assert_eq!(v[0], b':');
        \\}
    );
}
