const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const Result = @import("../../types/solve/root.zig").Result;
const yes: Result = .{ .status = .yes };
const maybe: Result = .{ .status = .ambiguous };

test "rust.types.solve closure captures determine structural bounds" {
    const t = @import("std").testing;
    const checkSource = @import("../solve.zig").check;
    try t.expect(try checkSource("fn f(){need(|| 1u8)} #[lang=\"copy\"] trait C {} #[lang=\"sized\"] trait S {} fn need<F:C>(_:F){}") == null);
    try t.expect(try checkSource("fn f(mut n:u8){need(|| n=2)} #[lang=\"copy\"] trait C {} #[lang=\"sized\"] trait S {} fn need<F:C>(_:F){}") == .unsatisfied_bound);
}
