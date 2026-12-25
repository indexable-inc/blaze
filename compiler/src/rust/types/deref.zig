//! The methods behind `*x` where `x` is no reference.
const ids = @import("../ids.zig");
const ty = @import("ty.zig");

pub fn method(ts: ty.Types, q: anytype, mut: ty.Mutability) !ids.Def {
    const tr = (if (mut == .mut) q.lang(.deref_mut) else q.lang(.deref)) orelse return error.GapDerefTrait;
    var found: ?ids.Def = null;
    for ((try q.trait(tr)).items) |id| {
        if (q.kind(id) != .assoc_fn) continue;
        const sig = try q.signature(id);
        if (!sig.has_self or sig.suspends()) continue;
        const terms = ts.items(ts.get(sig.sig).sig.tys);
        if (terms.len != 2) continue;
        const receiver = ts.get(terms[0].term());
        const result = ts.get(terms[1].term());
        if (receiver != .ref or result != .ref or receiver.ref.mutability != mut or result.ref.mutability != mut) {
            continue;
        }
        if (receiver.ref.region != result.ref.region or (try q.generics(id)).count() != 1) continue;
        if (found != null) return error.GapAmbiguousDerefMethod;
        found = id;
    }
    return found orelse error.GapDerefMethod;
}
