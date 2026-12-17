use super::{Resolver, a, dep, mac, opts, pkg, record, solve};

#[test]
fn tied_extern_names_encode_in_final_unit_order() {
    // Both aliases become `lib_a`. Reversing their declarations reverses discovery IDs.
    let mut world = [
        pkg("app").member().dep(dep("lib-a").package("alpha")).dep(dep("lib_a").package("beta")),
        pkg("alpha"),
        pkg("beta"),
    ];
    let options = opts(Resolver::V2);
    let encode = |world: &[super::P]| {
        let graph = crate::must_ok(solve(world, &options), "resolve tied aliases");
        let app = crate::must_some(graph.units.iter().find(|unit| unit.name.as_str() == "app"), "app unit");
        assert_eq!(app.deps.len(), 2);
        assert_eq!(app.deps[0].name, app.deps[1].name);
        assert!(app.deps[0].unit < app.deps[1].unit);
        crate::must_ok(record::encode(&graph, &options.target, &mac(), a()), "encode tied aliases")
    };
    let first = encode(&world);
    world[0].deps.as_mut_slice().reverse();
    assert_eq!(first.as_slice(), encode(&world).as_slice());
}
