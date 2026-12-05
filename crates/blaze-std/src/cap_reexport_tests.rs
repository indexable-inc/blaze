use crate::cap::{Erased, FixedState, Map, Set};

#[test]
fn bstd_cap_map_and_set_reexports() {
    let scratch = blaze_own::Inline::<4096>::new();
    let erased = Erased::new(&scratch);
    with alloc = erased.handle() {
        let mut map: Map<u32, u32, FixedState> = Map::new();
        assert!(map.try_insert(1, 10).is_ok());
        assert!(map.try_insert(2, 20).is_ok());
        assert_eq!(map.get(&1), Some(&10));
        assert_eq!(map.get(&2), Some(&20));
        map.free();

        let mut set: Set<u32, FixedState> = Set::new();
        assert!(set.try_insert(42).is_ok());
        assert!(set.contains(&42));
        set.free();
    }
}
