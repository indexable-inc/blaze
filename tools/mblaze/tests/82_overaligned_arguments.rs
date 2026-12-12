use core::mem::align_of;

#[derive(Clone, Copy)]
#[repr(C, align(128))]
struct Group {
    values: [u64; 16],
}

enum Packet {
    User(Group),
    Empty,
}

impl Packet {
    fn consume(self) -> u64 {
        assert_eq!((&self as *const Packet as usize) % 128, 0);
        match self {
            Packet::User(group) => group.values[2],
            Packet::Empty => 0,
        }
    }
}

fn change(mut owned: Group) -> u64 {
    assert_eq!((&owned as *const Group as usize) % 128, 0);
    owned.values[1] = 9;
    owned.values[0] + owned.values[1]
}

fn main() {
    assert_eq!(align_of::<Packet>(), 128);
    let group = Group { values: [21u64; 16] };
    assert_eq!(Packet::User(group).consume(), 21);
    assert_eq!(Packet::Empty.consume(), 0);
    assert_eq!(change(group), 30);
    assert_eq!(group.values[1], 21);
}