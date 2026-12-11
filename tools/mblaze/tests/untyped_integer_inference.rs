struct Fields {
    opcode: u32,
    count: usize,
}

enum Variant {
    Tuple(u8),
    Record { delta: i64 },
}

fn exercise(flag: bool, blocks: usize, byte: u8) -> bool {
    let opcode = if flag { 0x1e38_0000 } else { 0 };
    let index = match flag {
        true => { 1 + 1 },
        false => 0,
    };
    let (parts, lanes, bytes) = (2, 4, 4);
    let mut b = 0;
    b += 1;
    let fields = Fields { opcode, count: index + parts };

    let low = [0, byte];
    let high = [byte, 0];
    let lane = (lanes);
    let tuple = Variant::Tuple(lane + 1);
    let offset = -1;
    let record = Variant::Record { delta: offset };

    let tuple_ok = match tuple {
        Variant::Tuple(value) => value == 5u8,
        _ => false,
    };
    let record_ok = match record {
        Variant::Record { delta } => delta == -1i64,
        _ => false,
    };
    fields.opcode == 0x1e38_0000u32 && fields.count == bytes &&
        b + 1 == blocks && 1 + blocks == 3usize &&
        (1 << byte) == 8u8 && (byte | 4) == 7u8 &&
        low[1] == high[0] && tuple_ok && record_ok
}

fn main() {
    println!("{}", exercise(true, 2, 3));
}
