struct Operation {
    _asm: u32,
}

fn opcode(_asm: &Operation) -> u32 {
    _asm._asm
}

fn main() {
    let _asm = Operation { _asm: 17 };
    assert_eq!(opcode(&_asm), 17);
}
