//! An image of placed code: rebased to a process's addresses it is what placing the records
//! there gives, byte for byte; its bytes read back as it was; and what is no image, or one of
//! another layout, is refused by name.

use blaze_sim::{Config, Tape};

use crate::image::{
    Base, Bases, Image, ImageError, ImageLimits, Input, LONGEST, Records, StaticAt, VERSION, Why, lay_in,
};
use crate::record::{Datum, Fixup, Kind, Place, Record, To, Unwind, What};
use crate::wire::{Arch, Bind, List, Os, RecordId, StaticDef};
use crate::{CodeId, Slot, Tier};

/// [`lay_in`] with the tests' root allocator (D170 C1) and the shipped caps.
fn lay<'r>(input: &Input<'_>, records: &Records<'r>, bases: &Bases<'_>) -> Result<Image, ImageError<'r>> {
    lay_in(input, records, bases, blaze_own::testing::heap().alloc(), ImageLimits::SHIPPED)
}

/// A test's lists live as long as the test's process.
fn leak<T>(items: Vec<T>) -> &'static [T] {
    Box::leak(items.into_boxed_slice())
}

fn fixup(at: u32, kind: Kind, to: To, addend: i64) -> Fixup {
    Fixup { at, kind, to, addend }
}

/// A program of two statics and two functions for x86-64, every kind of absolute word in
/// it: a static that holds a function's address and an outside symbol's; a function that
/// reaches a static, an outside symbol and a datum through its pool, a function through its
/// slot's word and by its thunk, and holds its own address; a datum that holds another's
/// address and a function's; an unwind entry with a personality routine and a data area.
/// `addend` is added where an address is held.
struct Program {
    records: Vec<(RecordId, Record<'static>)>,
    statics: &'static [StaticDef<'static>],
    binds: &'static [Bind<'static>],
}

fn id(seed: u8) -> RecordId {
    RecordId([seed; 32])
}

fn program(addend: i64) -> Program {
    let holds = Record {
        arch: Arch::X86_64,
        what: What::Static { mutable: false, thread_local: false },
        align: 8,
        size: 16,
        bytes: leak((0..16).collect()),
        fixups: List::of(leak(vec![
            fixup(0, Kind::Abs64, To::Place(0), 0),
            fixup(8, Kind::Abs64, To::Place(1), addend),
        ])),
        places: List::of(leak(vec![Place::Function, Place::Extern("write")])),
        data: List::of(&[]),
        unwind: None,
        name: "app::HOLDS",
    };
    let zeroes = Record {
        arch: Arch::X86_64,
        what: What::Static { mutable: true, thread_local: false },
        align: 16,
        size: 32,
        bytes: &[],
        fixups: List::of(&[]),
        places: List::of(&[]),
        data: List::of(&[]),
        unwind: None,
        name: "app::ZEROES",
    };
    let first = Datum { id: [7; 32], align: 8, bytes: leak(vec![0x11; 16]), fixups: List::of(&[]), writable: false };
    let second = Datum {
        id: [8; 32],
        align: 8,
        bytes: leak(vec![0x22; 16]),
        fixups: List::of(leak(vec![
            fixup(0, Kind::Abs64, To::Data(0), addend),
            fixup(8, Kind::Abs64, To::Place(2), 0),
        ])),
        writable: false,
    };
    let reaches = Record {
        arch: Arch::X86_64,
        what: What::Code,
        align: 16,
        size: 48,
        bytes: leak(vec![0x90; 48]),
        fixups: List::of(leak(vec![
            fixup(4, Kind::GotPcRel32, To::Place(0), 0),
            fixup(12, Kind::GotPcRel32, To::Place(1), 0),
            fixup(20, Kind::GotPcRel32, To::Place(2), 0),
            fixup(28, Kind::PcRel32, To::Place(2), -4),
            fixup(32, Kind::Abs64, To::Own, addend),
            fixup(40, Kind::GotPcRel32, To::Data(1), 0),
        ])),
        places: List::of(leak(vec![Place::Static, Place::Extern("write"), Place::Function])),
        data: List::of(leak(vec![first, second])),
        unwind: Some(Unwind {
            code_align: 1,
            data_align: -8,
            return_address: 16,
            cie: &[0x0c, 0x07, 0x08],
            fde: &[0x41, 0x0e, 0x10],
            personality: Some(2),
            lsda: Some(0),
        }),
        name: "app::reaches",
    };
    let small = Record {
        arch: Arch::X86_64,
        what: What::Code,
        align: 16,
        size: 16,
        bytes: leak(vec![0xcc; 16]),
        fixups: List::of(leak(vec![fixup(0, Kind::PcRel32, To::Own, 8)])),
        places: List::of(&[]),
        // The datum the first function placed: one copy a process.
        data: List::of(leak(vec![first])),
        unwind: None,
        name: "app::small",
    };
    let statics = leak(vec![
        StaticDef { number: 0, record: id(1), refs: List::of(leak(vec![2])) },
        StaticDef { number: 1, record: id(2), refs: List::of(&[]) },
    ]);
    let bind = |slot: u32, record: u8, len: u64, refs: Vec<u32>| Bind {
        slot: Slot(slot),
        record: id(record),
        code: CodeId([record; 32]),
        tier: Tier::Zero,
        len,
        align: 16,
        refs: List::of(leak(refs)),
    };
    // The first function's pool: a cell for the static, the outside symbol and the datum.
    let binds = leak(vec![bind(0, 3, 48 + 24, vec![0, 1]), bind(1, 4, 16, vec![])]);
    Program { records: vec![(id(1), holds), (id(2), zeroes), (id(3), reaches), (id(4), small)], statics, binds }
}

impl Program {
    fn input(&self) -> Input<'static> {
        Input {
            arch: Arch::X86_64,
            os: Os::Linux,
            page: 4096,
            slots: 3,
            statics: self.statics,
            binds: self.binds,
            entry: Slot(0),
            inits: &[0],
        }
    }

    fn lay(&self, bases: &Bases<'_>) -> Image {
        let records = |id: &RecordId| self.records.iter().find(|it| it.0 == *id).map(|it| it.1);
        lay(&self.input(), &records, bases).unwrap_or_else(|why| panic!("{why}"))
    }
}

/// Where a drawn process has its mappings and its one outside symbol.
fn drawn(tape: &Tape) -> (u64, u64, u64) {
    let code = tape.int_in(1..=1u64 << 30, "code page") * 4096;
    let data = tape.int_in(1..=1u64 << 30, "data page") * 4096;
    (code, data, tape.int_in(0..=1u64 << 46, "write at"))
}

/// The image kept (laid against no process, written and read back), rebased to `bases`,
/// and with `plant` its fixes against outside symbols left out: its code and its data.
fn kept(program: &Program, bases: &Bases<'_>, plant: bool) -> (Vec<u8>, Vec<u8>) {
    let image = program.lay(&Bases::NONE);
    let mut bytes = Vec::new();
    image.encode(&mut bytes);
    let mut read = Image::decode(&bytes).unwrap_or_else(|why| panic!("{why}"));
    assert_eq!(read, image, "an image reads back as it was written");
    if plant {
        read.fixes.retain(|it| !matches!(it.base, Base::Outside(_)));
    }
    read.rebase(bases).unwrap_or_else(|why| panic!("{why}"));
    (read.area, read.data)
}

/// The refinement: an image rebased is the placement. The image the daemon keeps, made
/// against the addresses of no process, written, read back and rebased to a process's
/// mappings and symbols, holds in its code and its data exactly the bytes that placing the
/// same records at those addresses gives.
#[test]
fn an_image_rebased_is_the_placement() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let (code, data, write) = drawn(tape);
        let addend = tape.int_in(-64..=64i64, "addend");
        let program = program(addend);
        let outside = [write];
        let bases = Bases { code, data, outside: &outside, tls_thunk: 0, tls: &[] };
        let placed = program.lay(&bases);
        let (area, bytes) = kept(&program, &bases, false);
        assert_eq!(area, placed.area, "the code, with its mappings at {code:#x} and {data:#x}");
        assert_eq!(bytes, placed.data, "the data, with its mappings at {code:#x} and {data:#x}");
    });
}

/// A control of [`an_image_rebased_is_the_placement`]: an image whose fixes against outside
/// symbols are left out is not the placement.
#[test]
fn the_oracle_catches_an_image_that_leaves_a_fix_out() {
    let program = program(4);
    let outside = [0x7000_1000];
    let bases = Bases { code: 0x5000_0000, data: 0x9000_0000, outside: &outside, tls_thunk: 0, tls: &[] };
    let placed = program.lay(&bases);
    assert_eq!(kept(&program, &bases, false), (placed.area.clone(), placed.data.clone())); // clone: a test's copy
    assert_ne!(kept(&program, &bases, true), (placed.area, placed.data));
}

#[test]
fn an_image_lists_what_a_launcher_keeps_of_what_it_placed() {
    let image = program(0).lay(&Bases::NONE);
    assert_eq!(image.outside, [("write".to_owned(), false)]);
    assert_eq!(image.statics.len(), 2);
    assert!(matches!(image.statics[0], Some(StaticAt::Data(0))));
    // One copy of the datum both functions name, and the second datum.
    assert_eq!(image.datums.iter().map(|it| it.0[0]).collect::<Vec<_>>(), [7, 8]);
    let names: Vec<&str> = image.bodies.iter().map(|it| &it.name[..]).collect();
    assert_eq!(names, ["app::reaches", "app::small"]);
    assert_eq!((image.bodies[0].at, image.bodies[0].len), (0, 72));
    assert_eq!((image.bodies[1].at, image.bodies[1].len), (80, 16));
    assert!(image.bodies[0].frame.is_some() && image.bodies[1].frame.is_none());
    assert_eq!(image.area.len(), 96);
}

/// A thread-local on AArch64 Mach-O: the pool's descriptor holds the launcher's thunk and
/// what names the static to it, which an image moves as it moves an address.
#[test]
fn a_thread_local_is_rebased_through_its_descriptor() {
    let local = Record {
        arch: Arch::Aarch64,
        what: What::Static { mutable: true, thread_local: true },
        align: 8,
        size: 8,
        bytes: leak(vec![9; 8]),
        fixups: List::of(&[]),
        places: List::of(&[]),
        data: List::of(&[]),
        unwind: None,
        name: "app::LOCAL",
    };
    // `adrp x0, cell; ldr x0, [x0, cell's offset in its page]`.
    let reads = Record {
        arch: Arch::Aarch64,
        what: What::Code,
        align: 16,
        size: 8,
        bytes: leak([0x9000_0000u32, 0xf940_0000].iter().flat_map(|it| it.to_le_bytes()).collect()),
        fixups: List::of(leak(vec![
            fixup(0, Kind::TlvPage21, To::Place(0), 0),
            fixup(4, Kind::TlvPageOffset12, To::Place(0), 0),
        ])),
        places: List::of(leak(vec![Place::Static])),
        data: List::of(&[]),
        unwind: None,
        name: "app::reads",
    };
    let statics = leak(vec![StaticDef { number: 0, record: id(1), refs: List::of(&[]) }]);
    let binds = leak(vec![Bind {
        slot: Slot(0),
        record: id(2),
        code: CodeId([2; 32]),
        tier: Tier::Zero,
        len: 8 + 32,
        align: 16,
        refs: List::of(leak(vec![0])),
    }]);
    let input = Input {
        arch: Arch::Aarch64,
        os: Os::Macos,
        page: 16384,
        slots: 1,
        statics,
        binds,
        entry: Slot(0),
        inits: &[],
    };
    let records = |of: &RecordId| if *of == id(1) { Some(local) } else { (*of == id(2)).then_some(reads) };
    let tls = [0xabc0_0000];
    let bases = Bases { code: 0x1_0000_0000, data: 0x2_0000_0000, outside: &[], tls_thunk: 0x7777_0000, tls: &tls };
    let placed = lay(&input, &records, &bases).unwrap_or_else(|why| panic!("{why}"));
    let mut image = lay(&input, &records, &Bases::NONE).unwrap_or_else(|why| panic!("{why}"));
    assert_eq!(image.tls.len(), 1);
    assert_eq!((image.tls[0].size, image.tls[0].init_len), (8, 8));
    image.rebase(&bases).unwrap_or_else(|why| panic!("{why}"));
    assert_eq!(image.area, placed.area);
    assert_eq!(image.data, placed.data);
    // The descriptor: the thunk, then what names the static.
    assert_eq!(image.area[16..24], 0x7777_0000u64.to_le_bytes());
    assert_eq!(image.area[24..32], 0xabc0_0000u64.to_le_bytes());
}

#[test]
fn what_is_no_image_of_this_layout_is_refused_by_name() {
    let image = program(0).lay(&Bases::NONE);
    let mut bytes = Vec::new();
    image.encode(&mut bytes);
    let mut other = bytes.clone(); // clone: a test's copy
    other[8..12].copy_from_slice(&(VERSION + 1).to_le_bytes());
    let why = Image::decode(&other).unwrap_err().to_string();
    assert!(why.contains(&format!("layout {}", VERSION + 1)), "{why}");
    let why = Image::decode(&bytes[..bytes.len() - 3]).unwrap_err().to_string();
    assert!(why.contains("the image ends inside"), "{why}");
    let mut longer = bytes.clone(); // clone: as above
    longer.push(0);
    let why = Image::decode(&longer).unwrap_err().to_string();
    assert!(why.contains("1 bytes after the image"), "{why}");
    let refused = Image::decode(b"not an image at all").unwrap_err();
    assert_eq!(refused.why(), Why::Layout);
    assert_eq!(refused, ImageError::Magic, "{refused}");
    assert!(refused.to_string().contains("no image of placed code"), "{refused}");
}

/// A function that reaches a datum relative to itself, with no word between, cannot be
/// moved apart from the data: there is no image of it, and the refusal names it.
#[test]
fn code_relative_to_what_is_outside_the_mapping_has_no_image() {
    let datum = Datum { id: [5; 32], align: 8, bytes: leak(vec![1; 8]), fixups: List::of(&[]), writable: false };
    let record = Record {
        arch: Arch::X86_64,
        what: What::Code,
        align: 16,
        size: 16,
        bytes: leak(vec![0x90; 16]),
        fixups: List::of(leak(vec![fixup(4, Kind::PcRel32, To::Data(0), 0)])),
        places: List::of(&[]),
        data: List::of(leak(vec![datum])),
        unwind: None,
        name: "app::near",
    };
    let binds = leak(vec![Bind {
        slot: Slot(0),
        record: id(1),
        code: CodeId([1; 32]),
        tier: Tier::Zero,
        len: 16,
        align: 16,
        refs: List::of(&[]),
    }]);
    let input = Input {
        arch: Arch::X86_64,
        os: Os::Linux,
        page: 4096,
        slots: 1,
        statics: &[],
        binds,
        entry: Slot(0),
        inits: &[],
    };
    let records = |of: &RecordId| (*of == id(1)).then_some(record);
    let refused = lay(&input, &records, &Bases::NONE).unwrap_err();
    assert_eq!(refused.why(), Why::Relative);
    assert_eq!(refused.record(), Some("app::near"), "{refused}");
}

/// A program of one static `record` and no function, for a launcher of `arch`.
fn of_one_static(arch: Arch, record: Record<'static>) -> Result<Image, ImageError<'static>> {
    let statics = leak(vec![StaticDef { number: 0, record: id(1), refs: List::of(&[]) }]);
    let input =
        Input { arch, os: Os::Linux, page: 4096, slots: 1, statics, binds: &[], entry: Slot(0), inits: &[] };
    // `move`: `Records<'static>` is `dyn Fn + 'static`, so the closure owns its copy of `record`.
    let records = move |of: &RecordId| (*of == id(1)).then_some(record);
    lay(&input, &records, &Bases::NONE)
}

fn zeroes(arch: Arch, align: u32, size: u64, thread_local: bool, name: &'static str) -> Record<'static> {
    Record {
        arch,
        what: What::Static { mutable: true, thread_local },
        align,
        size,
        bytes: &[],
        fixups: List::of(&[]),
        places: List::of(&[]),
        data: List::of(&[]),
        unwind: None,
        name,
    }
}

/// Each case in which a program has no image is refused by its name, naming what of the
/// program: a static aligned past a page, a thread-local where the launcher has none, more
/// bytes than a message carries. (Code relative to data is the test above; bytes that are
/// no image, [`what_is_no_image_of_this_layout_is_refused_by_name`].)
#[test]
fn each_case_of_no_image_is_refused_by_its_name() {
    let refused = of_one_static(Arch::X86_64, zeroes(Arch::X86_64, 8192, 8, false, "app::WIDE")).unwrap_err();
    assert_eq!((refused.why(), refused.why().name()), (Why::Alignment, "aligned past a page"));
    assert_eq!(refused.record(), Some("app::WIDE"), "{refused}");
    let refused = of_one_static(Arch::X86_64, zeroes(Arch::X86_64, 8, 8, true, "app::LOCAL")).unwrap_err();
    assert_eq!(refused.why(), Why::ThreadLocal);
    assert_eq!(refused.record(), Some("app::LOCAL"), "{refused}");
    let refused =
        of_one_static(Arch::X86_64, zeroes(Arch::X86_64, 8, crate::wide(LONGEST) + 1, false, "app::LONG")).unwrap_err();
    assert_eq!(refused.why(), Why::Long);
    // And a static a page wide, of a page: an image.
    assert!(of_one_static(Arch::X86_64, zeroes(Arch::X86_64, 4096, 4096, false, "app::PAGE")).is_ok());
    // A record that was not given is no case of the program's: the input's fault.
    let input = Input {
        arch: Arch::X86_64,
        os: Os::Linux,
        page: 4096,
        slots: 1,
        statics: leak(vec![StaticDef { number: 0, record: id(9), refs: List::of(&[]) }]),
        binds: &[],
        entry: Slot(0),
        inits: &[],
    };
    let none = |_: &RecordId| -> Option<Record<'static>> { None };
    assert_eq!(lay(&input, &none, &Bases::NONE).unwrap_err().why(), Why::Input);
}

#[test]
fn placement_refuses_impossible_ranges_before_growth() {
    let area = crate::area::Area::new(8192, 4096, blaze_own::testing::heap().alloc()).unwrap();
    assert_eq!(area.plan(1, 4096, 4096), Some((4096, 8192)));
    for (len, align) in [(0, 1), (1, 0), (1, 3), (1, 8192), (u64::MAX, 8)] {
        assert_eq!(area.plan(1, len, align), None);
    }
    let mut p = program(0);
    p.records[1].1.size = u64::MAX;
    let records = |id: &RecordId| p.records.iter().find(|it| it.0 == *id).map(|it| it.1);
    let why = lay(&p.input(), &records, &Bases::NONE).unwrap_err();
    assert!(matches!(why, ImageError::PastAddressSpace { of: "app::ZEROES", .. }));
    let local = zeroes(Arch::Aarch64, 8, u64::try_from(isize::MAX).expect("positive limit"), true, "app::LOCAL");
    assert!(matches!(of_one_static(Arch::Aarch64, local), Err(ImageError::PastAddressSpace { .. })));
}

#[test]
fn decoded_addresses_and_thread_local_layouts_must_be_usable() {
    let mut image = program(0).lay(&Bases::NONE);
    image.datums[0].1 = crate::wide(image.data.len());
    let mut bytes = Vec::new();
    image.encode(&mut bytes);
    assert!(matches!(Image::decode(&bytes), Err(ImageError::OutOfRange { what: "a datum", .. })));

    let local = zeroes(Arch::Aarch64, 8, 8, true, "app::LOCAL");
    let mut image = of_one_static(Arch::Aarch64, local).unwrap();
    image.tls[0].size = u64::MAX;
    bytes.clear();
    image.encode(&mut bytes);
    assert_eq!(Image::decode(&bytes), Err(ImageError::TlsShape));
}

#[test]
fn concrete_bases_must_supply_every_outside_symbol() {
    let p = program(0);
    let records = |id: &RecordId| p.records.iter().find(|it| it.0 == *id).map(|it| it.1);
    let bases = Bases { code: 0x5000_0000, ..Bases::NONE };
    let why = ImageError::BasesDiffer { outside: 1, tls: 0, given_outside: 0, given_tls: 0 };
    assert_eq!(lay(&p.input(), &records, &bases).unwrap_err(), why);
    let mut image = p.lay(&Bases::NONE);
    assert_eq!(image.rebase(&bases), Err(why));
}

#[test]
fn bad_geometry_and_mapping_addresses_are_refused() {
    let mut image = program(0).lay(&Bases::NONE);
    let mut bytes = Vec::new();
    image.page = 3;
    image.encode(&mut bytes);
    assert_eq!(Image::decode(&bytes), Err(ImageError::Geometry));
    image.page = 4096;
    for code in [1, u64::MAX - 4095] {
        let bases = Bases { code, outside: &[0], ..Bases::NONE };
        assert!(matches!(image.rebase(&bases), Err(ImageError::Mapping { .. })));
    }
    image.fixes.last_mut().unwrap().at = u64::MAX;
    let before = (image.area.clone(), image.data.clone()); // clone: compare both buffers after refusal
    let bases = Bases { code: 0x5000_0000, data: 0x9000_0000, outside: &[0x7000_1000], ..Bases::NONE };
    assert_eq!(image.rebase(&bases), Err(ImageError::FixPastBytes { at: u64::MAX }));
    assert_eq!((image.area, image.data), before);
}

#[test]
fn fixups_must_fit_the_code_before_its_padding() {
    let mut p = program(0);
    p.records[3].1.fixups = List::of(leak(vec![fixup(12, Kind::Abs64, To::Own, 0)]));
    let records = |id: &RecordId| p.records.iter().find(|it| it.0 == *id).map(|it| it.1);
    let why = lay(&p.input(), &records, &Bases::NONE).unwrap_err();
    assert!(matches!(why, ImageError::Place { of: "app::small", .. }));
}

#[test]
fn static_initializers_must_match_their_declared_sizes() {
    for thread_local in [false, true] {
        for size in [1, u64::MAX] {
            let mut record = zeroes(Arch::Aarch64, 8, size, thread_local, "app::BAD");
            record.bytes = &[1, 2];
            let why = of_one_static(Arch::Aarch64, record).unwrap_err();
            assert!(matches!(why, ImageError::Static { of: "app::BAD", .. }));
        }
    }
}

#[test]
fn flags_and_unused_image_fields_have_one_encoding() {
    let mut image = program(0).lay(&Bases::NONE);
    image.statics.push(None);
    let mut bytes = Vec::new();
    image.encode(&mut bytes);
    assert_eq!(Image::decode(&bytes).unwrap(), image);
    // Fixed header, initializers, code, data and the fix count.
    let fixes = 54 + 8 + image.inits.len() * 4 + 8 + image.area.len() + 8 + image.data.len() + 8;
    let code = image.fixes.iter().position(|fix| fix.base == Base::Code).unwrap();
    let weak = fixes + 14 * image.fixes.len() + 8;
    // The last body has no frame. Its flag and offsets precede the name.
    let frame = bytes.len() - image.bodies.last().unwrap().name.len() - 8 - 13;
    let hole = weak + 1 + 8 + "write".len() + 8 + 8 + 2 * 9;
    for at in [fixes, fixes + 14 * code + 2, weak, hole + 1, frame, frame + 1, frame + 9] {
        let old = bytes[at];
        bytes[at] = 2;
        assert_eq!(Image::decode(&bytes).unwrap_err().why(), Why::Layout, "byte {at}");
        bytes[at] = old;
    }
}
