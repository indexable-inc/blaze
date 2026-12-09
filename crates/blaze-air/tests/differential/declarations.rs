use super::{CheckStream, Divergence, Observation, compare, evaluate, guard_air, observe, reject_air, reject_record, rejected};
use blaze_air::{AirFunc, AirToSink, StageB, compile};
use blaze_sim::{Broken, Config, Tape};
use blaze_own::{DropWith, Heap, LinearGuard};
use blaze_zir::{ItemKind, ItemSigHash, ZirFile, blaze_flags, repr_flags};

#[derive(PartialEq, Eq)]
struct Signatures {
    items: Vec<ItemSigHash>,
    const_fixture: usize,
}

fn signatures(source: &str) -> Result<Signatures, Broken<Divergence>> {
    let alloc = Heap::process().alloc();
    let file = LinearGuard::new(
        with alloc = alloc { ZirFile::parse(source) }
            .map_err(|why| rejected("parse declarations", source, format!("{why:?}")))?,
        |file: ZirFile| file.drop_with(alloc),
    );
    let view = file.view();
    let find = |name: &str, kind: ItemKind| {
        (0..file.item_count())
            .find(|&i| file.item_kind[i] == kind as u8 && file.item_name_text(i) == name)
            .ok_or_else(|| rejected("item directory", source, name))
    };
    for (name, kind) in [
        ("Packet", ItemKind::Struct),
        ("Choice", ItemKind::Enum),
        ("LIMIT", ItemKind::Const),
        ("identity", ItemKind::Fn),
        ("plain_fixture", ItemKind::Fn),
    ] {
        find(name, kind)?;
    }
    Ok(Signatures {
        items: (0..file.item_count()).map(|i| view.item_sig_hash_typed(i)).collect(),
        const_fixture: find("fixture", ItemKind::Fn)?,
    })
}

fn declarations(tape: &Tape) -> Result<(), Broken<Divergence>> {
    let x = tape.int_in(-100_i64..=100, "input");
    let n = tape.int_in(1_i64..=25, "body edit");
    let lines = "\n".repeat(tape.index(12, "blank lines") + 1);
    let header = "#![no_std]\nstruct Packet<T> { value: T }\nenum Choice<T> { Empty, Value(T) }\nconst LIMIT: i64 = 10;\nfn identity<T>(value: T) -> T { value }\n";
    let original = format!(
        "{header}fn plain_fixture(x: i64) -> i64 {{ x + {n} }}\nconst fn fixture(x: i64) -> i64 {{ x + {n} }}"
    );
    let shifted = format!(
        "{lines}// moved down\n{header}fn plain_fixture(x: i64) -> i64 {{ x + {n} }}\nconst fn /* signature trivia */ fixture(x: i64) -> i64 {lines}{{ /* body trivia */ x + {n} }}"
    );
    let edited = original.replace("x +", "x -");
    let expected = signatures(&original)?;
    if signatures(&shifted)? != expected {
        return Err(rejected("signature digest drift", &shifted, "trivia edit changed a signature"));
    }
    let actual = signatures(&edited)?;
    if actual.const_fixture != expected.const_fixture
        || actual.items.len() != expected.items.len()
        || expected.items.iter().zip(&actual.items).enumerate().any(|(i, (old, new))| {
            (old != new) != (i == expected.const_fixture)
        })
    {
        return Err(rejected("signature digest drift", &edited, "only the const function signature should change"));
    }
    for (source, value) in [(&original, x + n), (&shifted, x + n), (&edited, x - n)] {
        compare(
            source,
            Observation { value, drops: Vec::new() },
            evaluate(source, &[x])?,
            blaze_sim::NoPlant,
        )?;
    }
    Ok(())
}

#[test]
fn declaration_signatures_ignore_trivia_and_only_export_const_function_bodies() {
    blaze_sim::check(Config::cases(256), declarations);
}

#[test]
fn representation_and_blaze_metadata_survive_the_record_and_sink() {
    blaze_sim::check(Config::cases(64), |tape| {
        let (hint, repr) = [
            ("soa", repr_flags::SOA),
            ("wire", repr_flags::WIRE),
            ("C", repr_flags::C),
            ("transparent", repr_flags::TRANSPARENT),
        ][tape.index(4, "representation")];
        let source = format!(
            "#![no_std]\n#[repr({hint})] struct Packet(i64);\n#[blaze::pure] fn fixture() -> i64 {{ 42 }}"
        );
        let alloc = Heap::process().alloc();
        let file = LinearGuard::new(
            with alloc = alloc { ZirFile::parse(&source) }
                .map_err(|why| rejected("parse metadata", &source, format!("{why:?}")))?,
            |file: ZirFile| file.drop_with(alloc),
        );
        let zircon = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        let view = blaze_zir::ZirView::read(&zircon)
            .map_err(|why| rejected("reopen ZIR metadata", &source, format!("{why:?}")))?;
        let packet = (0..file.item_count()).find(|&item| file.item_name_text(item) == "Packet")
            .expect("packet declaration");
        let fixture = (0..file.item_count()).find(|&item| file.item_name_text(item) == "fixture")
            .expect("fixture declaration");
        if view.item_metadata(packet).repr.flags != repr {
            return Err(rejected("ZIR representation", &source, "missing representation"));
        }
        let stage_b = with alloc = alloc {
            compile(&file, fixture)
                .map_err(|why| reject_air("compile", &source, why))?
                .lower()
        }.map(guard_air).map_err(|why| reject_air("lower", &source, why))?;
        let proof = with alloc = alloc { stage_b.verify() }
            .map_err(|why| reject_air("verify", &source, why))?;
        let bytes = proof.to_record(blaze_format::Own(alloc));
        let reopened = with alloc = alloc { AirFunc::<StageB>::read_record(&bytes) }
            .map(guard_air)
            .map_err(|why| reject_record("reopen AIR metadata", &source, why))?;
        if reopened.metadata.blaze != blaze_flags::PURE {
            return Err(rejected("AIR metadata", &source, "missing pure attribute"));
        }
        let proof = with alloc = alloc { reopened.verify() }
            .map_err(|why| reject_air("verify reopened AIR", &source, why))?;
        let mut stream = CheckStream { air: &reopened, index: 0, block: 0 };
        AirToSink::emit(&proof, &mut stream).map_err(|why| rejected("stream metadata", &source, why))?;
        compare(
            &source,
            Observation { value: 42, drops: Vec::new() },
            with alloc = alloc { proof.evaluate(&[]) }
                .map(|outcome| observe(outcome, alloc))
                .map_err(|why| reject_air("evaluate", &source, why))?,
            blaze_sim::NoPlant,
        )
    });
}
