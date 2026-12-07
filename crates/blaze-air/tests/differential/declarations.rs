use super::{Divergence, compare, evaluate, rejected};
use blaze_air::Outcome;
use blaze_sim::{Broken, Config, Tape};
use blaze_zir::{DropWith, Heap, ItemKind, LinearGuard, ZirFile};

fn signatures(source: &str) -> Result<Vec<[u8; 32]>, Broken<Divergence>> {
    let alloc = Heap::process().alloc();
    let file = LinearGuard::new(
        with alloc = alloc { ZirFile::parse(source) }
            .map_err(|why| rejected("parse declarations", source, format!("{why:?}")))?,
        |file: ZirFile| file.drop_with(alloc),
    );
    for (name, kind) in [
        ("Packet", ItemKind::Struct),
        ("Choice", ItemKind::Enum),
        ("LIMIT", ItemKind::Const),
        ("identity", ItemKind::Fn),
        ("fixture", ItemKind::Fn),
    ] {
        let found = (0..file.item_count()).any(|i| {
            file.item_kind[i] == kind as u8 && file.item_name_text(i) == name
        });
        if !found {
            return Err(rejected("item directory", source, name));
        }
    }
    Ok(file.item_sig_hash.iter().copied().collect())
}

fn declarations(tape: &Tape) -> Result<(), Broken<Divergence>> {
    let x = tape.int_in(-100_i64..=100, "input");
    let n = tape.int_in(1_i64..=25, "body edit");
    let lines = "\n".repeat(tape.index(12, "blank lines") + 1);
    let header = "#![no_std]\nstruct Packet<T> { value: T }\nenum Choice<T> { Empty, Value(T) }\nconst LIMIT: i64 = 10;\nfn identity<T>(value: T) -> T { value }\n";
    let original = format!("{header}const fn fixture(x: i64) -> i64 {{ x + {n} }}");
    let shifted = format!(
        "{header}{lines}// moved down\nconst fn /* signature trivia */ fixture(x: i64) -> i64 {lines}{{ /* body trivia */ x + {n} }}"
    );
    let edited = format!("{header}const fn fixture(x: i64) -> i64 {{ x - {n} }}");
    let expected = signatures(&original)?;
    for (source, value) in [(&original, x + n), (&shifted, x + n), (&edited, x - n)] {
        if signatures(source)? != expected {
            return Err(rejected("signature digest drift", source, "item signature changed"));
        }
        compare(
            source,
            Outcome { value, drops: Vec::new() },
            evaluate(source, &[x])?,
            blaze_sim::NoPlant,
        )?;
    }
    Ok(())
}

#[test]
fn declarations_and_const_functions_keep_signatures_across_source_edits() {
    blaze_sim::check(Config::cases(256), declarations);
}
