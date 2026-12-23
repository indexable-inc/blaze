//! Compares how a module and a program describe the type of the entry. The compiler writes both texts
//! (`compiler/src/rust/mono/module.zig`), one fact on each line: `NAME: VALUE`.

use std::fmt;

/// The first fact that the two sides do not share.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Difference {
    pub name: String,
    pub module: Option<String>,
    pub program: Option<String>,
}

/// `Ok` when every fact is the same.
pub(crate) fn same(module: &str, program: &str) -> Result<(), Difference> {
    if module == program {
        return Ok(());
    }
    let (mut ours, mut theirs) = (program.lines(), module.lines());
    loop {
        let (a, b) = (theirs.next(), ours.next());
        if a.is_some() && a == b {
            continue;
        }
        let (module_fact, program_fact) = (a.map(split), b.map(split));
        let name = module_fact.or(program_fact).map_or("", |fact| fact.0);
        let (Some((theirs_name, theirs)), Some((ours_name, ours))) = (module_fact, program_fact) else {
            return Err(Difference { name: name.into(), module: module_fact.map(|f| f.1.into()), program: program_fact.map(|f| f.1.into()) });
        };
        if theirs_name == ours_name {
            return Err(Difference { name: name.into(), module: Some(theirs.into()), program: Some(ours.into()) });
        }
        // A field that only one side has moves all lines after it.
        let elsewhere = |text: &str, name: &str| text.lines().map(split).find(|fact| fact.0 == name).map(|fact| fact.1.to_owned());
        let in_program = elsewhere(program, theirs_name);
        return Err(if in_program.is_none() {
            Difference { name: theirs_name.into(), module: Some(theirs.into()), program: None }
        } else {
            Difference { name: ours_name.into(), module: elsewhere(module, ours_name), program: Some(ours.into()) }
        });
    }
}

/// A path has `::` in it, so the space counts.
fn split(line: &str) -> (&str, &str) {
    line.split_once(": ").unwrap_or((line, ""))
}

impl fmt::Display for Difference {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = &self.name;
        match (&self.module, &self.program) {
            (Some(module), Some(program)) => write!(f, "`{name}` is `{module}` in the module, and the program has `{program}`"),
            (Some(module), None) => write!(f, "the module has `{name}: {module}`, and the program does not"),
            (None, Some(program)) => write!(f, "the program has `{name}: {program}`, and the module does not"),
            (None, None) => write!(f, "the descriptions of the module and the program differ"),
        }?;
        f.write_str(". Restart the program with what it is built from now")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const WORLD: &str = "entry: fn(&mut state::World)\nstate::World: struct of 8 bytes, aligned to 4\nstate::World.score: u32 at 0\nstate::World.speed: f32 at 4\n";

    fn told(module: &str) -> String {
        same(module, WORLD).unwrap_err().to_string()
    }

    #[test]
    fn a_difference_shows_both_sides() {
        assert_eq!(same(WORLD, WORLD), Ok(()));
        let speed = told(&WORLD.replace("f32", "i32"));
        assert!(speed.starts_with("`state::World.speed` is `i32 at 4` in the module, and the program has `f32 at 4`."), "{speed}");
    }

    #[test]
    fn a_field_of_one_side_is_named_though_all_lines_after_it_moved() {
        let more = WORLD.replace("state::World.speed", "state::World.lives: u32 at 4\nstate::World.speed");
        assert!(told(&more).starts_with("the module has `state::World.lives: u32 at 4`, and the program does not."));
        let less = WORLD.replace("state::World.score: u32 at 0\n", "");
        assert!(told(&less).starts_with("the program has `state::World.score: u32 at 0`, and the module does not."));
        let end = WORLD.replace("state::World.speed: f32 at 4\n", "");
        assert!(told(&end).starts_with("the program has `state::World.speed: f32 at 4`, and the module does not."));
    }
}
