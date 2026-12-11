mod kinds {
    pub enum Kind {
        Plain,
        Wrapped(Marker),
    }

    pub enum Marker {
        Named,
    }
}

struct Row {
    name: &'static str,
    values: [u16; 2],
}

const fn make_row() -> Row {
    Row { values: [4, 9], name: "row" }
}

const ROW: Row = make_row();
const NAME: &str = ROW.name;
const VALUE: u16 = ROW.values[1];
const KIND: kinds::Kind = kinds::Kind::Wrapped(kinds::Marker::Named);

fn main() -> i32 {
    if NAME.len() != 3 || VALUE != 9 {
        return 1;
    }
    match KIND {
        kinds::Kind::Wrapped(kinds::Marker::Named) => 0,
        kinds::Kind::Plain => 2,
    }
}
