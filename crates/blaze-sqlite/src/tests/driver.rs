//! The driver against real SQLite: `create` then `verify`, each schema difference `verify`
//! names, values of every storage and null through `check`, `prepare`, `bind`, `step` and
//! `column`, the refusals of `bind`, `step` and `column`, and the `create table` text.

use core::any::TypeId;
use std::alloc::Global;

use blaze_int::idx;
use blaze_sql::Checked;
use blaze_sql::ddl::create_table;
use blaze_sql::desc::{Backend, RustTy, Slot, Storage, ValueRef};
use blaze_sql::schema::{Column, Schema, Table};
use blaze_sim::{Config, Tape};

use crate::{
    ColumnTypeError, Connection, DeclaredType, Error, Found, OpenMode, OpenOpts, SchemaDifference,
    SchemaError, Statement, Step, Synchronous,
};

const BOOL: RustTy<'static> = RustTy { name: "bool", id: TypeId::of::<bool>() };
const I64: RustTy<'static> = RustTy { name: "i64", id: TypeId::of::<i64>() };
const F64: RustTy<'static> = RustTy { name: "f64", id: TypeId::of::<f64>() };
const STRING: RustTy<'static> = RustTy { name: "String", id: TypeId::of::<String>() };
const BYTES: RustTy<'static> = RustTy { name: "Vec<u8>", id: TypeId::of::<Vec<u8>>() };

const fn column(
    name: &'static str,
    storage: Storage,
    rust: RustTy<'static>,
    nullable: bool,
    primary_key: bool,
) -> Column<'static> {
    Column { name, storage, rust, nullable, primary_key }
}

/// One column of each storage, none nullable.
static KINDS_COLUMNS: [Column<'static>; 6] = [
    column("id", Storage::Integer, I64, false, true),
    column("flag", Storage::Boolean, BOOL, false, false),
    column("amount", Storage::Integer, I64, false, false),
    column("ratio", Storage::Real, F64, false, false),
    column("label", Storage::Text, STRING, false, false),
    column("data", Storage::Blob, BYTES, false, false),
];
/// The same storages, each nullable.
static MAYBE_COLUMNS: [Column<'static>; 6] = [
    column("id", Storage::Integer, I64, false, true),
    column("flag", Storage::Boolean, BOOL, true, false),
    column("amount", Storage::Integer, I64, true, false),
    column("ratio", Storage::Real, F64, true, false),
    column("label", Storage::Text, STRING, true, false),
    column("data", Storage::Blob, BYTES, true, false),
];
static KINDS: Table<'static> = Table { name: "kinds", columns: &KINDS_COLUMNS };
static MAYBE: Table<'static> = Table { name: "maybe", columns: &MAYBE_COLUMNS };
static TABLES: [&Table<'static>; 2] = [&KINDS, &MAYBE];
static SCHEMA: Schema<'static> = Schema { tables: &TABLES };

/// Two primary-key columns, and a name with a `"` in it.
static PAIR_COLUMNS: [Column<'static>; 3] = [
    column("a", Storage::Integer, I64, false, true),
    column("b", Storage::Text, STRING, false, true),
    column("say \"hi\"", Storage::Real, F64, true, false),
];
static PAIR: Table<'static> = Table { name: "pair", columns: &PAIR_COLUMNS };
static PAIR_TABLES: [&Table<'static>; 1] = [&PAIR];
static PAIR_SCHEMA: Schema<'static> = Schema { tables: &PAIR_TABLES };

/// An integer column, for a table made without STRICT.
static LOOSE_COLUMNS: [Column<'static>; 1] = [column("n", Storage::Integer, I64, false, false)];
static LOOSE: Table<'static> = Table { name: "loose", columns: &LOOSE_COLUMNS };
static LOOSE_TABLES: [&Table<'static>; 1] = [&LOOSE];
static LOOSE_SCHEMA: Schema<'static> = Schema { tables: &LOOSE_TABLES };

const INSERT_KINDS: &str = "insert into kinds (id, flag, amount, ratio, label, data) \
    values ($id, $flag, $amount, $ratio, $label, $data)";
const SELECT_KINDS: &str = "select id, flag, amount, ratio, label, data from kinds where id = $id";
const INSERT_MAYBE: &str = "insert into maybe (id, flag, amount, ratio, label, data) \
    values ($id, $flag, $amount, $ratio, $label, $data)";
const SELECT_MAYBE: &str = "select id, flag, amount, ratio, label, data from maybe where id = $id";

fn ok<T>(result: Result<T, Error>) -> T {
    result.unwrap_or_else(|error| panic!("{error}"))
}

fn checked(schema: &Schema<'static>, text: &'static str) -> Checked<'static, Global> {
    blaze_sql::check(schema, text, Global).unwrap_or_else(|error| panic!("check `{text}`: {error}"))
}

fn ddl(table: &Table<'_>) -> String {
    let mut text = String::new();
    create_table(table, Backend::Sqlite, &mut text)
        .unwrap_or_else(|_| panic!("ddl for {}", table.name));
    text
}

/// A connection with `schema`'s tables created.
fn created(schema: &Schema<'_>) -> Connection {
    let connection = ok(Connection::open_memory());
    ok(connection.create(schema));
    connection
}

/// The placeholder that binds the parameter named `name`.
fn placeholder(statement: &Statement<'_>, checked: &Checked<'_, Global>, name: &str) -> u32 {
    let params = &checked.description().params;
    let at = statement
        .slots()
        .iter()
        .position(|slot| match slot {
            Slot::Scalar { param } => params[idx(*param)].name == name,
            Slot::ListItem { .. } | Slot::Array { .. } => false,
        })
        .unwrap_or_else(|| panic!("no placeholder binds ${name}"));
    u32::try_from(at + 1).expect("fewer than 2^32 placeholders")
}

/// Binds every placeholder from `values`, by its parameter's name.
fn bind_all(
    statement: &mut Statement<'_>,
    checked: &Checked<'_, Global>,
    values: &[(&str, ValueRef<'_>)],
) {
    let params = &checked.description().params;
    let slots: Vec<Slot> = statement.slots().to_vec();
    for (at, slot) in slots.iter().enumerate() {
        let Slot::Scalar { param } = slot else {
            panic!("placeholder {} is not a scalar: {slot:?}", at + 1);
        };
        let name = params[idx(*param)].name;
        let value = values
            .iter()
            .find(|(given, _)| *given == name)
            .map(|(_, value)| *value)
            .unwrap_or_else(|| panic!("no value given for ${name}"));
        let k = u32::try_from(at + 1).expect("fewer than 2^32 placeholders");
        ok(statement.bind(k, value));
    }
}

/// An owned copy of a value read, to keep past the row.
#[derive(Clone, Debug, PartialEq)]
enum Value {
    Null,
    Boolean(bool),
    Integer(i64),
    Real(f64),
    Text(String),
    Blob(Vec<u8>),
}

impl From<ValueRef<'_>> for Value {
    fn from(value: ValueRef<'_>) -> Value {
        match value {
            ValueRef::Null => Value::Null,
            ValueRef::Boolean(value) => Value::Boolean(value),
            ValueRef::Integer(value) => Value::Integer(value),
            ValueRef::Real(value) => Value::Real(value),
            ValueRef::Text(text) => Value::Text(text.into()),
            ValueRef::Blob(bytes) => Value::Blob(bytes.into()),
        }
    }
}

/// Every row `statement` gives, `width` columns each.
fn rows(statement: &mut Statement<'_>, width: u32) -> Vec<Vec<Value>> {
    let mut rows = Vec::new();
    loop {
        match ok(statement.step()) {
            Step::Row => rows
                .push((0..width).map(|index| Value::from(ok(statement.column(index)))).collect()),
            Step::Done { .. } => return rows,
        }
    }
}

/// Runs `checked` with `values` bound to its end; `changed` of its `Done`.
fn run(
    connection: &Connection,
    checked: &Checked<'_, Global>,
    values: &[(&str, ValueRef<'_>)],
) -> u64 {
    let mut statement = ok(connection.prepare(checked, &[]));
    bind_all(&mut statement, checked, values);
    loop {
        match ok(statement.step()) {
            Step::Row => {}
            Step::Done { changed } => return changed,
        }
    }
}

#[test]
fn create_then_verify_passes() {
    ok(created(&SCHEMA).verify(&SCHEMA));
    ok(created(&PAIR_SCHEMA).verify(&PAIR_SCHEMA));
}

/// `verify` of [`SCHEMA`] on a database made by `script`.
fn verify_after(script: &str) -> Error {
    let connection = ok(Connection::open_memory());
    ok(connection.execute_script(script));
    match connection.verify(&SCHEMA) {
        Ok(()) => panic!("verify passed a database made by `{script}`"),
        Err(error) => error,
    }
}

fn assert_schema_error(error: Error, table: &str, want: SchemaDifference) {
    let message = format!("{error}");
    let Error::Schema(SchemaError { table: got_table, difference }) = error else {
        panic!("not a schema difference: {message}");
    };
    assert_eq!(got_table, table, "{message}");
    assert_eq!(difference, want, "{message}");
    assert!(message.contains(table), "the message names the table: {message}");
}

#[test]
fn verify_names_a_missing_table() {
    let error = verify_after(&format!("{};", ddl(&KINDS)));
    assert_schema_error(error, "maybe", SchemaDifference::Missing);
}

#[test]
fn verify_names_a_missing_column() {
    let maybe = "create table \"maybe\" (\"id\" integer not null primary key, \
        \"flag\" integer check (\"flag\" in (0, 1)), \"amount\" integer, \"ratio\" real, \
        \"label\" text) strict";
    let error = verify_after(&format!("{}; {maybe};", ddl(&KINDS)));
    assert_schema_error(error, "maybe", SchemaDifference::MissingColumn { column: "data".into() });
}

#[test]
fn verify_names_a_column_of_another_storage() {
    let maybe = "create table \"maybe\" (\"id\" integer not null primary key, \
        \"flag\" integer check (\"flag\" in (0, 1)), \"amount\" integer, \"ratio\" text, \
        \"label\" text, \"data\" blob) strict";
    let error = verify_after(&format!("{}; {maybe};", ddl(&KINDS)));
    let message = format!("{error}");
    // SQLite may give the declared type in another case than it was written in.
    let Error::Schema(SchemaError {
        table,
        difference: SchemaDifference::Storage(DeclaredType { column, expected, declared }),
    }) = error
    else {
        panic!("not a storage difference: {message}");
    };
    assert_eq!(table, "maybe", "{message}");
    assert_eq!(column, "ratio", "{message}");
    assert_eq!(expected, Storage::Real, "{message}");
    assert!(declared.eq_ignore_ascii_case("text"), "{message}");
}

#[test]
fn like_is_case_sensitive() {
    let connection = created(&SCHEMA);
    for (text, want) in
        [("select 'A' like 'a' as matched", false), ("select 'a' like 'a' as matched", true)]
    {
        let select = checked(&SCHEMA, text);
        let mut statement = ok(connection.prepare(&select, &[]));
        assert_eq!(rows(&mut statement, 1), vec![vec![Value::Boolean(want)]], "{text}");
    }
}

#[test]
fn verify_names_a_nullable_column_declared_not_null() {
    let maybe = "create table \"maybe\" (\"id\" integer not null primary key, \
        \"flag\" integer check (\"flag\" in (0, 1)), \"amount\" integer, \"ratio\" real, \
        \"label\" text not null, \"data\" blob) strict";
    let error = verify_after(&format!("{}; {maybe};", ddl(&KINDS)));
    assert_schema_error(
        error,
        "maybe",
        SchemaDifference::Nullability { column: "label".into(), nullable_in_schema: true },
    );
}

#[test]
fn verify_names_a_table_that_is_not_strict() {
    let kinds = ddl(&KINDS);
    let loose = kinds.strip_suffix(" strict").unwrap_or_else(|| panic!("not strict: {kinds}"));
    let error = verify_after(&format!("{loose}; {};", ddl(&MAYBE)));
    assert_schema_error(error, "kinds", SchemaDifference::NotStrict);
}

#[test]
fn every_storage_and_null_round_trip() {
    let connection = created(&SCHEMA);
    let insert = checked(&SCHEMA, INSERT_KINDS);
    let values = [
        ("id", ValueRef::Integer(7)),
        ("flag", ValueRef::Boolean(true)),
        ("amount", ValueRef::Integer(-3)),
        ("ratio", ValueRef::Real(2.5)),
        ("label", ValueRef::Text("it's; -- \"quoted\"")),
        ("data", ValueRef::Blob(&[0, 1, 255])),
    ];
    assert_eq!(run(&connection, &insert, &values), 1);
    let select = checked(&SCHEMA, SELECT_KINDS);
    let mut statement = ok(connection.prepare(&select, &[]));
    bind_all(&mut statement, &select, &[("id", ValueRef::Integer(7))]);
    let want: Vec<Value> = values.iter().map(|(_, value)| Value::from(*value)).collect();
    assert_eq!(rows(&mut statement, 6), vec![want]);

    let insert = checked(&SCHEMA, INSERT_MAYBE);
    let nulls = [
        ("id", ValueRef::Integer(1)),
        ("flag", ValueRef::Null),
        ("amount", ValueRef::Null),
        ("ratio", ValueRef::Null),
        ("label", ValueRef::Null),
        ("data", ValueRef::Null),
    ];
    let full = [
        ("id", ValueRef::Integer(2)),
        ("flag", ValueRef::Boolean(false)),
        ("amount", ValueRef::Integer(i64::MIN)),
        ("ratio", ValueRef::Real(-1e300)),
        ("label", ValueRef::Text("")),
        ("data", ValueRef::Blob(&[])),
    ];
    assert_eq!(run(&connection, &insert, &nulls), 1);
    assert_eq!(run(&connection, &insert, &full), 1);
    let select = checked(&SCHEMA, SELECT_MAYBE);
    let mut statement = ok(connection.prepare(&select, &[]));
    for given in [&nulls, &full] {
        ok(statement.reset());
        bind_all(&mut statement, &select, &given[..1]);
        let want: Vec<Value> = given.iter().map(|(_, value)| Value::from(*value)).collect();
        assert_eq!(rows(&mut statement, 6), vec![want]);
    }
}

#[test]
fn column_refuses_text_in_an_integer_column_of_a_table_not_strict() {
    let connection = ok(Connection::open_memory());
    ok(connection.execute_script(
        "create table \"loose\" (\"n\" integer not null); insert into \"loose\" values ('abc');",
    ));
    let select = checked(&LOOSE_SCHEMA, "select n from loose");
    let mut statement = ok(connection.prepare(&select, &[]));
    assert_eq!(ok(statement.step()), Step::Row);
    let error =
        statement.column(0).err().unwrap_or_else(|| panic!("column read text as an integer"));
    let message = format!("{error}");
    let Error::ColumnType(ColumnTypeError { column, index, expected, got, .. }) = error else {
        panic!("not a column type error: {message}");
    };
    assert_eq!(column, "n");
    assert_eq!(index, 0);
    assert_eq!(expected.storage, Storage::Integer);
    assert!(!expected.nullable);
    assert_eq!(got, Found::Text { bytes: 3 });
    assert!(message.contains("`n`"), "the message names the column: {message}");
}

#[test]
fn done_counts_an_updates_rows() {
    let connection = created(&SCHEMA);
    let insert = checked(&SCHEMA, INSERT_KINDS);
    for id in 1..=3 {
        let row = [
            ("id", ValueRef::Integer(id)),
            ("flag", ValueRef::Boolean(false)),
            ("amount", ValueRef::Integer(0)),
            ("ratio", ValueRef::Real(0.5)),
            ("label", ValueRef::Text("x")),
            ("data", ValueRef::Blob(b"x")),
        ];
        assert_eq!(run(&connection, &insert, &row), 1);
    }
    let update = checked(&SCHEMA, "update kinds set amount = $amount where id <> $id");
    let changed = run(
        &connection,
        &update,
        &[("amount", ValueRef::Integer(9)), ("id", ValueRef::Integer(2))],
    );
    assert_eq!(changed, 2);
    let select = checked(&SCHEMA, "select id from kinds where id = $id");
    // A statement that writes nothing changed nothing, whatever ran before it.
    assert_eq!(run(&connection, &select, &[("id", ValueRef::Integer(1))]), 0);
}

#[test]
fn bind_refuses_a_value_of_another_storage() {
    let connection = created(&SCHEMA);
    let insert = checked(&SCHEMA, INSERT_KINDS);
    let mut statement = ok(connection.prepare(&insert, &[]));
    let k = placeholder(&statement, &insert, "amount");
    let result = statement.bind(k, ValueRef::Text("7"));
    let Err(error @ Error::BindType { .. }) = result else {
        panic!("bound text to an integer parameter: {result:?}");
    };
    let message = format!("{error}");
    assert!(message.contains("$amount"), "the message names the parameter: {message}");
    let k = placeholder(&statement, &insert, "label");
    assert!(matches!(statement.bind(k, ValueRef::Null), Err(Error::BindType { .. })));
}

#[test]
fn bind_refuses_a_nan() {
    let connection = created(&SCHEMA);
    let insert = checked(&SCHEMA, INSERT_KINDS);
    let mut statement = ok(connection.prepare(&insert, &[]));
    let k = placeholder(&statement, &insert, "ratio");
    assert!(matches!(statement.bind(k, ValueRef::Real(f64::NAN)), Err(Error::BindNan { .. })));
}

#[test]
fn mid_script_error_rolls_back_only_new_tables() -> Result<(), Error> {
    let connection = Connection::open_memory()?;
    connection.create(&Schema { tables: &[&MAYBE] })?;
    // "kinds" succeeds before the collision on "maybe".
    assert!(matches!(connection.create(&SCHEMA), Err(Error::Sqlite { .. })));
    connection.verify(&Schema { tables: &[&MAYBE] })?;
    connection.create(&Schema { tables: &[&KINDS] })?;
    connection.verify(&SCHEMA)
}

#[test]
fn quoted_schema_names_and_literal_data_remain_distinct() -> Result<(), Error> {
    let table = Table { name: "a\"; drop table pair; --", columns: &PAIR_COLUMNS };
    let schema = Schema { tables: &[&PAIR, &table] };
    let connection = Connection::open_memory()?;
    connection.create(&schema)?;
    connection.verify(&schema)?;
    let mut raw = crate::Raw::prepare(&connection, crate::Text::of("select ?1, 'it''s'"), 0)?;
    let value = "';\0 drop table pair; --";
    raw.bind(1, ValueRef::Text(value))?;
    assert!(raw.step()?);
    assert_eq!(raw.text_at(0)?, value);
    assert_eq!(raw.text_at(1)?, "it's");
    assert!(!raw.step()?);
    connection.verify(&schema)
}

#[test]
fn malformed_text_and_nul_are_rejected_at_string_boundaries() -> Result<(), Error> {
    assert!(matches!(Connection::open("bad\0path"), Err(Error::Nul { at: 3, .. })));
    assert!(matches!(Connection::open(""), Err(Error::Open { .. })));
    assert!(matches!(Connection::open(":memory:"), Err(Error::Open { .. })));
    let connection = Connection::open_memory()?;
    let invalid = Table { name: "bad\0name", columns: &PAIR_COLUMNS };
    assert!(matches!(
        connection.create(&Schema { tables: &[&PAIR, &invalid] }),
        Err(Error::Ddl { .. })
    ));
    assert!(matches!(
        connection.execute_script("create table partial(x);\0select 1;"),
        Err(Error::Nul { .. })
    ));
    connection.verify(&Schema { tables: &[] })?;
    assert!(matches!(
        connection.query_text("select cast(x'80' as text)"),
        Err(Error::NotUtf8 { index: 0, .. })
    ));
    Ok(())
}

#[test]
fn rebind_and_reset_charge_only_live_copies() -> Result<(), Error> {
    let connection = created(&SCHEMA);
    let insert = checked(&SCHEMA, INSERT_KINDS);
    let mut statement = connection.prepare(&insert, &[])?;
    let label = placeholder(&statement, &insert, "label");
    let data = placeholder(&statement, &insert, "data");
    statement.bind(label, ValueRef::Text("ab"))?;
    statement.bind(data, ValueRef::Blob(b"123"))?;
    assert_eq!(statement.bound_bytes, 5);
    assert!(matches!(statement.bind(label, ValueRef::Null), Err(Error::BindType { .. })));
    assert_eq!(statement.bound_bytes, 5);
    statement.bind(label, ValueRef::Text("x"))?;
    assert_eq!(statement.bound_bytes, 4);
    statement.reset()?;
    assert_eq!(statement.bound_bytes, 0);
    assert!(matches!(statement.step(), Err(Error::Unbound { .. })));
    Ok(())
}

#[test]
fn payload_budget_accounts_for_replacements_and_overflow() -> Result<(), Error> {
    use crate::{MAX_PAYLOAD_BYTES, payload_bytes};

    let full = payload_bytes(0, 0, MAX_PAYLOAD_BYTES)?;
    assert_eq!(payload_bytes(full, 8, 8)?, full);
    assert_eq!(payload_bytes(full, full, 0)?, 0);
    assert!(matches!(payload_bytes(full, 0, 1), Err(Error::Limit { .. })));
    assert!(matches!(payload_bytes(1, 0, usize::MAX), Err(Error::Limit { .. })));
    assert!(matches!(payload_bytes(0, 1, 0), Err(Error::Limit { .. })));
    Ok(())
}

#[test]
fn create_does_not_roll_back_an_existing_transaction() {
    let connection = ok(Connection::open_memory());
    ok(connection.execute_script("begin; create table pending (id integer);"));
    assert!(connection.create(&SCHEMA).is_err());
    ok(connection.execute_script("commit;"));
    assert_eq!(ok(connection.query_int("select count(*) from pending")), Some(0));
}

#[test]
fn missing_quoted_column_cannot_turn_a_predicate_into_a_constant() {
    let connection = ok(Connection::open_memory());
    ok(connection.execute_script("create table kinds (id integer not null) strict;"));
    // The result shape still agrees. With double-quoted strings enabled SQLite
    // would silently compare the text 'label' to itself on every row.
    let select = checked(&SCHEMA, "select id from kinds where label = 'label'");
    assert!(matches!(
        connection.prepare(&select, &[]),
        Err(Error::Sqlite { call: "sqlite3_prepare_v3", .. })
    ));
    assert!(matches!(
        connection.execute_script(r#"create table bad (id integer check ("missing" = 'missing'));"#),
        Err(Error::Sqlite { call: "sqlite3_exec", .. })
    ));
}

#[test]
fn failed_rebind_requires_a_fresh_value_before_step() {
    let connection = created(&SCHEMA);
    let select = checked(&SCHEMA, SELECT_KINDS);
    let mut statement = ok(connection.prepare(&select, &[]));
    ok(statement.bind(1, ValueRef::Integer(1)));
    assert!(matches!(statement.bind(1, ValueRef::Text("1")), Err(Error::BindType { .. })));
    assert!(matches!(statement.step(), Err(Error::Unbound { placeholder: 1, .. })));
    ok(statement.bind(1, ValueRef::Integer(2)));
    assert!(matches!(ok(statement.step()), Step::Done { changed: 0 }));
}

#[test]
fn step_refuses_an_unbound_placeholder() {
    let connection = created(&SCHEMA);
    let select = checked(&SCHEMA, SELECT_KINDS);
    let mut statement = ok(connection.prepare(&select, &[]));
    let result = statement.step();
    let Err(Error::Unbound { param, placeholder: 1, .. }) = result else {
        panic!("stepped with $id unbound: {result:?}");
    };
    assert_eq!(param, "id");
}

/// What the round trip writes: a value of every storage.
#[derive(Debug)]
struct Kinds {
    flag: bool,
    amount: i64,
    ratio: f64,
    label: String,
    data: Vec<u8>,
}

/// A bug to plant in the round trip, for the oracle's control.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Plant {
    /// The text bound loses its last character.
    TruncatedBind,
}

/// The oracle: `row` inserted into `kinds` and selected back reads equal (a real by `==`, so
/// `-0.0`, which SQLite may keep as the integer 0 of a REAL column, reads back as `0.0`).
fn reads_back(row: &Kinds, plant: Option<Plant>) -> Result<(), String> {
    let connection = created(&SCHEMA);
    let mut label = row.label.as_str();
    if plant == Some(Plant::TruncatedBind) {
        let mut chars = label.chars();
        chars.next_back();
        label = chars.as_str();
    }
    let values = [
        ("id", ValueRef::Integer(1)),
        ("flag", ValueRef::Boolean(row.flag)),
        ("amount", ValueRef::Integer(row.amount)),
        ("ratio", ValueRef::Real(row.ratio)),
        ("label", ValueRef::Text(label)),
        ("data", ValueRef::Blob(&row.data)),
    ];
    let insert = checked(&SCHEMA, INSERT_KINDS);
    assert_eq!(run(&connection, &insert, &values), 1);
    let select = checked(&SCHEMA, SELECT_KINDS);
    let mut statement = ok(connection.prepare(&select, &[]));
    bind_all(&mut statement, &select, &[("id", ValueRef::Integer(1))]);
    let got = rows(&mut statement, 6);
    let want = vec![vec![
        Value::Integer(1),
        Value::Boolean(row.flag),
        Value::Integer(row.amount),
        Value::Real(row.ratio),
        Value::Text(row.label.clone()),
        Value::Blob(row.data.clone()),
    ]];
    if got == want { Ok(()) } else { Err(format!("wrote {want:?}, read {got:?}")) }
}

fn kinds(tape: &Tape) -> Kinds {
    Kinds {
        flag: tape.bool("flag"),
        amount: tape.int("amount"),
        ratio: tape.f64_finite("ratio"),
        label: tape.text(0..=64, "label"),
        data: tape.bytes(0..=64, "data"),
    }
}

/// The invariant: any `i64`, finite `f64`, string (NUL and all) and byte string, bound and
/// stored in a STRICT table, reads back equal through `column`.
#[test]
fn any_value_binds_and_reads_back_equal() {
    blaze_sim::check(Config::DEFAULT, |tape| reads_back(&tape.span("row", kinds), None));
}

#[test]
fn the_oracle_catches_a_truncated_bind() {
    let row = Kinds { flag: true, amount: 1, ratio: 1.5, label: "ab".into(), data: vec![1] };
    assert!(reads_back(&row, None).is_ok());
    assert!(reads_back(&row, Some(Plant::TruncatedBind)).is_err());
}

#[test]
fn create_table_text_on_sqlite() {
    assert_eq!(
        ddl(&KINDS),
        "create table \"kinds\" (\"id\" integer not null primary key, \
         \"flag\" integer not null check (\"flag\" in (0, 1)), \"amount\" integer not null, \
         \"ratio\" real not null, \"label\" text not null, \"data\" blob not null) strict"
    );
    assert_eq!(
        ddl(&PAIR),
        "create table \"pair\" (\"a\" integer not null, \"b\" text not null, \
         \"say \"\"hi\"\"\" real, primary key (\"a\", \"b\")) strict"
    );
}

#[test]
fn create_table_text_on_postgres() {
    let postgres = |table: &Table<'_>| {
        let mut text = String::new();
        create_table(table, Backend::Postgres, &mut text).unwrap_or_else(|_| panic!("ddl"));
        text
    };
    assert_eq!(
        postgres(&KINDS),
        "create table \"kinds\" (\"id\" bigint generated by default as identity primary key, \
         \"flag\" boolean not null, \"amount\" bigint not null, \"ratio\" double precision not null, \
         \"label\" text not null, \"data\" bytea not null)"
    );
    assert_eq!(
        postgres(&PAIR),
        "create table \"pair\" (\"a\" bigint not null, \"b\" text not null, \
         \"say \"\"hi\"\"\" double precision, primary key (\"a\", \"b\"))"
    );
}

/// Temporary database file path removed (along with `-wal` and `-shm` sidecars) before and after
/// the test.
struct TempDb {
    path: String,
}

impl TempDb {
    fn new(name: &str) -> TempDb {
        let mut path = std::env::temp_dir();
        path.push(format!("blaze-sqlite-{name}-{}.db", std::process::id()));
        let path = path
            .into_os_string()
            .into_string()
            .unwrap_or_else(|os| panic!("temp path is not UTF-8: {os:?}"));
        let temp = TempDb { path };
        temp.cleanup();
        temp
    }

    fn path(&self) -> &str {
        &self.path
    }

    fn cleanup(&self) {
        for suffix in ["", "-wal", "-shm"] {
            let file = format!("{}{suffix}", self.path);
            match std::fs::remove_file(&file) {
                Err(error)
                    if error.kind() != std::io::ErrorKind::NotFound && !std::thread::panicking() =>
                {
                    panic!("failed to remove temp sqlite file `{file}`: {error}");
                }
                Ok(()) | Err(_) => {}
            }
        }
    }
}

impl Drop for TempDb {
    fn drop(&mut self) {
        self.cleanup();
    }
}

fn pragma_int(connection: &Connection, sql: &str) -> i64 {
    ok(connection.query_int(sql)).unwrap_or_else(|| panic!("`{sql}` gave no row"))
}

fn pragma_text(connection: &Connection, sql: &str) -> String {
    ok(connection.query_text(sql))
        .unwrap_or_else(|| panic!("`{sql}` gave no row"))
        .as_str()
        .to_owned()
}

#[test]
fn file_open_applies_default_pragmas() {
    let temp = TempDb::new("file-defaults");
    let connection = ok(Connection::open(temp.path()));

    assert!(pragma_text(&connection, "pragma journal_mode").eq_ignore_ascii_case("wal"));
    assert_eq!(pragma_int(&connection, "pragma page_size"), 16_384);
    assert_eq!(pragma_int(&connection, "pragma synchronous"), 1);
    assert_eq!(pragma_int(&connection, "pragma mmap_size"), 268_435_456);
    assert_eq!(pragma_int(&connection, "pragma busy_timeout"), 5_000);
    assert_eq!(pragma_int(&connection, "pragma temp_store"), 2);
    assert_eq!(pragma_int(&connection, "select 'A' like 'a'"), 0);

    ok(connection.set_synchronous(Synchronous::Full));
    assert_eq!(pragma_int(&connection, "pragma synchronous"), 2);
    ok(connection.set_synchronous(Synchronous::Normal));
    assert_eq!(pragma_int(&connection, "pragma synchronous"), 1);
}

#[test]
fn file_open_with_synchronous_full() {
    let temp = TempDb::new("file-sync-full");
    let connection =
        ok(Connection::open_with(temp.path(), OpenOpts { synchronous: Synchronous::Full, .. }));

    assert!(pragma_text(&connection, "pragma journal_mode").eq_ignore_ascii_case("wal"));
    assert_eq!(pragma_int(&connection, "pragma page_size"), 16_384);
    assert_eq!(pragma_int(&connection, "pragma synchronous"), 2);
}

#[test]
fn file_database_persists_across_close_and_reopen() {
    let temp = TempDb::new("file-reopen");
    let values = [
        ("id", ValueRef::Integer(42)),
        ("flag", ValueRef::Boolean(true)),
        ("amount", ValueRef::Integer(-17)),
        ("ratio", ValueRef::Real(3.25)),
        ("label", ValueRef::Text("apfs-wal-row")),
        ("data", ValueRef::Blob(&[0, 42, 255])),
    ];
    let want: Vec<Value> = values.iter().map(|(_, value)| Value::from(*value)).collect();
    let insert = checked(&SCHEMA, INSERT_KINDS);
    let select = checked(&SCHEMA, SELECT_KINDS);

    {
        let connection = ok(Connection::open(temp.path()));
        ok(connection.create(&SCHEMA));
        ok(connection.verify(&SCHEMA));
        assert_eq!(run(&connection, &insert, &values), 1);
    }

    {
        let reopened = ok(Connection::open(temp.path()));
        ok(reopened.verify(&SCHEMA));
        assert!(pragma_text(&reopened, "pragma journal_mode").eq_ignore_ascii_case("wal"));
        assert_eq!(pragma_int(&reopened, "pragma page_size"), 16_384);
        let mut statement = ok(reopened.prepare(&select, &[]));
        bind_all(&mut statement, &select, &[("id", ValueRef::Integer(42))]);
        assert_eq!(rows(&mut statement, 6), vec![want.clone()]);
    }

    {
        let readonly =
            ok(Connection::open_with(temp.path(), OpenOpts { mode: OpenMode::ReadOnly, .. }));
        ok(readonly.verify(&SCHEMA));
        assert_eq!(pragma_int(&readonly, "pragma busy_timeout"), 5_000);
        assert_eq!(pragma_int(&readonly, "pragma mmap_size"), 268_435_456);
        assert_eq!(pragma_int(&readonly, "pragma temp_store"), 2);
        assert_eq!(pragma_int(&readonly, "pragma page_size"), 16_384);
        assert_eq!(pragma_int(&readonly, "select 'A' like 'a'"), 0);
        let mut statement = ok(readonly.prepare(&select, &[]));
        bind_all(&mut statement, &select, &[("id", ValueRef::Integer(42))]);
        assert_eq!(rows(&mut statement, 6), vec![want]);
    }
}

#[test]
fn open_memory_stays_clean_without_file_pragmas() {
    let connection = ok(Connection::open_memory());
    assert_eq!(pragma_int(&connection, "select 'A' like 'a'"), 0);
    assert!(pragma_text(&connection, "pragma journal_mode").eq_ignore_ascii_case("memory"));
    assert_eq!(pragma_int(&connection, "pragma busy_timeout"), 0);
    ok(connection.create(&SCHEMA));
    ok(connection.verify(&SCHEMA));
}
