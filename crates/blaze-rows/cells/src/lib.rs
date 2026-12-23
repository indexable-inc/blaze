use blaze_rows::prelude::*;

#[test]
fn search() -> Result<(), blaze_rows::Error> {
    walk("src").where(.name.ends_with(".rs")).lines().where(.text.contains("TODO")).take(5).show()?;
    walk("src").lines().sort(.number).take(1).show()?;
    walk("src").lines().count().show()?;
    read("Cargo.toml").show()?;
    Ok(())
}

#[test]
fn preview() -> Result<(), blaze_rows::Error> {
    edit("Cargo.toml").replace("0.1.0", "0.2.0").show()?;
    walk("src").where(.name.ends_with(".rs")).edit().replace_all("TODO", "DONE").show()?;
    Ok(())
}

#[test]
fn owned_literals_and_empty_exits() {
    fn done(early: bool) -> Result<(), i32> {
        if early {
            return;
        }
    }

    let names: Vec<String> = ["a", "bb"];
    assert_eq!(names.len(), 2);
    assert_eq!(names[1].len(), 2);
    assert!(done(true).is_ok());
    assert!(done(false).is_ok());
}
