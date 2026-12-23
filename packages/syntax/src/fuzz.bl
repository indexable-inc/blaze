//! Some infrastructure for fuzzy testing.
//!
//! We don't normally run fuzzying, so this is hopelessly bitrotten :(

use core::str::{self, FromStr};

use parser::Edition;

use crate::{Parse, SourceFile, TextRange, TextSize, WalkEvent, validation};

fn check_file_invariants(file: &Parse<SourceFile>) {
    validation::validate_block_structure(file.root());
}

pub fn check_parser(text: &str) {
    let file = SourceFile::parse(text, Edition::CURRENT);
    check_file_invariants(&file);
}

#[derive(Debug, Clone)]
pub struct CheckReparse {
    text: String,
    delete: TextRange,
    insert: String,
    edited_text: String,
}

impl CheckReparse {
    pub fn from_data(data: &[u8]) -> Option<Self> {
        const PREFIX: &str = "fn main(){\n\t";
        const SUFFIX: &str = "\n}";

        // Both the original and the edited payload are subsets of the input.
        let bound = data.len().checked_add(PREFIX.len() + SUFFIX.len())?;
        if isize::try_from(bound).is_err() || TextSize::try_from(bound).is_err() {
            return None;
        }
        let data = str::from_utf8(data).ok()?;
        let mut lines = data.lines();
        let delete_start = usize::from_str(lines.next()?).ok()?.checked_add(PREFIX.len())?;
        let delete_len = usize::from_str(lines.next()?).ok()?;
        let insert = lines.next()?.to_owned();
        let mut text = String::from(PREFIX);
        for (index, line) in lines.enumerate() {
            if index != 0 {
                text.push('\n');
            }
            text.push_str(line);
        }
        text.push_str(SUFFIX);
        let end = delete_start.checked_add(delete_len)?;
        let before = text.get(..delete_start)?;
        let after = text.get(end..)?;
        let delete = TextRange::new(delete_start.try_into().ok()?, end.try_into().ok()?);
        let edited_text = format!("{before}{insert}{after}");
        Some(CheckReparse { text, insert, delete, edited_text })
    }

    pub fn run(&self) {
        let parse = SourceFile::parse(&self.text, Edition::CURRENT);
        let new_parse = match parse.reparse(self.delete, &self.insert, Edition::CURRENT) {
            Ok(parsed) => parsed,
            Err(error) => panic!("reparse rejected an edit validated by from_data: {error:?}"),
        };
        check_file_invariants(&new_parse);
        assert_eq!(new_parse.root().text(), self.edited_text);
        let full_reparse = SourceFile::parse(&self.edited_text, Edition::CURRENT);
        // Equal node ranges can hide different token splits or trivia attachment.
        let step = |event: WalkEvent<crate::view::Element<'_>>| {
            let (enter, element) = match event {
                WalkEvent::Enter(element) => (true, element),
                WalkEvent::Leave(element) => (false, element),
            };
            (enter, element.as_token().is_some(), element.kind(), element.text_range())
        };
        assert!(
            new_parse.root().preorder_with_tokens().map(step)
                .eq(full_reparse.root().preorder_with_tokens().map(step)),
            "different syntax tree produced by the full reparse"
        );
        // FIXME
        // assert_eq!(new_file.errors(), full_reparse.errors());
    }
}
