#![forbid(unsafe_code)]

fn main() -> bstd::entry::Exit {
    blaze_tool_env::launch(blaze_tool_rt::sibling::SiblingTool::Update)
}
