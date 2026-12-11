//! Default keyboard contexts, actions, menu items, and keybindings (ported from `scene/20-keys.flecs`).

use crate::keys::{Bytes, Does, EditOp, Keybind, MenuItem, SelectN, Selector, SpawnKind, When, ZoomStep};
use harness_native_flecs::prelude::*;

fn menu(bar: &str, title: &str, sep: u8) -> MenuItem {
    MenuItem { bar: ScriptString::from(bar), title: ScriptString::from(title), sep }
}

fn kb(key: &str, cmd: u8, shift: u8, opt: u8, ctrl: u8) -> Keybind {
    Keybind { key: ScriptString::from(key), cmd, shift, opt, ctrl }
}

pub fn build(w: WorldRef<'_>) {
    // ---- contexts (`ctx.*`) ----
    let ctx = w.entity_named("ctx").add(flecs::OrderedChildren::ID);
    let ctx_terminal = ctx.child("Terminal");
    let ctx_tree = ctx.child("Tree");
    let ctx_palette = ctx.child("Palette");
    let ctx_picker = ctx.child("Picker");
    let ctx_archive = ctx.child("Archive");
    let ctx_learn = ctx.child("Learn");
    let ctx_chat = ctx.child("Chat");
    let ctx_browser = ctx.child("Browser");

    // ---- actions (`act.*`) ----
    let act = w.entity_named("act").add(flecs::OrderedChildren::ID);

    let act_hide = act
        .child("Hide")
        .set(Selector { sel: ScriptString::from("hide:") })
        .set(menu("harness", "Hide harness", 0));
    let act_quit = act
        .child("Quit")
        .set(Selector { sel: ScriptString::from("terminate:") })
        .set(menu("harness", "Quit harness", 1));

    let act_new_chat = act.child("NewChat").set(menu("File", "New", 0));
    let act_open_chat = act.child("OpenChat").set(menu("File", "Open Chat\u{2026}", 0));
    let _act_picker = act.child("Picker").set(menu("File", "New\u{2026}", 0));

    let act_spawn = w.prefab("act::Spawn");
    let act_spawn_claude = act
        .child("SpawnClaude")
        .is_a(act_spawn)
        .set(SpawnKind { kind: ScriptString::from("claude"), title: ScriptString::from("Claude") })
        .set(menu("File", "New Claude", 0));
    let _act_spawn_claude_tui = act
        .child("SpawnClaudeTui")
        .is_a(act_spawn)
        .set(SpawnKind { kind: ScriptString::from("claude-tui"), title: ScriptString::from("") })
        .set(menu("File", "New Claude (Terminal)", 0));
    let act_spawn_codex = act
        .child("SpawnCodex")
        .is_a(act_spawn)
        .set(SpawnKind { kind: ScriptString::from("codex"), title: ScriptString::from("Codex") })
        .set(menu("File", "New Codex", 0));
    let _act_spawn_codex_tui = act
        .child("SpawnCodexTui")
        .is_a(act_spawn)
        .set(SpawnKind { kind: ScriptString::from("codex-tui"), title: ScriptString::from("") })
        .set(menu("File", "New Codex (Terminal)", 0));
    let act_spawn_cursor = act
        .child("SpawnCursor")
        .is_a(act_spawn)
        .set(SpawnKind { kind: ScriptString::from("cursor"), title: ScriptString::from("Cursor") })
        .set(menu("File", "New Cursor", 0));
    let act_spawn_shell = act
        .child("SpawnShell")
        .is_a(act_spawn)
        .set(SpawnKind { kind: ScriptString::from("shell"), title: ScriptString::from("Shell") })
        .set(menu("File", "New Shell", 0));

    let act_rename = act.child("Rename").set(menu("File", "Rename", 1));
    let act_archive = act.child("Archive").set(menu("File", "Archive", 0));

    let act_cut = act
        .child("Cut")
        .set(Selector { sel: ScriptString::from("cut:") })
        .set(menu("Edit", "Cut", 0));
    let act_copy = act
        .child("Copy")
        .set(Selector { sel: ScriptString::from("copy:") })
        .set(menu("Edit", "Copy", 0));
    let act_paste = act
        .child("Paste")
        .set(Selector { sel: ScriptString::from("paste:") })
        .set(menu("Edit", "Paste", 0));
    let act_select_all = act.child("SelectAll").set(menu("Edit", "Select All", 0));
    let act_emoji_picker = act
        .child("EmojiPicker")
        .set(Selector { sel: ScriptString::from("orderFrontCharacterPalette:") })
        .set(menu("Edit", "Emoji & Symbols", 1));

    let act_toggle_sidebar = act.child("ToggleSidebar").set(menu("View", "Toggle Sidebar", 0));
    let act_toggle_web = act.child("ToggleWeb").set(menu("View", "Toggle Browser", 0));
    let act_palette = act.child("Palette").set(menu("View", "Command Palette", 0));

    let act_zoom = w.prefab("act::Zoom");
    let act_zoom_in = act
        .child("ZoomIn")
        .is_a(act_zoom)
        .set(ZoomStep { step: 1 })
        .set(menu("View", "Zoom In", 1));
    let act_zoom_out = act
        .child("ZoomOut")
        .is_a(act_zoom)
        .set(ZoomStep { step: -1 })
        .set(menu("View", "Zoom Out", 0));
    let act_zoom_reset = act.child("ZoomReset").set(menu("View", "Actual Size", 0));
    let act_toggle_stats = act.child("ToggleStats").set(menu("View", "Debug Stats", 1));

    let act_prev_object = act.child("PrevObject").set(menu("Go", "Previous Object", 0));
    let act_next_object = act.child("NextObject").set(menu("Go", "Next Object", 0));

    let act_select_index = w.prefab("act::SelectIndex");
    let act_select1 = act.child("Select1").is_a(act_select_index).set(SelectN { n: 1 });
    let act_select2 = act.child("Select2").is_a(act_select_index).set(SelectN { n: 2 });
    let act_select3 = act.child("Select3").is_a(act_select_index).set(SelectN { n: 3 });
    let act_select4 = act.child("Select4").is_a(act_select_index).set(SelectN { n: 4 });
    let act_select5 = act.child("Select5").is_a(act_select_index).set(SelectN { n: 5 });
    let act_select6 = act.child("Select6").is_a(act_select_index).set(SelectN { n: 6 });
    let act_select7 = act.child("Select7").is_a(act_select_index).set(SelectN { n: 7 });
    let act_select8 = act.child("Select8").is_a(act_select_index).set(SelectN { n: 8 });
    let act_select9 = act.child("Select9").is_a(act_select_index).set(SelectN { n: 9 });

    let act_minimize = act
        .child("Minimize")
        .set(Selector { sel: ScriptString::from("performMiniaturize:") })
        .set(menu("Window", "Minimize", 0));

    let act_tree_up = act.child("TreeUp");
    let act_tree_down = act.child("TreeDown");
    let act_tree_fold = act.child("TreeFold");
    let act_tree_unfold = act.child("TreeUnfold");
    let act_tree_leave = act.child("TreeLeave");

    let act_palette_close = act.child("PaletteClose");
    let act_palette_up = act.child("PaletteUp");
    let act_palette_down = act.child("PaletteDown");
    let act_palette_run = act.child("PaletteRun");
    let act_palette_erase = act.child("PaletteErase");

    let act_search_clear = act.child("SearchClear");
    let act_search_erase = act.child("SearchErase");
    let act_archive_open_first = act.child("ArchiveOpenFirst");

    let act_learn_next = act.child("LearnNext");
    let act_learn_course = act.child("LearnCourse");
    let act_learn_forward = act.child("LearnForward");
    let act_learn_up = act.child("LearnUp");
    let act_learn_down = act.child("LearnDown");
    let act_learn_move_up = act.child("LearnMoveUp");
    let act_learn_move_down = act.child("LearnMoveDown");
    let act_learn_back = act.child("LearnBack");
    let act_learn_erase = act.child("LearnErase");

    let act_send_bytes = w.prefab("act::SendBytes");
    let act_word_left = act.child("WordLeft").is_a(act_send_bytes).set(Bytes { bytes: ScriptString::from("^[b") });
    let act_word_right = act.child("WordRight").is_a(act_send_bytes).set(Bytes { bytes: ScriptString::from("^[f") });
    let act_word_erase = act.child("WordErase").is_a(act_send_bytes).set(Bytes { bytes: ScriptString::from("^[^?") });
    let act_word_delete = act.child("WordDelete").is_a(act_send_bytes).set(Bytes { bytes: ScriptString::from("^[d") });
    let act_line_start = act.child("LineStart").is_a(act_send_bytes).set(Bytes { bytes: ScriptString::from("^A") });
    let act_line_end = act.child("LineEnd").is_a(act_send_bytes).set(Bytes { bytes: ScriptString::from("^E") });
    let act_line_erase = act.child("LineErase").is_a(act_send_bytes).set(Bytes { bytes: ScriptString::from("^U") });
    let act_undo = act.child("Undo").is_a(act_send_bytes).set(Bytes { bytes: ScriptString::from("^_") });

    let act_edit = w.prefab("act::Edit");
    let edit_act = |name: &str, op: &str| {
        act.child(name).is_a(act_edit).set(EditOp { op: ScriptString::from(op) })
    };
    let act_chat_send = edit_act("ChatSend", "send");
    let act_chat_newline = edit_act("ChatNewline", "newline");
    let act_chat_submit = edit_act("ChatSubmit", "submit");
    let act_chat_complete = edit_act("ChatComplete", "complete");
    let act_chat_interrupt = edit_act("ChatInterrupt", "interrupt");
    let act_chat_pick_model = edit_act("ChatPickModel", "pick_model");
    let act_chat_effort_next = edit_act("ChatEffortNext", "effort_next");
    let act_chat_left = edit_act("ChatLeft", "left");
    let act_chat_right = edit_act("ChatRight", "right");
    let act_chat_up = edit_act("ChatUp", "up");
    let act_chat_down = edit_act("ChatDown", "down");
    let act_chat_word_left = edit_act("ChatWordLeft", "word_left");
    let act_chat_word_right = edit_act("ChatWordRight", "word_right");
    let act_chat_line_start = edit_act("ChatLineStart", "line_start");
    let act_chat_line_end = edit_act("ChatLineEnd", "line_end");
    let act_chat_doc_start = edit_act("ChatDocStart", "doc_start");
    let act_chat_doc_end = edit_act("ChatDocEnd", "doc_end");
    let act_chat_sel_left = edit_act("ChatSelectLeft", "select_left");
    let act_chat_sel_right = edit_act("ChatSelectRight", "select_right");
    let act_chat_sel_up = edit_act("ChatSelectUp", "select_up");
    let act_chat_sel_down = edit_act("ChatSelectDown", "select_down");
    let act_chat_sel_word_left = edit_act("ChatSelectWordLeft", "select_word_left");
    let act_chat_sel_word_right = edit_act("ChatSelectWordRight", "select_word_right");
    let act_chat_sel_line_start = edit_act("ChatSelectLineStart", "select_line_start");
    let act_chat_sel_line_end = edit_act("ChatSelectLineEnd", "select_line_end");
    let act_chat_backspace = edit_act("ChatBackspace", "backspace");
    let act_chat_delete = edit_act("ChatDelete", "delete");
    let act_chat_word_erase = edit_act("ChatWordErase", "word_erase");
    let act_chat_word_delete = edit_act("ChatWordDelete", "word_delete");
    let act_chat_line_erase = edit_act("ChatLineErase", "line_erase");

    let act_web_focus_url = act.child("WebFocusUrl");
    let act_web_back = act.child("WebBack");
    let act_web_forward = act.child("WebForward");
    let act_web_reload = act.child("WebReload");

    // ---- bindings (`key.*`) ----
    let key = w.entity_named("key").add(flecs::OrderedChildren::ID);
    let bind = |name: &str, chord: Keybind, action: EntityView<'_>, when: Option<EntityView<'_>>| {
        let e = key.child(name).set(chord).add((Does::id(), action));
        if let Some(c) = when {
            e.add((When::id(), c));
        }
    };

    // Global bindings
    bind("hide", kb("h", 1, 0, 0, 0), act_hide, None);
    bind("quit", kb("q", 1, 0, 0, 0), act_quit, None);

    bind("new_chat", kb("n", 1, 0, 0, 0), act_new_chat, None);
    bind("new_shell", kb("n", 1, 1, 0, 0), act_spawn_shell, None);
    bind("new_claude", kb("t", 1, 0, 0, 0), act_spawn_claude, None);
    bind("new_codex", kb("t", 1, 1, 0, 0), act_spawn_codex, None);
    bind("rename", kb("r", 1, 0, 0, 0), act_rename, None);
    bind("open_chat", kb("o", 1, 0, 0, 0), act_open_chat, None);
    bind("archive", kb("w", 1, 0, 0, 0), act_archive, None);

    bind("cut", kb("x", 1, 0, 0, 0), act_cut, None);
    bind("copy", kb("c", 1, 0, 0, 0), act_copy, None);
    bind("paste", kb("v", 1, 0, 0, 0), act_paste, None);
    bind("select_all", kb("a", 1, 0, 0, 0), act_select_all, None);
    bind("emoji", kb("space", 1, 0, 0, 1), act_emoji_picker, None);

    bind("sidebar", kb("s", 1, 0, 0, 0), act_toggle_sidebar, None);
    bind("web", kb("b", 1, 1, 0, 0), act_toggle_web, None);
    bind("palette", kb("k", 1, 0, 0, 0), act_palette, None);
    bind("zoom_in", kb("=", 1, 0, 0, 0), act_zoom_in, None);
    bind("zoom_in_plus", kb("=", 1, 1, 0, 0), act_zoom_in, None);
    bind("zoom_out", kb("-", 1, 0, 0, 0), act_zoom_out, None);
    bind("zoom_reset", kb("0", 1, 0, 0, 0), act_zoom_reset, None);
    bind("stats", kb("f3", 0, 0, 0, 0), act_toggle_stats, None);

    bind("prev", kb("[", 1, 0, 0, 0), act_prev_object, None);
    bind("next", kb("]", 1, 0, 0, 0), act_next_object, None);
    bind("select_1", kb("1", 1, 0, 0, 0), act_select1, None);
    bind("select_2", kb("2", 1, 0, 0, 0), act_select2, None);
    bind("select_3", kb("3", 1, 0, 0, 0), act_select3, None);
    bind("select_4", kb("4", 1, 0, 0, 0), act_select4, None);
    bind("select_5", kb("5", 1, 0, 0, 0), act_select5, None);
    bind("select_6", kb("6", 1, 0, 0, 0), act_select6, None);
    bind("select_7", kb("7", 1, 0, 0, 0), act_select7, None);
    bind("select_8", kb("8", 1, 0, 0, 0), act_select8, None);
    bind("select_9", kb("9", 1, 0, 0, 0), act_select9, None);

    bind("minimize", kb("m", 1, 0, 0, 0), act_minimize, None);

    // Tree context
    bind("tree_up", kb("up", 0, 0, 0, 0), act_tree_up, Some(ctx_tree));
    bind("tree_down", kb("down", 0, 0, 0, 0), act_tree_down, Some(ctx_tree));
    bind("tree_ctrl_p", kb("p", 0, 0, 0, 1), act_tree_up, Some(ctx_tree));
    bind("tree_ctrl_n", kb("n", 0, 0, 0, 1), act_tree_down, Some(ctx_tree));
    bind("tree_fold", kb("left", 0, 0, 0, 0), act_tree_fold, Some(ctx_tree));
    bind("tree_fold_siblings", kb("left", 0, 0, 1, 0), act_tree_fold, Some(ctx_tree));
    bind("tree_unfold", kb("right", 0, 0, 0, 0), act_tree_unfold, Some(ctx_tree));
    bind("tree_unfold_siblings", kb("right", 0, 0, 1, 0), act_tree_unfold, Some(ctx_tree));
    bind("tree_return", kb("return", 0, 0, 0, 0), act_tree_leave, Some(ctx_tree));
    bind("tree_escape", kb("escape", 0, 0, 0, 0), act_tree_leave, Some(ctx_tree));

    // Palette context
    bind("palette_escape", kb("escape", 0, 0, 0, 0), act_palette_close, Some(ctx_palette));
    bind("palette_up", kb("up", 0, 0, 0, 0), act_palette_up, Some(ctx_palette));
    bind("palette_down", kb("down", 0, 0, 0, 0), act_palette_down, Some(ctx_palette));
    bind("palette_ctrl_p", kb("p", 0, 0, 0, 1), act_palette_up, Some(ctx_palette));
    bind("palette_ctrl_n", kb("n", 0, 0, 0, 1), act_palette_down, Some(ctx_palette));
    bind("palette_return", kb("return", 0, 0, 0, 0), act_palette_run, Some(ctx_palette));
    bind("palette_enter", kb("enter", 0, 0, 0, 0), act_palette_run, Some(ctx_palette));
    bind("palette_backspace", kb("backspace", 0, 0, 0, 0), act_palette_erase, Some(ctx_palette));

    // Picker context
    bind("picker_escape", kb("escape", 0, 0, 0, 0), act_palette_close, Some(ctx_picker));
    bind("picker_up", kb("up", 0, 0, 0, 0), act_palette_up, Some(ctx_picker));
    bind("picker_down", kb("down", 0, 0, 0, 0), act_palette_down, Some(ctx_picker));
    bind("picker_ctrl_p", kb("p", 0, 0, 0, 1), act_palette_up, Some(ctx_picker));
    bind("picker_ctrl_n", kb("n", 0, 0, 0, 1), act_palette_down, Some(ctx_picker));
    bind("picker_tab", kb("tab", 0, 0, 0, 0), act_palette_down, Some(ctx_picker));
    bind("picker_backtab", kb("tab", 0, 1, 0, 0), act_palette_up, Some(ctx_picker));
    bind("picker_return", kb("return", 0, 0, 0, 0), act_palette_run, Some(ctx_picker));
    bind("picker_enter", kb("enter", 0, 0, 0, 0), act_palette_run, Some(ctx_picker));
    bind("picker_1", kb("1", 0, 0, 0, 0), act_spawn_claude, Some(ctx_picker));
    bind("picker_2", kb("2", 0, 0, 0, 0), act_spawn_codex, Some(ctx_picker));
    bind("picker_3", kb("3", 0, 0, 0, 0), act_spawn_cursor, Some(ctx_picker));
    bind("picker_4", kb("4", 0, 0, 0, 0), act_spawn_shell, Some(ctx_picker));
    bind("picker_claude", kb("c", 0, 0, 0, 0), act_spawn_claude, Some(ctx_picker));
    bind("picker_codex", kb("x", 0, 0, 0, 0), act_spawn_codex, Some(ctx_picker));
    bind("picker_cursor", kb("u", 0, 0, 0, 0), act_spawn_cursor, Some(ctx_picker));
    bind("picker_shell", kb("s", 0, 0, 0, 0), act_spawn_shell, Some(ctx_picker));

    // Archive context
    bind("archive_escape", kb("escape", 0, 0, 0, 0), act_search_clear, Some(ctx_archive));
    bind("archive_backspace", kb("backspace", 0, 0, 0, 0), act_search_erase, Some(ctx_archive));
    bind("archive_return", kb("return", 0, 0, 0, 0), act_archive_open_first, Some(ctx_archive));
    bind("archive_enter", kb("enter", 0, 0, 0, 0), act_archive_open_first, Some(ctx_archive));

    // Learn context
    bind("learn_return", kb("return", 0, 0, 0, 0), act_learn_next, Some(ctx_learn));
    bind("learn_course", kb("return", 1, 0, 0, 0), act_learn_course, Some(ctx_learn));
    bind("learn_enter", kb("enter", 0, 0, 0, 0), act_learn_next, Some(ctx_learn));
    bind("learn_right", kb("right", 0, 0, 0, 0), act_learn_forward, Some(ctx_learn));
    bind("learn_up", kb("up", 0, 0, 0, 0), act_learn_up, Some(ctx_learn));
    bind("learn_down", kb("down", 0, 0, 0, 0), act_learn_down, Some(ctx_learn));
    bind("learn_move_up", kb("up", 0, 1, 0, 0), act_learn_move_up, Some(ctx_learn));
    bind("learn_move_down", kb("down", 0, 1, 0, 0), act_learn_move_down, Some(ctx_learn));
    bind("learn_escape", kb("escape", 0, 0, 0, 0), act_learn_back, Some(ctx_learn));
    bind("learn_backspace", kb("backspace", 0, 0, 0, 0), act_learn_erase, Some(ctx_learn));

    // Terminal context
    bind("word_left", kb("left", 0, 0, 1, 0), act_word_left, Some(ctx_terminal));
    bind("word_right", kb("right", 0, 0, 1, 0), act_word_right, Some(ctx_terminal));
    bind("word_erase", kb("backspace", 0, 0, 1, 0), act_word_erase, Some(ctx_terminal));
    bind("word_delete", kb("delete", 0, 0, 1, 0), act_word_delete, Some(ctx_terminal));
    bind("line_start", kb("left", 1, 0, 0, 0), act_line_start, Some(ctx_terminal));
    bind("line_end", kb("right", 1, 0, 0, 0), act_line_end, Some(ctx_terminal));
    bind("line_erase", kb("backspace", 1, 0, 0, 0), act_line_erase, Some(ctx_terminal));
    bind("undo", kb("z", 1, 0, 0, 0), act_undo, Some(ctx_terminal));

    // Chat context
    bind("chat_send", kb("return", 0, 0, 0, 0), act_chat_send, Some(ctx_chat));
    bind("chat_send_enter", kb("enter", 0, 0, 0, 0), act_chat_send, Some(ctx_chat));
    bind("chat_newline", kb("return", 0, 1, 0, 0), act_chat_newline, Some(ctx_chat));
    bind("chat_complete", kb("tab", 0, 0, 0, 0), act_chat_complete, Some(ctx_chat));
    bind("chat_submit", kb("return", 1, 0, 0, 0), act_chat_submit, Some(ctx_chat));
    bind("chat_pick_model", kb("/", 1, 0, 0, 0), act_chat_pick_model, Some(ctx_chat));
    bind("chat_effort_next", kb("/", 1, 1, 0, 0), act_chat_effort_next, Some(ctx_chat));
    bind("chat_newline_opt", kb("return", 0, 0, 1, 0), act_chat_newline, Some(ctx_chat));
    bind("chat_interrupt", kb("escape", 0, 0, 0, 0), act_chat_interrupt, Some(ctx_chat));
    bind("chat_interrupt_ctrl", kb("c", 0, 0, 0, 1), act_chat_interrupt, Some(ctx_chat));
    bind("chat_interrupt_cmd", kb(".", 1, 0, 0, 0), act_chat_interrupt, Some(ctx_chat));
    bind("chat_left", kb("left", 0, 0, 0, 0), act_chat_left, Some(ctx_chat));
    bind("chat_right", kb("right", 0, 0, 0, 0), act_chat_right, Some(ctx_chat));
    bind("chat_up", kb("up", 0, 0, 0, 0), act_chat_up, Some(ctx_chat));
    bind("chat_down", kb("down", 0, 0, 0, 0), act_chat_down, Some(ctx_chat));
    bind("chat_ctrl_p", kb("p", 0, 0, 0, 1), act_chat_up, Some(ctx_chat));
    bind("chat_ctrl_n", kb("n", 0, 0, 0, 1), act_chat_down, Some(ctx_chat));
    bind("chat_word_left", kb("left", 0, 0, 1, 0), act_chat_word_left, Some(ctx_chat));
    bind("chat_word_right", kb("right", 0, 0, 1, 0), act_chat_word_right, Some(ctx_chat));
    bind("chat_line_start", kb("left", 1, 0, 0, 0), act_chat_line_start, Some(ctx_chat));
    bind("chat_line_end", kb("right", 1, 0, 0, 0), act_chat_line_end, Some(ctx_chat));
    bind("chat_ctrl_a", kb("a", 0, 0, 0, 1), act_chat_line_start, Some(ctx_chat));
    bind("chat_ctrl_e", kb("e", 0, 0, 0, 1), act_chat_line_end, Some(ctx_chat));
    bind("chat_doc_start", kb("up", 1, 0, 0, 0), act_chat_doc_start, Some(ctx_chat));
    bind("chat_doc_end", kb("down", 1, 0, 0, 0), act_chat_doc_end, Some(ctx_chat));
    bind("chat_sel_left", kb("left", 0, 1, 0, 0), act_chat_sel_left, Some(ctx_chat));
    bind("chat_sel_right", kb("right", 0, 1, 0, 0), act_chat_sel_right, Some(ctx_chat));
    bind("chat_sel_up", kb("up", 0, 1, 0, 0), act_chat_sel_up, Some(ctx_chat));
    bind("chat_sel_down", kb("down", 0, 1, 0, 0), act_chat_sel_down, Some(ctx_chat));
    bind("chat_sel_word_left", kb("left", 0, 1, 1, 0), act_chat_sel_word_left, Some(ctx_chat));
    bind("chat_sel_word_right", kb("right", 0, 1, 1, 0), act_chat_sel_word_right, Some(ctx_chat));
    bind("chat_sel_line_start", kb("left", 1, 1, 0, 0), act_chat_sel_line_start, Some(ctx_chat));
    bind("chat_sel_line_end", kb("right", 1, 1, 0, 0), act_chat_sel_line_end, Some(ctx_chat));
    bind("chat_backspace", kb("backspace", 0, 0, 0, 0), act_chat_backspace, Some(ctx_chat));
    bind("chat_delete", kb("delete", 0, 0, 0, 0), act_chat_delete, Some(ctx_chat));
    bind("chat_word_erase", kb("backspace", 0, 0, 1, 0), act_chat_word_erase, Some(ctx_chat));
    bind("chat_word_delete", kb("delete", 0, 0, 1, 0), act_chat_word_delete, Some(ctx_chat));
    bind("chat_line_erase", kb("backspace", 1, 0, 0, 0), act_chat_line_erase, Some(ctx_chat));

    // Browser context
    bind("web_url", kb("l", 1, 0, 0, 0), act_web_focus_url, Some(ctx_browser));
    bind("web_back", kb("[", 1, 0, 0, 0), act_web_back, Some(ctx_browser));
    bind("web_forward", kb("]", 1, 0, 0, 0), act_web_forward, Some(ctx_browser));
    bind("web_reload", kb("r", 1, 0, 0, 0), act_web_reload, Some(ctx_browser));
}
