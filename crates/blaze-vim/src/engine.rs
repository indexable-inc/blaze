//! Sans-IO Vim modal editing state machine ([`VimMachine`]).
//!
//! Operates on any [`TextBuffer`] and any [`TextObjectResolver`] with explicit allocator,
//! bounded undo/redo stacks, bounded counts, unnamed register + paste, Visual / VisualLine
//! modes, and `.` dot-repeat.

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard, replace_linear, swap_linear};

use crate::buffer::{
    MAX_INITIAL_EDIT_BYTES, TextBuffer, char_at, clamp_boundary, clamp_normal_cursor, classify,
    first_non_blank, line_bounds, line_column, motion_match_bracket, motion_paragraph,
    motion_word_backward, motion_word_end, motion_word_end_backward, motion_word_forward,
    move_vertical, next_char, normal_line_last_char, prev_char,
};
use crate::objects::{ObjectScope, TextObjectResolver};
use crate::{
    CursorShape, FindKind, KeyCode, KeyEvent, Mode, MotionKind, Operator, Span,
};

/// Options for [`VimMachine::new`] (rule `options-struct`, rule `bounded-progress`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VimOpts {
    pub initial_mode: Mode,
    pub max_undo: usize,
    pub max_count: usize,
}

impl Default for VimOpts {
    fn default() -> Self {
        Self { initial_mode: Mode::Normal, max_undo: 256, max_count: 10_000 }
    }
}

/// Yanked / deleted text stored in the unnamed Vim register (`"`).
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct Register {
    pub text: String,
    pub kind: MotionKind,
}

impl core::fmt::Debug for Register {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Register")
            .field("text", &self.text.as_str())
            .field("kind", &self.kind)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for Register {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.text.drop_with(alloc);
    }
}

impl Register {
    fn set(&mut self, text: &str, kind: MotionKind) using alloc: Alloc<'_> {
        self.text.clear();
        // An empty line is a pasteable linewise register, even at EOF.
        self.text.push_str(if kind == MotionKind::Linewise && text.is_empty() { "\n" } else { text });
        self.kind = kind;
    }
}

/// High-level outcome of feeding one [`KeyEvent`] into [`VimMachine::feed`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Outcome {
    /// Key was consumed by the Vim engine (buffer or cursor/mode may have changed).
    Handled { mutated: bool, yanked: bool },
    /// Key was NOT handled by Vim (e.g. `Enter`/`Tab`/navigation in Insert mode) so the host
    /// should apply its own behavior (submit command, trigger completion, etc.).
    PassThrough,
    /// User pressed `Enter` in Normal mode (host may submit line or move down).
    NormalEnter,
}

#[blaze::linear]
struct UndoSnap {
    text: String,
    cursor: usize,
}

impl<'a> DropWith<Alloc<'a>> for UndoSnap {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.text.drop_with(alloc);
    }
}

/// Bounded history. Evict the oldest snapshot in place, without shifting every
/// other entry on each edit after the stack fills.
struct History {
    slots: Vec<UndoSnap>,
    first: usize,
    len: usize,
}

impl History {
    fn new() -> Self {
        Self { slots: Vec::new(), first: 0, len: 0 }
    }

    fn last_index(&self) -> Option<usize> {
        self.first.checked_add(self.len.checked_sub(1)?)?.checked_rem(self.slots.len())
    }

    fn last(&self) -> Option<&UndoSnap> {
        self.slots.get(self.last_index()?)
    }

    fn pop(&mut self) -> Option<UndoSnap> {
        let i = self.last_index()?;
        let slot = self.slots.get_mut_at(i)?;
        self.len = self.len.checked_sub(1)?;
        Some(replace_linear(slot, UndoSnap { text: String::new(), cursor: 0 }))
    }

    fn clear(&mut self, alloc: Alloc<'_>) {
        while let Some(snap) = self.pop() {
            snap.drop_with(alloc);
        }
        self.first = 0;
    }

    fn save(&mut self, limit: usize, text: &str, cursor: usize) using alloc: Alloc<'_> {
        if limit == 0 {
            return;
        }
        if self.len == self.slots.len() && self.len < limit {
            // The ring cannot wrap before reaching the fixed limit.
            self.slots.reserve(1);
            self.slots.push(UndoSnap { text: String::from_str(text), cursor });
        } else {
            let Some(i) = self.first.checked_add(self.len)
                .and_then(|n| n.checked_rem(self.slots.len())) else { return };
            let Some(slot) = self.slots.get_mut_at(i) else { return };
            let next = UndoSnap { text: String::from_str(text), cursor };
            replace_linear(slot, next).drop_with(alloc);
        }
        if self.len == limit {
            self.first = if self.first < limit - 1 { self.first + 1 } else { 0 };
        } else if self.len < limit {
            self.len += 1;
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DotReplay {
    Idle,
    BeforeEdit,
    Checkpointed,
}

/// Pending multi-key Normal/Visual sequence.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Pending {
    None,
    /// Saw `g` (waiting for `g`, `e`, `E`, `u`, `U`, `~`).
    PrefixG { op: Option<Operator> },
    /// Saw an operator (`d`, `c`, `y`, `>`, `<`, `gu`, `gU`, `g~`) waiting for motion/object.
    Op(Operator, usize),
    /// Saw `i` or `a` after an operator (or in Visual mode) waiting for text-object key.
    Obj { op: Option<Operator>, scope: ObjectScope },
    /// Saw `r` waiting for replacement char.
    ReplaceChar,
    /// Saw `f`/`F`/`t`/`T` waiting for target char.
    Find { op: Option<Operator>, kind: FindKind },
}

/// Complete sans-IO Vim state machine.
pub struct VimMachine<'a> {
    storage: LinearGuard<VimStorage<'a>, for<'b> fn(VimStorage<'b>)>,
    opts: VimOpts,
    mode: Mode,
    cursor: usize,
    visual_anchor: Option<usize>,
    desired_col: Option<usize>,
    count_buf: usize,
    pending: Pending,
    last_find: Option<(FindKind, char)>,
    // Expected (cursor, buffer length) after the host applies an Insert key.
    expected_insert: Option<(usize, usize)>,
    is_recording: bool,
    replay: DotReplay,
}

struct VimStorage<'a> {
    alloc: Alloc<'a>,
    register: Register,
    undo_stack: History,
    redo_stack: History,
    /// Keys recorded during the current mutating command (including any Insert session).
    recording_keys: Vec<KeyEvent>,
    last_dot: Vec<KeyEvent>,
}

impl<'a> VimMachine<'a> {
    pub fn new(opts: VimOpts, alloc: Alloc<'a>) -> Self {
        fn release(#[blaze::consumes] storage: VimStorage<'_>) {
            storage.register.drop_with(storage.alloc);
            storage.undo_stack.slots.drop_with_alloc_elems(storage.alloc);
            storage.redo_stack.slots.drop_with_alloc_elems(storage.alloc);
            storage.recording_keys.drop_with(storage.alloc);
            storage.last_dot.drop_with(storage.alloc);
        }
        let release: for<'b> fn(VimStorage<'b>) = release;
        let storage = VimStorage {
            alloc,
            register: Register { text: String::new(), kind: MotionKind::Charwise },
            undo_stack: History::new(),
            redo_stack: History::new(),
            recording_keys: Vec::new(),
            last_dot: Vec::new(),
        };
        Self {
            storage: LinearGuard::new(storage, release),
            opts: VimOpts {
                initial_mode: opts.initial_mode,
                max_undo: opts.max_undo,
                max_count: opts.max_count.max(1),
            },
            mode: opts.initial_mode,
            cursor: 0,
            visual_anchor: match opts.initial_mode {
                Mode::Visual | Mode::VisualLine => Some(0),
                Mode::Normal | Mode::Insert => None,
            },
            desired_col: None,
            count_buf: 0,
            pending: Pending::None,
            last_find: None,
            expected_insert: None,
            is_recording: false,
            replay: DotReplay::Idle,
        }
    }

    #[inline]
    pub fn mode(&self) -> Mode {
        self.mode
    }

    #[inline]
    pub fn cursor(&self) -> usize {
        self.cursor
    }

    #[inline]
    pub fn register(&self) -> &Register {
        &self.storage.register
    }

    /// Recommended visual cursor geometry for the current mode and pending state.
    pub fn cursor_shape(&self) -> CursorShape {
        match self.mode {
            Mode::Insert => CursorShape::Beam,
            Mode::Normal => match self.pending {
                Pending::Op(_, _) | Pending::Obj { .. } | Pending::ReplaceChar | Pending::Find { .. } => {
                    CursorShape::Underline
                }
                Pending::None | Pending::PrefixG { .. } => CursorShape::Block,
            },
            Mode::Visual | Mode::VisualLine => CursorShape::Block,
        }
    }

    /// Format any pending count/operator keystrokes (e.g. `"2d"`, `"ci"`, `"f"`) for a status badge.
    pub fn format_pending(&self, out: &mut impl core::fmt::Write) -> core::fmt::Result {
        if self.count_buf > 0 && !matches!(self.pending, Pending::Op(_, _)) {
            write!(out, "{}", self.count_buf)?;
        }
        match self.pending {
            Pending::None => Ok(()),
            Pending::PrefixG { op: None } => out.write_str("g"),
            Pending::PrefixG { op: Some(op) } => {
                out.write_str(op.label())?;
                out.write_str("g")
            }
            Pending::Op(op, prefix) => {
                if prefix > 0 {
                    write!(out, "{prefix}")?;
                }
                out.write_str(op.label())?;
                if self.count_buf > 0 {
                    write!(out, "{}", self.count_buf)?;
                }
                Ok(())
            }
            Pending::Obj { op, scope } => {
                if let Some(op) = op {
                    out.write_str(op.label())?;
                }
                out.write_str(if scope == ObjectScope::Inner { "i" } else { "a" })
            }
            Pending::ReplaceChar => out.write_str("r"),
            Pending::Find { op, kind } => {
                if let Some(op) = op {
                    out.write_str(op.label())?;
                }
                out.write_str(match kind {
                    FindKind::Forward => "f",
                    FindKind::Backward => "F",
                    FindKind::TillForward => "t",
                    FindKind::TillBackward => "T",
                })
            }
        }
    }

    /// Active visual selection byte range `[start, end)` (inclusive of the character under cursor,
    /// or full line spans in `VisualLine`), if currently in a visual mode.
    pub fn visual_selection(&self, text: &str) -> Option<Span> {
        let anchor = self.visual_anchor?;
        if !matches!(self.mode, Mode::Visual | Mode::VisualLine) {
            return None;
        }
        let a = clamp_boundary(text, anchor);
        let c = clamp_boundary(text, self.cursor);
        let (lo, hi) = if a <= c { (a, c) } else { (c, a) };
        match self.mode {
            Mode::Visual => {
                let end = if hi < text.len() { next_char(text, hi) } else { hi };
                Some(Span::new(lo, end))
            }
            Mode::VisualLine => {
                let s = line_bounds(text, lo).start;
                let e = line_bounds(text, hi).end;
                Some(Span::new(s, e))
            }
            Mode::Normal | Mode::Insert => None,
        }
    }

    /// Synchronize cursor offset after an external host edit (paste, drop, completion, click).
    pub fn set_cursor(&mut self, text: &str, cursor: usize) {
        self.cursor = match self.mode {
            Mode::Insert => clamp_boundary(text, cursor),
            Mode::Normal | Mode::Visual | Mode::VisualLine => clamp_normal_cursor(text, cursor),
        };
        self.desired_col = None;
    }

    /// Switch mode explicitly (e.g. entering Insert on new prompt or Reset).
    pub fn set_mode(&mut self, text: &str, mode: Mode) {
        self.cancel_recording();
        self.mode = mode;
        self.pending = Pending::None;
        self.count_buf = 0;
        if matches!(mode, Mode::Visual | Mode::VisualLine) {
            self.visual_anchor = Some(clamp_normal_cursor(text, self.cursor));
        } else {
            self.visual_anchor = None;
        }
        self.set_cursor(text, self.cursor);
    }

    /// Reset transient state for a brand new prompt line (clears undo/redo & pending keys).
    pub fn reset_for_new_buffer(&mut self) {
        self.cursor = 0;
        self.set_mode("", self.opts.initial_mode);
        let alloc = self.storage.alloc;
        self.storage.undo_stack.clear(alloc);
        self.storage.redo_stack.clear(alloc);
    }

    /// Record an undo snapshot before an external host mutation (paste, drag-drop, completion,
    /// abbreviation expansion, kill-ring) so `u` and `Cmd+Z` undo it seamlessly.
    pub fn checkpoint_undo(&mut self, text: &str) {
        self.push_undo_raw(text);
    }

    fn push_undo_raw(&mut self, text: &str) {
        // The operator and all replayed insertion keys form one undo step.
        match self.replay {
            DotReplay::Idle => {}
            DotReplay::BeforeEdit => self.replay = DotReplay::Checkpointed,
            DotReplay::Checkpointed => return,
        }
        let alloc = self.storage.alloc;
        if self.storage.undo_stack.last().is_some_and(|last| {
            last.cursor == self.cursor && last.text.as_str() == text
        }) {
            self.storage.redo_stack.clear(alloc);
            return;
        }
        with alloc = self.storage.alloc {
            self.storage.undo_stack.save(self.opts.max_undo, text, self.cursor);
        }
        self.storage.redo_stack.clear(alloc);
    }

    /// Undo the last edit (`u` in Normal mode or `Cmd+Z` in any mode).
    pub fn undo<B: TextBuffer>(&mut self, buf: &mut B) -> bool {
        let Some(prev) = self.storage.undo_stack.pop() else {
            return false;
        };
        let alloc = self.storage.alloc;
        let prev = LinearGuard::new(prev, move |snap| snap.drop_with(alloc));
        with alloc = alloc {
            self.storage.redo_stack.save(self.opts.max_undo, buf.text(), self.cursor);
        }
        let old_len = buf.text().len();
        buf.replace_range(0, old_len, prev.text.as_str());
        self.restore_cursor(buf.text(), prev.cursor);
        true
    }

    /// Redo the last undone edit (`Ctrl+R` in Normal mode or `Cmd+Shift+Z` in any mode).
    pub fn redo<B: TextBuffer>(&mut self, buf: &mut B) -> bool {
        let Some(next) = self.storage.redo_stack.pop() else {
            return false;
        };
        let alloc = self.storage.alloc;
        let next = LinearGuard::new(next, move |snap| snap.drop_with(alloc));
        with alloc = alloc {
            self.storage.undo_stack.save(self.opts.max_undo, buf.text(), self.cursor);
        }
        let old_len = buf.text().len();
        buf.replace_range(0, old_len, next.text.as_str());
        self.restore_cursor(buf.text(), next.cursor);
        true
    }

    fn restore_cursor(&mut self, text: &str, cursor: usize) {
        self.cursor = cursor;
        let mode = match self.mode {
            Mode::Insert => Mode::Insert,
            Mode::Normal | Mode::Visual | Mode::VisualLine => Mode::Normal,
        };
        self.set_mode(text, mode);
    }

    fn begin_recording(&mut self, first: KeyEvent) {
        if self.replay != DotReplay::Idle {
            return;
        }
        self.storage.recording_keys.clear();
        with alloc = self.storage.alloc { self.storage.recording_keys.push(first); }
        self.is_recording = true;
    }

    fn push_recorded(&mut self, ev: KeyEvent) {
        if self.is_recording && self.replay == DotReplay::Idle {
            if self.storage.recording_keys.len() == 512 {
                // A truncated change can replay a deletion without the replacement.
                self.cancel_recording();
                self.storage.last_dot.clear();
                return;
            }
            with alloc = self.storage.alloc { self.storage.recording_keys.push(ev); }
        }
    }

    fn finish_recording(&mut self) {
        if self.is_recording && self.replay == DotReplay::Idle && !self.storage.recording_keys.is_empty() {
            let storage = &mut *self.storage;
            swap_linear(&mut storage.last_dot, &mut storage.recording_keys);
        }
        self.is_recording = false;
        self.storage.recording_keys.clear();
    }

    fn cancel_recording(&mut self) {
        self.expected_insert = None;
        self.is_recording = false;
        self.storage.recording_keys.clear();
    }

    fn start_operator(&mut self, op: Operator) {
        self.pending = Pending::Op(op, self.count_buf);
        self.count_buf = 0;
    }

    fn take_count(&mut self) -> usize {
        let c = if self.count_buf == 0 { 1 } else { self.count_buf };
        self.count_buf = 0;
        c
    }

    fn push_count_digit(&mut self, ch: char) -> bool {
        let Ok(byte) = u8::try_from(ch) else { return false };
        if !byte.is_ascii_digit() || (byte == b'0' && self.count_buf == 0) {
            return false;
        }
        let digit = usize::from(byte.abs_diff(b'0'));
        let next = self.count_buf.saturating_mul(10).saturating_add(digit);
        self.count_buf = next.min(self.opts.max_count);
        true
    }

    /// Feed one normalized [`KeyEvent`] into the Vim state machine.
    pub fn feed<B: TextBuffer, O: TextObjectResolver>(
        &mut self,
        key: KeyEvent,
        buf: &mut B,
        objects: &O,
    ) -> Outcome {
        // A host edit can leave a Normal cursor at EOF or on a line separator.
        self.cursor = match self.mode {
            Mode::Normal => clamp_normal_cursor(buf.text(), self.cursor),
            Mode::Insert | Mode::Visual | Mode::VisualLine => clamp_boundary(buf.text(), self.cursor),
        };
        if self.mode == Mode::Insert {
            if let Some(expected) = self.expected_insert.take() {
                // Shell completions and host-only typing can bypass feed(). Replaying
                // just the recorded deletion would destroy the next selection.
                if expected != (self.cursor, buf.text().len()) {
                    self.cancel_recording();
                    self.storage.last_dot.clear();
                }
            }
            return self.feed_insert(key, buf);
        }
        let key = if key.mods.ctrl && !key.mods.alt && key.code == KeyCode::Char('[') {
            KeyEvent::key(KeyCode::Escape)
        } else {
            key
        };
        let redo = self.mode == Mode::Normal && self.pending == Pending::None
            && key.code == KeyCode::Char('r');
        if key.mods.alt || (key.mods.ctrl && !redo) {
            self.pending = Pending::None;
            self.count_buf = 0;
            self.cancel_recording();
            return Outcome::PassThrough;
        }
        let outcome = match self.mode {
            Mode::Insert => return self.feed_insert(key, buf),
            Mode::Normal => self.feed_normal(key, buf, objects),
            Mode::Visual | Mode::VisualLine => self.feed_visual(key, buf, objects),
        };
        if self.mode == Mode::Insert && self.is_recording {
            self.expected_insert = Some((self.cursor, buf.text().len()));
        }
        outcome
    }

    // =========================================================================
    // Insert Mode
    // =========================================================================

    fn feed_insert<B: TextBuffer>(&mut self, key: KeyEvent, buf: &mut B) -> Outcome {
        if !key.mods.alt && (key.code == KeyCode::Escape || (key.mods.ctrl && key.code == KeyCode::Char('['))) {
            if self.is_recording {
                self.push_recorded(key);
                self.finish_recording();
            }
            self.mode = Mode::Normal;
            // Standard Vim: leaving Insert steps back one char unless at column 0.
            let lb = line_bounds(buf.text(), self.cursor);
            if self.cursor > lb.start {
                self.cursor = prev_char(buf.text(), self.cursor);
            }
            self.cursor = clamp_normal_cursor(buf.text(), self.cursor);
            return Outcome::Handled { mutated: false, yanked: false };
        }

        // During `.` dot-replay, replay typed insert characters directly into `buf`.
        if self.replay != DotReplay::Idle {
            match key.code {
                KeyCode::Char(ch) if !key.mods.ctrl && !key.mods.alt => {
                    let mut tmp = [0u8; 4];
                    let s = ch.encode_utf8(&mut tmp);
                    self.push_undo_raw(buf.text());
                    buf.replace_range(self.cursor, self.cursor, s);
                    self.cursor = next_char(buf.text(), self.cursor);
                    return Outcome::Handled { mutated: true, yanked: false };
                }
                KeyCode::Backspace => {
                    if self.cursor == 0 {
                        return Outcome::Handled { mutated: false, yanked: false };
                    }
                    self.push_undo_raw(buf.text());
                    let p = prev_char(buf.text(), self.cursor);
                    buf.replace_range(p, self.cursor, "");
                    self.cursor = p;
                    return Outcome::Handled { mutated: true, yanked: false };
                }
                KeyCode::Char(_) | KeyCode::Escape | KeyCode::Enter | KeyCode::Delete | KeyCode::Left
                | KeyCode::Right | KeyCode::Up | KeyCode::Down | KeyCode::Home
                | KeyCode::End | KeyCode::Tab => {
                    return Outcome::Handled { mutated: false, yanked: false };
                }
            }
        }

        // Record insert-mode character/backspace edits for `.` dot-repeat while letting
        // the host handle full shell insert ergonomics (abbreviations, history, completion).
        if self.is_recording {
            let len = buf.text().len();
            self.expected_insert = match key.code {
                KeyCode::Char(ch) if !key.mods.ctrl && !key.mods.alt => {
                    self.cursor.checked_add(ch.len_utf8()).zip(len.checked_add(ch.len_utf8()))
                }
                KeyCode::Backspace if !key.mods.ctrl && !key.mods.alt => {
                    // A no-op here could delete real text when repeated elsewhere.
                    if self.cursor == 0 {
                        self.expected_insert = Some((0, len));
                        return Outcome::PassThrough;
                    }
                    let prev = prev_char(buf.text(), self.cursor);
                    len.checked_sub(self.cursor.abs_diff(prev)).map(|n| (prev, n))
                }
                KeyCode::Char(_) | KeyCode::Escape | KeyCode::Enter | KeyCode::Delete
                | KeyCode::Backspace | KeyCode::Left | KeyCode::Right | KeyCode::Up
                | KeyCode::Down | KeyCode::Home | KeyCode::End | KeyCode::Tab => None,
            };
            if self.expected_insert.is_some() {
                self.push_recorded(key);
            } else {
                self.cancel_recording();
                self.storage.last_dot.clear();
            }
        }
        Outcome::PassThrough
    }

    // =========================================================================
    // Normal Mode
    // =========================================================================

    fn feed_normal<B: TextBuffer, O: TextObjectResolver>(
        &mut self,
        key: KeyEvent,
        buf: &mut B,
        objects: &O,
    ) -> Outcome {
        if key.code == KeyCode::Escape {
            self.pending = Pending::None;
            self.count_buf = 0;
            self.cancel_recording();
            return Outcome::Handled { mutated: false, yanked: false };
        }

        // 1. Complete pending `r<ch>` single-char replacement.
        if self.pending == Pending::ReplaceChar {
            self.pending = Pending::None;
            let count = self.take_count();
            if let (KeyCode::Char(ch), false, false) = (key.code, key.mods.ctrl, key.mods.alt) {
                self.push_recorded(key);
                let text = buf.text();
                let lb = line_bounds(text, self.cursor);
                if self.cursor < lb.end {
                    let mut end = self.cursor;
                    let mut chars_replaced = 0usize;
                    while chars_replaced < count && end < lb.end {
                        end = next_char(text, end);
                        chars_replaced += 1;
                    }
                    let bytes = chars_replaced.saturating_mul(ch.len_utf8());
                    let retained = text.len().abs_diff(self.cursor.abs_diff(end));
                    if chars_replaced == count && isize::try_from(retained.saturating_add(bytes)).is_ok() {
                        self.push_undo_raw(text);
                        let alloc = self.storage.alloc;
                        with alloc = alloc {
                            let mut rep = LinearGuard::new(
                                String::with_capacity(bytes.min(MAX_INITIAL_EDIT_BYTES)),
                                move |s| s.drop_with(alloc),
                            );
                            for _ in 0..chars_replaced {
                                rep.push(ch);
                            }
                            buf.replace_range(self.cursor, end, rep.as_str());
                            let last = prev_char(buf.text(), self.cursor.checked_add(rep.len()).unwrap_or(buf.text().len()));
                            self.cursor = clamp_normal_cursor(buf.text(), last);
                        }
                        self.finish_recording();
                        return Outcome::Handled { mutated: true, yanked: false };
                    }
                }
            }
            self.cancel_recording();
            return Outcome::Handled { mutated: false, yanked: false };
        }

        // 2. Complete pending `f`/`F`/`t`/`T` character search.
        if let Pending::Find { op, kind } = self.pending {
            self.pending = Pending::None;
            let count = self.take_count();
            if let (KeyCode::Char(target), false, false) = (key.code, key.mods.ctrl, key.mods.alt) {
                self.last_find = Some((kind, target));
                if let Some(op) = op {
                    self.push_recorded(key);
                    return self.apply_find_operator(op, kind, target, count, buf);
                }
                if let Some(dest) = find_char_on_line(buf.text(), self.cursor, kind, target, count)
                {
                    self.cursor = dest;
                    self.desired_col = None;
                }
            } else {
                self.cancel_recording();
            }
            return Outcome::Handled { mutated: false, yanked: false };
        }

        // 3. Complete pending text object (`i<obj>` / `a<obj>`).
        if let Pending::Obj { op, scope } = self.pending {
            self.pending = Pending::None;
            let count = self.take_count();
            if let (KeyCode::Char(obj_key), false, false) = (key.code, key.mods.ctrl, key.mods.alt) {
                if let Some(op) = op {
                    self.push_recorded(key);
                    if let Some((span, kind)) =
                        objects.resolve(buf.text(), self.cursor, scope, obj_key, count)
                    {
                        return self.apply_operator(op, span, kind, buf);
                    }
                }
            }
            self.cancel_recording();
            return Outcome::Handled { mutated: false, yanked: false };
        }

        // 4. Complete pending `g` prefix (`gg`, `ge`, `gE`, `gu`, `gU`, `g~`).
        if let Pending::PrefixG { op } = self.pending {
            self.pending = Pending::None;
            if let (KeyCode::Char(ch), false) = (key.code, key.mods.ctrl) {
                match ch {
                    'g' => {
                        let count = self.take_count();
                        let dest = if count <= 1 {
                            first_non_blank(buf.text(), 0)
                        } else {
                            goto_line(buf.text(), count)
                        };
                        if let Some(op) = op {
                            self.push_recorded(key);
                            let span = linewise_span(buf.text(), self.cursor, dest);
                            return self.apply_operator(op, span, MotionKind::Linewise, buf);
                        }
                        self.cursor = dest;
                        self.desired_col = None;
                        return Outcome::Handled { mutated: false, yanked: false };
                    }
                    'e' | 'E' => {
                        let count = self.take_count();
                        let big = ch == 'E';
                        let dest = repeat_motion(
                            buf.text(), self.cursor, count, big, motion_word_end_backward,
                        );
                        if let Some(op) = op {
                            self.push_recorded(key);
                            let end = next_char(buf.text(), self.cursor).min(buf.text().len());
                            return self.apply_operator(
                                op,
                                Span::new(dest, end),
                                MotionKind::Charwise,
                                buf,
                            );
                        }
                        self.cursor = clamp_normal_cursor(buf.text(), dest);
                        self.desired_col = None;
                        return Outcome::Handled { mutated: false, yanked: false };
                    }
                    'u' if op.is_none() => {
                        self.begin_recording_with_count(KeyEvent::char('g'));
                        self.push_recorded(key);
                        self.start_operator(Operator::Lowercase);
                        return Outcome::Handled { mutated: false, yanked: false };
                    }
                    'U' if op.is_none() => {
                        self.begin_recording_with_count(KeyEvent::char('g'));
                        self.push_recorded(key);
                        self.start_operator(Operator::Uppercase);
                        return Outcome::Handled { mutated: false, yanked: false };
                    }
                    '~' if op.is_none() => {
                        self.begin_recording_with_count(KeyEvent::char('g'));
                        self.push_recorded(key);
                        self.start_operator(Operator::ToggleCase);
                        return Outcome::Handled { mutated: false, yanked: false };
                    }
                    _ => {}
                }
            }
            self.count_buf = 0;
            self.cancel_recording();
            return Outcome::Handled { mutated: false, yanked: false };
        }

        // 5. Operator-pending state (`d`, `c`, `y`, `>`, `<`, `gu`, `gU`, `g~`).
        if let Pending::Op(op, prefix) = self.pending {
            if let (KeyCode::Char(ch), false) = (key.code, key.mods.ctrl) {
                // Count digits after operator (`d2w`, `c3l`).
                if self.push_count_digit(ch) {
                    self.push_recorded(key);
                    return Outcome::Handled { mutated: false, yanked: false };
                }
                // Counts on opposite sides of the operator multiply (2d3w = d6w).
                if prefix > 0 {
                    self.count_buf = prefix.saturating_mul(self.count_buf.max(1)).min(self.opts.max_count);
                }
                // Text object prefix (`diw`, `ca"`, `di|`).
                if ch == 'i' || ch == 'a' {
                    self.push_recorded(key);
                    self.pending = Pending::Obj {
                        op: Some(op),
                        scope: if ch == 'i' { ObjectScope::Inner } else { ObjectScope::Around },
                    };
                    return Outcome::Handled { mutated: false, yanked: false };
                }
                // Doubled linewise operators (`dd`, `cc`, `yy`, `>>`, `<<`, `guu`, `gUU`).
                let is_doubled = matches!(
                    (op, ch),
                    (Operator::Delete, 'd')
                        | (Operator::Change, 'c')
                        | (Operator::Yank, 'y')
                        | (Operator::Indent, '>')
                        | (Operator::Dedent, '<')
                        | (Operator::Lowercase, 'u')
                        | (Operator::Uppercase, 'U')
                        | (Operator::ToggleCase, '~')
                );
                if is_doubled {
                    self.pending = Pending::None;
                    self.push_recorded(key);
                    let count = self.take_count();
                    let span = multi_line_span(buf.text(), self.cursor, count);
                    return self.apply_operator(op, span, MotionKind::Linewise, buf);
                }
                if ch == 'g' {
                    self.push_recorded(key);
                    self.pending = Pending::PrefixG { op: Some(op) };
                    return Outcome::Handled { mutated: false, yanked: false };
                }
                if let Some(fk) = find_kind_for(ch) {
                    self.push_recorded(key);
                    self.pending = Pending::Find { op: Some(op), kind: fk };
                    return Outcome::Handled { mutated: false, yanked: false };
                }
                // Resolve standard motion for this operator.
                self.pending = Pending::None;
                if let Some((span, kind)) = self.resolve_operator_motion(buf.text(), op, ch) {
                    self.count_buf = 0;
                    self.push_recorded(key);
                    return self.apply_operator(op, span, kind, buf);
                }
            }
            self.pending = Pending::None;
            self.count_buf = 0;
            self.cancel_recording();
            return Outcome::Handled { mutated: false, yanked: false };
        }

        // 6. Fresh Normal-mode keystroke.
        if key.mods.ctrl {
            let count = self.take_count().min(self.storage.redo_stack.len);
            for _ in 0..count {
                self.redo(buf);
            }
            return Outcome::Handled { mutated: count != 0, yanked: false };
        }

        match key.code {
            KeyCode::Enter => {
                self.count_buf = 0;
                Outcome::NormalEnter
            }
            KeyCode::Left => {
                let count = self.take_count();
                self.move_horiz(buf.text(), signed_count(count).saturating_neg());
                Outcome::Handled { mutated: false, yanked: false }
            }
            KeyCode::Right => {
                let count = self.take_count();
                self.move_horiz(buf.text(), signed_count(count));
                Outcome::Handled { mutated: false, yanked: false }
            }
            KeyCode::Up => {
                let count = self.take_count();
                self.move_vert(buf.text(), signed_count(count).saturating_neg());
                Outcome::Handled { mutated: false, yanked: false }
            }
            KeyCode::Down => {
                let count = self.take_count();
                self.move_vert(buf.text(), signed_count(count));
                Outcome::Handled { mutated: false, yanked: false }
            }
            KeyCode::Home => {
                self.count_buf = 0;
                self.cursor = line_bounds(buf.text(), self.cursor).start;
                self.desired_col = None;
                Outcome::Handled { mutated: false, yanked: false }
            }
            KeyCode::End => {
                self.count_buf = 0;
                self.cursor = normal_line_last_char(buf.text(), self.cursor);
                self.desired_col = None;
                Outcome::Handled { mutated: false, yanked: false }
            }
            KeyCode::Backspace => {
                let count = self.take_count();
                for _ in 0..count.min(self.cursor) {
                    self.cursor = prev_char(buf.text(), self.cursor);
                }
                self.cursor = clamp_normal_cursor(buf.text(), self.cursor);
                self.desired_col = None;
                Outcome::Handled { mutated: false, yanked: false }
            }
            KeyCode::Delete => {
                self.begin_recording_with_count(KeyEvent::char('x'));
                let count = self.take_count();
                return self.delete_chars_under_cursor(buf, count, false);
            }
            KeyCode::Char(ch) => self.feed_normal_char(ch, key, buf, objects),
            KeyCode::Tab | KeyCode::Escape => Outcome::Handled { mutated: false, yanked: false },
        }
    }

    fn feed_normal_char<B: TextBuffer, O: TextObjectResolver>(
        &mut self,
        ch: char,
        key: KeyEvent,
        buf: &mut B,
        objects: &O,
    ) -> Outcome {
        // Count digits (`1..=9`, or `0` when count already started).
        if self.push_count_digit(ch) {
            return Outcome::Handled { mutated: false, yanked: false };
        }
        if let Some(kind) = find_kind_for(ch) {
            self.pending = Pending::Find { op: None, kind };
            return Outcome::Handled { mutated: false, yanked: false };
        }

        match ch {
            // --- Basic & word motions ---
            'h' => {
                let n = self.take_count();
                self.move_horiz(buf.text(), signed_count(n).saturating_neg());
                Outcome::Handled { mutated: false, yanked: false }
            }
            'l' | ' ' => {
                let n = self.take_count();
                self.move_horiz(buf.text(), signed_count(n));
                Outcome::Handled { mutated: false, yanked: false }
            }
            'j' => {
                let n = self.take_count();
                self.move_vert(buf.text(), signed_count(n));
                Outcome::Handled { mutated: false, yanked: false }
            }
            'k' => {
                let n = self.take_count();
                self.move_vert(buf.text(), signed_count(n).saturating_neg());
                Outcome::Handled { mutated: false, yanked: false }
            }
            '0' => {
                self.count_buf = 0;
                self.cursor = line_bounds(buf.text(), self.cursor).start;
                self.desired_col = None;
                Outcome::Handled { mutated: false, yanked: false }
            }
            '^' | '_' => {
                self.count_buf = 0;
                self.cursor = first_non_blank(buf.text(), self.cursor);
                self.desired_col = None;
                Outcome::Handled { mutated: false, yanked: false }
            }
            '$' => {
                self.count_buf = 0;
                self.cursor = normal_line_last_char(buf.text(), self.cursor);
                self.desired_col = None;
                Outcome::Handled { mutated: false, yanked: false }
            }
            'w' | 'W' => {
                let n = self.take_count();
                let big = ch == 'W';
                self.cursor = repeat_motion(buf.text(), self.cursor, n, big, motion_word_forward);
                self.cursor = clamp_normal_cursor(buf.text(), self.cursor);
                self.desired_col = None;
                Outcome::Handled { mutated: false, yanked: false }
            }
            'b' | 'B' => {
                let n = self.take_count();
                let big = ch == 'B';
                self.cursor = repeat_motion(buf.text(), self.cursor, n, big, motion_word_backward);
                self.cursor = clamp_normal_cursor(buf.text(), self.cursor);
                self.desired_col = None;
                Outcome::Handled { mutated: false, yanked: false }
            }
            'e' | 'E' => {
                let n = self.take_count();
                let big = ch == 'E';
                self.cursor = repeat_motion(buf.text(), self.cursor, n, big, motion_word_end);
                self.cursor = clamp_normal_cursor(buf.text(), self.cursor);
                self.desired_col = None;
                Outcome::Handled { mutated: false, yanked: false }
            }
            '%' => {
                self.count_buf = 0;
                if let Some(dest) = motion_match_bracket(buf.text(), self.cursor) {
                    self.cursor = dest;
                    self.desired_col = None;
                }
                Outcome::Handled { mutated: false, yanked: false }
            }
            '{' | '}' => {
                let n = self.take_count();
                let fwd = ch == '}';
                self.cursor = repeat_motion(buf.text(), self.cursor, n, fwd, motion_paragraph);
                self.cursor = clamp_normal_cursor(buf.text(), self.cursor);
                self.desired_col = None;
                Outcome::Handled { mutated: false, yanked: false }
            }
            'G' => {
                let c = self.count_buf;
                self.count_buf = 0;
                self.cursor = if c == 0 {
                    let last_lb = line_bounds(buf.text(), buf.text().len());
                    first_non_blank(buf.text(), last_lb.start)
                } else {
                    goto_line(buf.text(), c)
                };
                self.desired_col = None;
                Outcome::Handled { mutated: false, yanked: false }
            }
            'g' => {
                self.pending = Pending::PrefixG { op: None };
                Outcome::Handled { mutated: false, yanked: false }
            }
            ';' | ',' => {
                let n = self.take_count();
                if let Some((kind, target)) = self.last_find {
                    let eff = if ch == ',' { kind.invert() } else { kind };
                    let anchor = repeat_find_anchor(buf.text(), self.cursor, eff);
                    if let Some(dest) = find_char_on_line(buf.text(), anchor, eff, target, n) {
                        self.cursor = dest;
                        self.desired_col = None;
                    }
                }
                Outcome::Handled { mutated: false, yanked: false }
            }

            // --- Insert mode entry ---
            'i' => {
                self.count_buf = 0;
                self.begin_recording(key);
                self.mode = Mode::Insert;
                Outcome::Handled { mutated: false, yanked: false }
            }
            'I' => {
                self.count_buf = 0;
                self.begin_recording(key);
                self.cursor = first_non_blank(buf.text(), self.cursor);
                self.mode = Mode::Insert;
                Outcome::Handled { mutated: false, yanked: false }
            }
            'a' => {
                self.count_buf = 0;
                self.begin_recording(key);
                let lb = line_bounds(buf.text(), self.cursor);
                if self.cursor < lb.end {
                    self.cursor = next_char(buf.text(), self.cursor);
                }
                self.mode = Mode::Insert;
                Outcome::Handled { mutated: false, yanked: false }
            }
            'A' => {
                self.count_buf = 0;
                self.begin_recording(key);
                self.cursor = line_bounds(buf.text(), self.cursor).end;
                self.mode = Mode::Insert;
                Outcome::Handled { mutated: false, yanked: false }
            }
            'o' => {
                self.count_buf = 0;
                self.begin_recording(key);
                self.push_undo_raw(buf.text());
                let end = line_bounds(buf.text(), self.cursor).end;
                buf.replace_range(end, end, "\n");
                self.cursor = next_char(buf.text(), end);
                self.mode = Mode::Insert;
                Outcome::Handled { mutated: true, yanked: false }
            }
            'O' => {
                self.count_buf = 0;
                self.begin_recording(key);
                self.push_undo_raw(buf.text());
                let start = line_bounds(buf.text(), self.cursor).start;
                buf.replace_range(start, start, "\n");
                self.cursor = start;
                self.mode = Mode::Insert;
                Outcome::Handled { mutated: true, yanked: false }
            }

            // --- Operators ---
            'd' => {
                self.begin_recording_with_count(key);
                self.start_operator(Operator::Delete);
                Outcome::Handled { mutated: false, yanked: false }
            }
            'c' => {
                self.begin_recording_with_count(key);
                self.start_operator(Operator::Change);
                Outcome::Handled { mutated: false, yanked: false }
            }
            'y' => {
                self.start_operator(Operator::Yank);
                Outcome::Handled { mutated: false, yanked: false }
            }
            '>' => {
                self.begin_recording_with_count(key);
                self.start_operator(Operator::Indent);
                Outcome::Handled { mutated: false, yanked: false }
            }
            '<' => {
                self.begin_recording_with_count(key);
                self.start_operator(Operator::Dedent);
                Outcome::Handled { mutated: false, yanked: false }
            }

            // --- Shorthand edits ---
            'x' => {
                self.begin_recording_with_count(key);
                let n = self.take_count();
                self.delete_chars_under_cursor(buf, n, false)
            }
            'X' => {
                self.begin_recording_with_count(key);
                let n = self.take_count();
                self.delete_chars_under_cursor(buf, n, true)
            }
            's' => {
                self.begin_recording_with_count(key);
                let n = self.take_count();
                let end = horizontal_end(buf.text(), self.cursor, n, false);
                self.apply_operator(Operator::Change, Span::new(self.cursor, end), MotionKind::Charwise, buf)
            }
            'S' => {
                self.begin_recording_with_count(key);
                let n = self.take_count();
                let span = multi_line_span(buf.text(), self.cursor, n);
                self.apply_operator(Operator::Change, span, MotionKind::Linewise, buf)
            }
            'D' => {
                self.begin_recording_with_count(key);
                self.count_buf = 0;
                let end = line_bounds(buf.text(), self.cursor).end;
                self.apply_operator(Operator::Delete, Span::new(self.cursor, end), MotionKind::Charwise, buf)
            }
            'C' => {
                self.begin_recording_with_count(key);
                self.count_buf = 0;
                let end = line_bounds(buf.text(), self.cursor).end;
                self.apply_operator(Operator::Change, Span::new(self.cursor, end), MotionKind::Charwise, buf)
            }
            'Y' => {
                let n = self.take_count();
                let span = multi_line_span(buf.text(), self.cursor, n);
                self.apply_operator(Operator::Yank, span, MotionKind::Linewise, buf)
            }
            'r' => {
                self.begin_recording_with_count(key);
                self.pending = Pending::ReplaceChar;
                Outcome::Handled { mutated: false, yanked: false }
            }
            '~' => {
                self.begin_recording_with_count(key);
                let n = self.take_count();
                let end = horizontal_end(buf.text(), self.cursor, n, false);
                let suffix_len = buf.text().len().abs_diff(end);
                let out = self.apply_operator(
                    Operator::ToggleCase,
                    Span::new(self.cursor, end),
                    MotionKind::Charwise,
                    buf,
                );
                self.cursor = clamp_normal_cursor(buf.text(), buf.text().len().saturating_sub(suffix_len));
                out
            }
            'J' => {
                self.begin_recording_with_count(key);
                // The count includes the current line. Plain J and 2J both join two lines.
                let joins = self.take_count().saturating_sub(1).max(1);
                let text = buf.text();
                let first = line_bounds(text, self.cursor);
                if first.end == text.len() {
                    self.cancel_recording();
                    return Outcome::Handled { mutated: false, yanked: false };
                }
                // Join in one edit so each line and the unchanged tail are copied once.
                self.push_undo_raw(text);
                let alloc = self.storage.alloc;
                with alloc = alloc {
                    let mut joined = LinearGuard::new(String::new(), move |s| s.drop_with(alloc));
                    let mut end = first.end;
                    let mut cursor = end;
                    for _ in 0..joins {
                        if end == text.len() {
                            break;
                        }
                        let next = line_bounds(text, next_char(text, end));
                        let Some(pos) = first.end.checked_add(joined.len()) else {
                            self.cancel_recording();
                            return Outcome::Handled { mutated: false, yanked: false };
                        };
                        cursor = pos;
                        if cursor > first.start {
                            joined.push(' ');
                        }
                        let Some(line) = text.get(first_non_blank(text, next.start)..next.end) else {
                            self.cancel_recording();
                            return Outcome::Handled { mutated: false, yanked: false };
                        };
                        joined.push_str(line);
                        end = next.end;
                    }
                    buf.replace_range(first.end, end, joined.as_str());
                    self.cursor = clamp_normal_cursor(buf.text(), cursor);
                }
                self.finish_recording();
                Outcome::Handled { mutated: true, yanked: false }
            }

            // --- Visual modes ---
            'v' => {
                self.count_buf = 0;
                self.mode = Mode::Visual;
                self.visual_anchor = Some(self.cursor);
                Outcome::Handled { mutated: false, yanked: false }
            }
            'V' => {
                self.count_buf = 0;
                self.mode = Mode::VisualLine;
                self.visual_anchor = Some(self.cursor);
                Outcome::Handled { mutated: false, yanked: false }
            }

            // --- Paste ---
            'p' | 'P' => {
                self.begin_recording_with_count(key);
                let n = self.take_count();
                let out = self.paste_register(buf, ch == 'p', n);
                self.finish_recording();
                out
            }

            // --- Undo & Dot Repeat ---
            'u' => {
                let n = self.take_count().min(self.storage.undo_stack.len);
                for _ in 0..n {
                    self.undo(buf);
                }
                Outcome::Handled { mutated: n != 0, yanked: false }
            }
            '.' => {
                self.count_buf = 0;
                self.replay_dot(buf, objects)
            }

            _ => {
                self.count_buf = 0;
                Outcome::Handled { mutated: false, yanked: false }
            }
        }
    }

    fn begin_recording_with_count(&mut self, op_key: KeyEvent) {
        if self.replay != DotReplay::Idle {
            return;
        }
        self.storage.recording_keys.clear();
        if self.count_buf > 0 {
            let mut n = self.count_buf;
            let mut digits = [0u8; 20];
            for digit in &mut digits {
                let Some(&ch) = b"0123456789".get(n % 10) else { return };
                *digit = ch;
                n /= 10;
                if n == 0 {
                    break;
                }
            }
            for &digit in digits.iter().rev().skip_while(|&&ch| ch == 0) {
                with alloc = self.storage.alloc {
                    self.storage.recording_keys.push(KeyEvent::char(char::from(digit)));
                }
            }
        }
        with alloc = self.storage.alloc { self.storage.recording_keys.push(op_key); }
        self.is_recording = true;
    }

    fn replay_dot<B: TextBuffer, O: TextObjectResolver>(
        &mut self,
        buf: &mut B,
        objects: &O,
    ) -> Outcome {
        if self.replay != DotReplay::Idle || self.storage.last_dot.is_empty() {
            return Outcome::Handled { mutated: false, yanked: false };
        }
        self.replay = DotReplay::BeforeEdit;
        let mut any_mut = false;
        let mut any_yank = false;
        for i in 0..self.storage.last_dot.len() {
            let Some(&k) = self.storage.last_dot.get(i) else { break };
            if let Outcome::Handled { mutated, yanked } = self.feed(k, buf, objects) {
                any_mut |= mutated;
                any_yank |= yanked;
            }
            // A failed change motion must never dispatch its insert text as Normal commands.
            if self.mode == Mode::Normal && self.pending == Pending::None && self.count_buf == 0 {
                break;
            }
        }
        self.replay = DotReplay::Idle;
        Outcome::Handled { mutated: any_mut, yanked: any_yank }
    }

    // =========================================================================
    // Visual / VisualLine Mode
    // =========================================================================

    fn feed_visual<B: TextBuffer, O: TextObjectResolver>(
        &mut self,
        key: KeyEvent,
        buf: &mut B,
        objects: &O,
    ) -> Outcome {
        if key.code == KeyCode::Escape {
            self.mode = Mode::Normal;
            self.visual_anchor = None;
            self.pending = Pending::None;
            self.count_buf = 0;
            self.cursor = clamp_normal_cursor(buf.text(), self.cursor);
            return Outcome::Handled { mutated: false, yanked: false };
        }

        // Complete pending text object in Visual mode (`viw`, `va"`, `vi|`).
        if let Pending::Obj { scope, .. } = self.pending {
            self.pending = Pending::None;
            let count = self.take_count();
            if let KeyCode::Char(obj_key) = key.code {
                if let Some((span, kind)) = objects.resolve(buf.text(), self.cursor, scope, obj_key, count) {
                    if !span.is_empty() && buf.text().get(span.start..span.end).is_some() {
                        self.mode = match kind {
                            MotionKind::Charwise => Mode::Visual,
                            MotionKind::Linewise => Mode::VisualLine,
                        };
                        self.desired_col = None;
                        self.visual_anchor = Some(span.start);
                        self.cursor = prev_char(buf.text(), span.end);
                    }
                }
            }
            return Outcome::Handled { mutated: false, yanked: false };
        }

        if let Pending::Find { kind, .. } = self.pending {
            self.pending = Pending::None;
            let count = self.take_count();
            if let KeyCode::Char(target) = key.code {
                self.last_find = Some((kind, target));
                if let Some(dest) = find_char_on_line(buf.text(), self.cursor, kind, target, count)
                {
                    self.cursor = dest;
                }
            }
            return Outcome::Handled { mutated: false, yanked: false };
        }

        if let Pending::PrefixG { .. } = self.pending {
            self.pending = Pending::None;
            if let KeyCode::Char('g') = key.code {
                let count = self.take_count();
                self.cursor = if count <= 1 {
                    first_non_blank(buf.text(), 0)
                } else {
                    goto_line(buf.text(), count)
                };
            }
            return Outcome::Handled { mutated: false, yanked: false };
        }

        let KeyCode::Char(ch) = key.code else {
            let delta = signed_count(self.take_count());
            match key.code {
                KeyCode::Left => self.move_horiz(buf.text(), delta.saturating_neg()),
                KeyCode::Right => self.move_horiz(buf.text(), delta),
                KeyCode::Up => self.move_vert(buf.text(), delta.saturating_neg()),
                KeyCode::Down => self.move_vert(buf.text(), delta),
                KeyCode::Char(_) | KeyCode::Escape | KeyCode::Enter | KeyCode::Backspace
                | KeyCode::Delete | KeyCode::Home | KeyCode::End | KeyCode::Tab => {}
            }
            return Outcome::Handled { mutated: false, yanked: false };
        };

        if self.push_count_digit(ch) {
            return Outcome::Handled { mutated: false, yanked: false };
        }
        if let Some(kind) = find_kind_for(ch) {
            self.pending = Pending::Find { op: None, kind };
            return Outcome::Handled { mutated: false, yanked: false };
        }

        // A visual edit consumes the selection. Its count must not leak into the next command.
        if matches!(ch, 'd' | 'x' | 'c' | 's' | 'y' | '~' | 'u' | 'U' | '>' | '<' | 'p') {
            self.count_buf = 0;
        }
        let sel_kind = if self.mode == Mode::VisualLine {
            MotionKind::Linewise
        } else {
            MotionKind::Charwise
        };

        match ch {
            'v' if self.mode == Mode::Visual => {
                self.set_mode(buf.text(), Mode::Normal);
                Outcome::Handled { mutated: false, yanked: false }
            }
            'V' if self.mode == Mode::VisualLine => {
                self.set_mode(buf.text(), Mode::Normal);
                Outcome::Handled { mutated: false, yanked: false }
            }
            'v' => {
                self.mode = Mode::Visual;
                Outcome::Handled { mutated: false, yanked: false }
            }
            'V' => {
                self.mode = Mode::VisualLine;
                Outcome::Handled { mutated: false, yanked: false }
            }
            'o' | 'O' => {
                if let Some(anc) = self.visual_anchor.replace(self.cursor) {
                    self.cursor = clamp_boundary(buf.text(), anc);
                }
                Outcome::Handled { mutated: false, yanked: false }
            }
            'i' | 'a' => {
                self.pending = Pending::Obj {
                    op: None,
                    scope: if ch == 'i' { ObjectScope::Inner } else { ObjectScope::Around },
                };
                Outcome::Handled { mutated: false, yanked: false }
            }
            'd' | 'x' => {
                if let Some(span) = self.visual_span_for_op(buf.text()) {
                    self.visual_anchor = None;
                    self.mode = Mode::Normal;
                    return self.apply_operator(Operator::Delete, span, sel_kind, buf);
                }
                Outcome::Handled { mutated: false, yanked: false }
            }
            'c' | 's' => {
                if let Some(span) = self.visual_span_for_op(buf.text()) {
                    self.visual_anchor = None;
                    self.mode = Mode::Normal;
                    return self.apply_operator(Operator::Change, span, sel_kind, buf);
                }
                Outcome::Handled { mutated: false, yanked: false }
            }
            'y' => {
                if let Some(span) = self.visual_span_for_op(buf.text()) {
                    let final_empty = sel_kind == MotionKind::Linewise
                        && span.start < span.end
                        && buf.text().ends_with('\n')
                        && self.visual_selection(buf.text()).is_some_and(|s| s.end == buf.text().len());
                    self.visual_anchor = None;
                    self.mode = Mode::Normal;
                    let outcome = self.apply_operator(Operator::Yank, span, sel_kind, buf);
                    if final_empty {
                        with alloc = self.storage.alloc {
                            self.storage.register.text.push('\n');
                        }
                    }
                    return outcome;
                }
                Outcome::Handled { mutated: false, yanked: false }
            }
            '~' | 'u' | 'U' => {
                let op = match ch {
                    '~' => Operator::ToggleCase,
                    'u' => Operator::Lowercase,
                    _ => Operator::Uppercase,
                };
                if let Some(span) = self.visual_span_for_op(buf.text()) {
                    self.visual_anchor = None;
                    self.mode = Mode::Normal;
                    return self.apply_operator(op, span, sel_kind, buf);
                }
                Outcome::Handled { mutated: false, yanked: false }
            }
            '>' | '<' => {
                let op = if ch == '>' { Operator::Indent } else { Operator::Dedent };
                if let Some(span) = self.visual_span_for_op(buf.text()) {
                    self.visual_anchor = None;
                    self.mode = Mode::Normal;
                    return self.apply_operator(op, span, MotionKind::Linewise, buf);
                }
                Outcome::Handled { mutated: false, yanked: false }
            }
            'p' => {
                if self.storage.register.text.is_empty() {
                    return Outcome::Handled { mutated: false, yanked: false };
                }
                if let Some(span) = self.visual_selection(buf.text()) {
                    // Replace only the selected line contents. Keep its separator
                    // even when the register came from an unterminated last line.
                    let linewise = sel_kind == MotionKind::Linewise;
                    let register = self.storage.register.text.as_str();
                    let paste_len = if linewise && self.storage.register.kind == MotionKind::Linewise {
                        register.strip_suffix('\n').unwrap_or(register).len()
                    } else {
                        register.len()
                    };
                    let text = buf.text();
                    // A newline inside this span belongs to the selection, even
                    // when the last selected line is the empty line at EOF.
                    let end = span.end;
                    let separator = linewise && text.as_bytes().get(end) == Some(&b'\n');
                    let selected_end = if separator { next_char(text, end) } else { end };
                    let Some(selected) = text.get(span.start..selected_end) else {
                        return Outcome::Handled { mutated: false, yanked: false };
                    };
                    let retained = text.len().abs_diff(span.start.abs_diff(end));
                    if isize::try_from(retained.saturating_add(paste_len)).is_err() {
                        return Outcome::Handled { mutated: false, yanked: false };
                    }
                    self.push_undo_raw(buf.text());
                    let alloc = self.storage.alloc;
                    let paste = replace_linear(&mut self.storage.register.text, String::new());
                    let mut paste = LinearGuard::new(paste, move |text| text.drop_with(alloc));
                    with alloc = alloc {
                        self.storage.register.set(selected, sel_kind);
                        if linewise && !separator && selected.ends_with('\n') {
                            self.storage.register.text.push('\n');
                        }
                    }
                    paste.truncate(paste_len);
                    buf.replace_range(span.start, end, paste.as_str());
                    self.visual_anchor = None;
                    self.mode = Mode::Normal;
                    self.desired_col = None;
                    self.cursor = if linewise {
                        first_non_blank(buf.text(), span.start)
                    } else {
                        clamp_normal_cursor(buf.text(), prev_char(buf.text(), span.start.checked_add(paste_len).unwrap_or(buf.text().len())))
                    };
                    return Outcome::Handled { mutated: true, yanked: true };
                }
                Outcome::Handled { mutated: false, yanked: false }
            }
            // Motions extend selection cleanly.
            'h' => {
                let n = self.take_count();
                self.move_horiz(buf.text(), signed_count(n).saturating_neg());
                Outcome::Handled { mutated: false, yanked: false }
            }
            'l' | ' ' => {
                let n = self.take_count();
                self.move_horiz(buf.text(), signed_count(n));
                Outcome::Handled { mutated: false, yanked: false }
            }
            'j' => {
                let n = self.take_count();
                self.move_vert(buf.text(), signed_count(n));
                Outcome::Handled { mutated: false, yanked: false }
            }
            'k' => {
                let n = self.take_count();
                self.move_vert(buf.text(), signed_count(n).saturating_neg());
                Outcome::Handled { mutated: false, yanked: false }
            }
            '0' => {
                self.count_buf = 0;
                self.cursor = line_bounds(buf.text(), self.cursor).start;
                Outcome::Handled { mutated: false, yanked: false }
            }
            '^' => {
                self.count_buf = 0;
                self.cursor = first_non_blank(buf.text(), self.cursor);
                Outcome::Handled { mutated: false, yanked: false }
            }
            '$' => {
                self.count_buf = 0;
                self.cursor = normal_line_last_char(buf.text(), self.cursor);
                Outcome::Handled { mutated: false, yanked: false }
            }
            'w' | 'W' => {
                let n = self.take_count();
                self.cursor = repeat_motion(buf.text(), self.cursor, n, ch == 'W', motion_word_forward);
                self.cursor = clamp_normal_cursor(buf.text(), self.cursor);
                Outcome::Handled { mutated: false, yanked: false }
            }
            'b' | 'B' => {
                let n = self.take_count();
                self.cursor = repeat_motion(buf.text(), self.cursor, n, ch == 'B', motion_word_backward);
                self.cursor = clamp_normal_cursor(buf.text(), self.cursor);
                Outcome::Handled { mutated: false, yanked: false }
            }
            'e' | 'E' => {
                let n = self.take_count();
                self.cursor = repeat_motion(buf.text(), self.cursor, n, ch == 'E', motion_word_end);
                self.cursor = clamp_normal_cursor(buf.text(), self.cursor);
                Outcome::Handled { mutated: false, yanked: false }
            }
            '%' => {
                if let Some(dest) = motion_match_bracket(buf.text(), self.cursor) {
                    self.cursor = dest;
                }
                Outcome::Handled { mutated: false, yanked: false }
            }
            'G' => {
                self.cursor = if self.count_buf == 0 {
                    clamp_normal_cursor(buf.text(), buf.text().len())
                } else {
                    goto_line(buf.text(), self.take_count())
                };
                Outcome::Handled { mutated: false, yanked: false }
            }
            'g' => {
                self.pending = Pending::PrefixG { op: None };
                Outcome::Handled { mutated: false, yanked: false }
            }
            _ => Outcome::Handled { mutated: false, yanked: false },
        }
    }

    fn visual_span_for_op(&self, text: &str) -> Option<Span> {
        let sp = self.visual_selection(text)?;
        if self.mode == Mode::VisualLine {
            let mut end = sp.end;
            if end < text.len() && text.as_bytes().get(end) == Some(&b'\n') {
                end += 1;
            }
            Some(Span::new(sp.start, end))
        } else {
            Some(sp)
        }
    }

    // =========================================================================
    // Motion & Operator Execution
    // =========================================================================

    fn move_horiz(&mut self, text: &str, delta: isize) {
        let pos = horizontal_end(text, self.cursor, delta.unsigned_abs(), delta < 0);
        self.cursor = clamp_normal_cursor(text, pos);
        self.desired_col = None;
    }

    fn move_vert(&mut self, text: &str, delta: isize) {
        let cursor = self.cursor;
        let target = *self.desired_col.get_or_insert_with(|| line_column(text, cursor));
        self.cursor = move_vertical(text, self.cursor, delta, target, true);
    }

    fn resolve_operator_motion(
        &self,
        text: &str,
        op: Operator,
        ch: char,
    ) -> Option<(Span, MotionKind)> {
        let start = self.cursor;
        let count = self.count_buf.max(1);
        match ch {
            'h' | 'l' | ' ' => {
                let end = horizontal_end(text, start, count, ch == 'h');
                Some((Span::new(start, end), MotionKind::Charwise))
            }
            '0' => {
                let lb = line_bounds(text, start);
                Some((Span::new(lb.start, start), MotionKind::Charwise))
            }
            '^' => {
                let nb = first_non_blank(text, start);
                Some((Span::new(nb, start), MotionKind::Charwise))
            }
            '$' => {
                let lb = line_bounds(text, start);
                Some((Span::new(start, lb.end), MotionKind::Charwise))
            }
            'w' | 'W' => {
                let big = ch == 'W';
                // Unlike e, cw counts the current word even on its last character.
                if op == Operator::Change {
                    let current = char_at(text, start)?;
                    if !current.is_whitespace() {
                        let next = char_at(text, next_char(text, start));
                        let at_end = next.map(|c| classify(c, big)) != Some(classify(current, big));
                        let steps = count.checked_sub(usize::from(at_end))?;
                        let d = repeat_motion(text, start, steps, big, motion_word_end);
                        return Some((Span::new(start, next_char(text, d)), MotionKind::Charwise));
                    }
                }
                let d = repeat_motion(text, start, count, big, motion_word_forward);
                Some((Span::new(start, d), MotionKind::Charwise))
            }
            'b' | 'B' => {
                let big = ch == 'B';
                let d = repeat_motion(text, start, count, big, motion_word_backward);
                Some((Span::new(d, start), MotionKind::Charwise))
            }
            'e' | 'E' => {
                let big = ch == 'E';
                let d = repeat_motion(text, start, count, big, motion_word_end);
                let end = if d < text.len() { next_char(text, d) } else { d };
                Some((Span::new(start, end), MotionKind::Charwise))
            }
            '%' => {
                let dest = motion_match_bracket(text, start)?;
                if dest >= start {
                    Some((Span::new(start, next_char(text, dest)), MotionKind::Charwise))
                } else {
                    Some((Span::new(dest, next_char(text, start)), MotionKind::Charwise))
                }
            }
            'j' | 'k' => {
                let delta = if ch == 'j' { signed_count(count) } else { signed_count(count).saturating_neg() };
                let dest = move_vertical(text, start, delta, 0, true);
                if dest == line_bounds(text, start).start {
                    return None;
                }
                Some((linewise_span(text, start, dest), MotionKind::Linewise))
            }
            'G' => {
                let dest = if self.count_buf == 0 { text.len() } else { goto_line(text, count) };
                Some((linewise_span(text, start, dest), MotionKind::Linewise))
            }
            '{' | '}' => {
                let d = repeat_motion(text, start, count, ch == '}', motion_paragraph);
                Some((Span::new(start, d), MotionKind::Charwise))
            }
            ';' | ',' => {
                let (kind, target) = self.last_find?;
                let eff = if ch == ',' { kind.invert() } else { kind };
                let anchor = repeat_find_anchor(text, start, eff);
                let dest = find_char_on_line(text, anchor, eff, target, count)?;
                let span = find_operator_span(text, start, eff, dest)?;
                Some((span, MotionKind::Charwise))
            }
            _ => None,
        }
    }

    fn apply_find_operator<B: TextBuffer>(
        &mut self,
        op: Operator,
        kind: FindKind,
        target: char,
        count: usize,
        buf: &mut B,
    ) -> Outcome {
        let text = buf.text();
        let span = find_char_on_line(text, self.cursor, kind, target, count)
            .and_then(|dest| find_operator_span(text, self.cursor, kind, dest));
        let Some(span) = span else {
            self.cancel_recording();
            return Outcome::Handled { mutated: false, yanked: false };
        };
        self.apply_operator(op, span, MotionKind::Charwise, buf)
    }

    fn delete_chars_under_cursor<B: TextBuffer>(
        &mut self,
        buf: &mut B,
        count: usize,
        backward: bool,
    ) -> Outcome {
        let end = horizontal_end(buf.text(), self.cursor, count, backward);
        self.apply_operator(Operator::Delete, Span::new(self.cursor, end), MotionKind::Charwise, buf)
    }

    fn apply_operator<B: TextBuffer>(
        &mut self,
        op: Operator,
        span: Span,
        kind: MotionKind,
        buf: &mut B,
    ) -> Outcome {
        // External resolvers may return stale ranges. Never widen them into other text.
        let text = buf.text();
        let Some(selected) = text.get(span.start..span.end) else {
            self.cancel_recording();
            return Outcome::Handled { mutated: false, yanked: false };
        };

        match op {
            Operator::Yank => {
                with alloc = self.storage.alloc {
                    self.storage.register.set(selected, kind);
                }
                self.cursor = clamp_normal_cursor(buf.text(), span.start);
                self.cancel_recording();
                Outcome::Handled { mutated: false, yanked: true }
            }
            Operator::Delete => {
                // Borrow the preceding separator only for an unterminated final line,
                // including the empty line after a trailing newline.
                let del_start = if kind == MotionKind::Linewise
                    && span.end == buf.text().len()
                    && span.start > 0
                    && !selected.ends_with('\n')
                    && text.as_bytes().get(span.start - 1) == Some(&b'\n')
                {
                    span.start - 1
                } else {
                    span.start
                };
                if del_start == span.end {
                    self.cancel_recording();
                    return Outcome::Handled { mutated: false, yanked: false };
                }
                self.push_undo_raw(buf.text());
                with alloc = self.storage.alloc {
                    self.storage.register.set(selected, kind);
                }
                buf.replace_range(del_start, span.end, "");
                self.cursor = if kind == MotionKind::Linewise {
                    first_non_blank(buf.text(), clamp_boundary(buf.text(), del_start))
                } else {
                    clamp_normal_cursor(buf.text(), del_start)
                };
                self.desired_col = None;
                self.finish_recording();
                Outcome::Handled { mutated: true, yanked: true }
            }
            Operator::Change => {
                self.push_undo_raw(buf.text());
                // Keep the final newline for a linewise change.
                let changed = if kind == MotionKind::Linewise {
                    selected.strip_suffix('\n').unwrap_or(selected)
                } else {
                    selected
                };
                with alloc = self.storage.alloc {
                    self.storage.register.set(changed, kind);
                }
                let end = if changed.len() < selected.len() { prev_char(text, span.end) } else { span.end };
                buf.replace_range(span.start, end, "");
                self.cursor = clamp_boundary(buf.text(), span.start);
                self.mode = Mode::Insert;
                self.desired_col = None;
                // Keep recording open until `Esc` leaves Insert mode so `.` repeats the full change!
                Outcome::Handled { mutated: true, yanked: true }
            }
            Operator::Lowercase | Operator::Uppercase | Operator::ToggleCase => {
                if span.is_empty() {
                    self.cancel_recording();
                    return Outcome::Handled { mutated: false, yanked: false };
                }
                self.push_undo_raw(buf.text());
                let slice = selected;
                let alloc = self.storage.alloc;
                with alloc = alloc {
                    let mut out = LinearGuard::new(
                        String::with_capacity(slice.len().min(MAX_INITIAL_EDIT_BYTES)),
                        move |s| s.drop_with(alloc),
                    );
                    for ch in slice.chars() {
                        if op == Operator::Lowercase || (op == Operator::ToggleCase && ch.is_uppercase()) {
                            for lower in ch.to_lowercase() {
                                out.push(lower);
                            }
                        } else if op == Operator::Uppercase || ch.is_lowercase() {
                            for upper in ch.to_uppercase() {
                                out.push(upper);
                            }
                        } else {
                            out.push(ch);
                        }
                    }
                    buf.replace_range(span.start, span.end, out.as_str());
                    self.cursor = clamp_normal_cursor(buf.text(), span.start);
                }
                self.finish_recording();
                Outcome::Handled { mutated: true, yanked: false }
            }
            Operator::Indent | Operator::Dedent => {
                let ls = line_bounds(text, span.start).start;
                let le = line_bounds(text, prev_char(text, span.end).max(ls)).end;
                let Some(slice) = text.get(ls..le) else {
                    self.cancel_recording();
                    return Outcome::Handled { mutated: false, yanked: false };
                };
                self.push_undo_raw(text);
                let alloc = self.storage.alloc;
                with alloc = alloc {
                    let bytes = slice.len().saturating_add(16);
                    let mut out = LinearGuard::new(
                        String::with_capacity(bytes.min(MAX_INITIAL_EDIT_BYTES)),
                        move |s| s.drop_with(alloc),
                    );
                    for (i, line) in slice.split('\n').enumerate() {
                        if i > 0 {
                            out.push('\n');
                        }
                        if op == Operator::Indent {
                            if !line.is_empty() {
                                out.push_str("  ");
                            }
                            out.push_str(line);
                        } else if let Some(rest) = line.strip_prefix("  ") {
                            out.push_str(rest);
                        } else if let Some(rest) = line.strip_prefix('\t') {
                            out.push_str(rest);
                        } else if let Some(rest) = line.strip_prefix(' ') {
                            out.push_str(rest);
                        } else {
                            out.push_str(line);
                        }
                    }
                    buf.replace_range(ls, le, out.as_str());
                    self.cursor = first_non_blank(buf.text(), ls);
                }
                self.finish_recording();
                Outcome::Handled { mutated: true, yanked: false }
            }
        }
    }

    fn paste_register<B: TextBuffer>(&mut self, buf: &mut B, after: bool, count: usize) -> Outcome {
        if self.storage.register.text.is_empty() {
            return Outcome::Handled { mutated: false, yanked: false };
        }
        let reg_kind = self.storage.register.kind;
        let single = self.storage.register.text.as_str();
        let separator = reg_kind == MotionKind::Linewise && !single.ends_with('\n');
        let Some(capacity) = single.len().checked_add(usize::from(separator))
            .and_then(|len| len.checked_mul(count)) else {
            self.cancel_recording();
            return Outcome::Handled { mutated: false, yanked: false };
        };
        // Bound count amplification independently of host-supplied max_count.
        // A single copy still accepts a large register. Never paste a partial count.
        const MAX_REPEATED_PASTE_BYTES: usize = 8 * 1024 * 1024;
        if (count > 1 && capacity > MAX_REPEATED_PASTE_BYTES)
            || isize::try_from(buf.text().len().saturating_add(capacity)).is_err()
        {
            self.cancel_recording();
            return Outcome::Handled { mutated: false, yanked: false };
        }
        self.push_undo_raw(buf.text());
        let single = self.storage.register.text.as_str();
        let alloc = self.storage.alloc;
        with alloc = alloc {
            let mut payload = LinearGuard::new(
                String::with_capacity(capacity.min(MAX_INITIAL_EDIT_BYTES)),
                move |s| s.drop_with(alloc),
            );

            match reg_kind {
                MotionKind::Charwise => {
                    for _ in 0..count {
                        payload.push_str(single);
                    }
                    let lb = line_bounds(buf.text(), self.cursor);
                    let pos = if after && self.cursor < lb.end {
                        next_char(buf.text(), self.cursor)
                    } else {
                        self.cursor
                    };
                    buf.replace_range(pos, pos, payload.as_str());
                    self.cursor = clamp_normal_cursor(
                        buf.text(),
                        prev_char(buf.text(), pos.checked_add(payload.len()).unwrap_or(buf.text().len())),
                    );
                }
                MotionKind::Linewise => {
                    let body = single.strip_suffix('\n').unwrap_or(single);
                    let lb = line_bounds(buf.text(), self.cursor);
                    if after {
                        for _ in 0..count {
                            payload.push('\n');
                            payload.push_str(body);
                        }
                        buf.replace_range(lb.end, lb.end, payload.as_str());
                        self.cursor = first_non_blank(buf.text(), next_char(buf.text(), lb.end));
                    } else {
                        for _ in 0..count {
                            payload.push_str(body);
                            payload.push('\n');
                        }
                        buf.replace_range(lb.start, lb.start, payload.as_str());
                        self.cursor = first_non_blank(buf.text(), lb.start);
                    }
                }
            }
        }
        Outcome::Handled { mutated: true, yanked: false }
    }
}

// =============================================================================
// Internal span & search helpers
// =============================================================================

fn horizontal_end(text: &str, mut pos: usize, count: usize, backward: bool) -> usize {
    for _ in 0..count {
        if backward {
            if pos == 0 || text.as_bytes().get(pos - 1) == Some(&b'\n') {
                break;
            }
            pos = prev_char(text, pos);
        } else {
            if pos == text.len() || text.as_bytes().get(pos) == Some(&b'\n') {
                break;
            }
            pos = next_char(text, pos);
        }
    }
    pos
}

fn repeat_motion(
    text: &str,
    mut pos: usize,
    count: usize,
    flag: bool,
    step: impl Fn(&str, usize, bool) -> usize,
) -> usize {
    for _ in 0..count {
        let next = step(text, pos, flag);
        if next == pos {
            break;
        }
        pos = next;
    }
    pos
}

fn signed_count(count: usize) -> isize {
    isize::try_from(count).unwrap_or(isize::MAX)
}

fn find_kind_for(ch: char) -> Option<FindKind> {
    match ch {
        'f' => Some(FindKind::Forward),
        'F' => Some(FindKind::Backward),
        't' => Some(FindKind::TillForward),
        'T' => Some(FindKind::TillBackward),
        _ => None,
    }
}

// A repeated till must skip the adjacent match that would leave the cursor stationary.
fn repeat_find_anchor(text: &str, cursor: usize, kind: FindKind) -> usize {
    match kind {
        FindKind::Forward | FindKind::Backward => cursor,
        FindKind::TillForward => horizontal_end(text, cursor, 1, false),
        FindKind::TillBackward => horizontal_end(text, cursor, 1, true),
    }
}

fn find_operator_span(text: &str, cursor: usize, kind: FindKind, dest: usize) -> Option<Span> {
    // T on the previous character lands back at the cursor. A backward
    // motion excludes the cursor, so it cannot delete or change anything.
    match kind {
        FindKind::Forward | FindKind::TillForward => Some(Span::new(cursor, next_char(text, dest))),
        FindKind::Backward | FindKind::TillBackward => {
            (dest < cursor).then_some(Span::new(dest, cursor))
        }
    }
}

fn find_char_on_line(
    text: &str,
    cursor: usize,
    kind: FindKind,
    target: char,
    count: usize,
) -> Option<usize> {
    let lb = line_bounds(text, cursor);
    let mut rem = count.max(1);
    match kind {
        FindKind::Forward | FindKind::TillForward => {
            let mut p = next_char(text, cursor);
            let mut found = None;
            while p < lb.end {
                if char_at(text, p) == Some(target) {
                    rem = rem.checked_sub(1)?;
                    if rem == 0 {
                        found = Some(p);
                        break;
                    }
                }
                p = next_char(text, p);
            }
            let pos = found?;
            if kind == FindKind::TillForward {
                let prev = prev_char(text, pos);
                if prev >= cursor { Some(prev) } else { None }
            } else {
                Some(pos)
            }
        }
        FindKind::Backward | FindKind::TillBackward => {
            let mut p = cursor;
            let mut found = None;
            while p > lb.start {
                p = prev_char(text, p);
                if char_at(text, p) == Some(target) {
                    rem = rem.checked_sub(1)?;
                    if rem == 0 {
                        found = Some(p);
                        break;
                    }
                }
            }
            let pos = found?;
            if kind == FindKind::TillBackward {
                let next = next_char(text, pos);
                if next <= cursor { Some(next) } else { None }
            } else {
                Some(pos)
            }
        }
    }
}

fn goto_line(text: &str, one_based: usize) -> usize {
    let target = one_based.saturating_sub(1);
    let start = core::iter::once(0)
        .chain(text.match_indices('\n').filter_map(|(i, _)| i.checked_add(1)))
        .nth(target)
        .unwrap_or_else(|| line_bounds(text, text.len()).start);
    first_non_blank(text, start)
}

fn linewise_span(text: &str, a: usize, b: usize) -> Span {
    let lo = a.min(b);
    let hi = a.max(b);
    let s = line_bounds(text, lo).start;
    let hi_lb = line_bounds(text, hi);
    let e = if hi_lb.end < text.len() && text.as_bytes().get(hi_lb.end) == Some(&b'\n') {
        hi_lb.end + 1
    } else {
        hi_lb.end
    };
    Span::new(s, e)
}

fn multi_line_span(text: &str, cursor: usize, count: usize) -> Span {
    let first = line_bounds(text, cursor);
    let mut end = first.end;
    for _ in 1..count.max(1) {
        if end >= text.len() {
            break;
        }
        let next = line_bounds(text, next_char(text, end));
        end = next.end;
    }
    if end < text.len() && text.as_bytes().get(end) == Some(&b'\n') {
        end += 1;
    } else if first.start == 0 && end == text.len() {
        return Span::new(0, text.len());
    }
    Span::new(first.start, end)
}
