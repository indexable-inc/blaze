//! Sans-IO resumable shell execution machine (`bstd::sh`).
//!
//! [`Machine`] evaluates a parsed [`Block`] using **deterministic effect-log replay** on top of
//! [`EngineState`]'s O(1) copy-on-write fork:
//! - Every external IO / clock / process / Rust-cell request yields [`Step::Need`] and resumes
//!   after [`Machine::answer`].
//! - Incremental output (`print`) yields [`Step::Stream`].
//! - Suspension and resumption work within the nesting budget inside `if`, `for`, `while`,
//!   `loop`, `match`, `try/catch`, `def`, closures (`each`/`where`/`filter`/`reduce`), and
//!   multi-stage pipelines.
//! - Errors automatically roll back `EngineState` transactionally to the pre-line snapshot.

use core::cmp::Ordering;

use blaze_own::cap::{String, Vec};
use blaze_own::{ARc, Alloc, Rc, Share};

use crate::{MAX_BYTES, MAX_DEPTH, MAX_ITEMS, Scoped, int_float};

use crate::ast::{
    AssignOp, AssignTarget, BinaryOp, Block, CallArg, CallExpr, Expr, ExprKind, InterpPart,
    ParamKind, PathKey, PathStep, Pattern, Stmt, TypeAnn, UnaryOp,
};
use crate::builtins::{
    dispatch_builtin, f64_floor, f64_powf, f64_powi, from_json_bytes, integer_result, path_steps_to_members,
    to_json_string, to_text_string,
};
use crate::error::{ErrorKind, ShellError};
use crate::persist::{PMap, PVec};
use crate::protocol::{Answer, EvalOutcome, ExternalMode, ExternalResult, FsOp, Request, Step, StreamChunk};
use crate::span::Span;
use crate::state::{DefData, EngineState, VarSlot};
use crate::value::{
    Bytes, ClosureData, CommandOutput, DateTime, Nanos, OutputChunk, OutputStream, PathMember,
    RangeVal, Record, Table, VALUE_SLOT, Value,
};

/// Default execution fuel per `Machine::step` evaluation pass (rule 18: bounded progress).
pub const DEFAULT_FUEL: u32 = 200_000;

/// Maximum number of host request/answer round-trips per submitted line (rule 18).
const MAX_ANSWERS: usize = 4096;

/// Maximum string repetition length for `"a" * n` (rule 18).
const MAX_STRING_REPEAT: usize = 1 << 20;

/// Control-flow signal unwinding out of [`Evaluator`].
pub(crate) enum Control<'a> {
    Need(Request<'a>),
    Stream(StreamChunk<'a>),
    Break(Span),
    Continue(Span),
    Return(Value<'a>),
    Error(ShellError<'a>),
}

impl<'a> Control<'a> {
    pub(crate) fn integer<T, U>(
        value: U, kind: ErrorKind, context: &str, span: Span, alloc: Alloc<'a>,
    ) -> Result<T, Self>
    where
        U: Copy + core::fmt::Display,
        T: TryFrom<U>,
        T::Error: core::fmt::Display,
    {
        T::try_from(value).map_err(|error| {
            Self::Error(ShellError::formatted(kind, span, format_args!("{context} ({value}): {error}"), alloc))
        })
    }
}

impl<'a> ExternalResult<'a> {
    fn capture_bytes(&self) -> usize {
        if self.chunks.as_slice().len() > MAX_ITEMS {
            return usize::MAX;
        }
        let buffered = self.stdout.as_slice().len().saturating_add(self.stderr.as_slice().len());
        self.chunks.as_slice().iter().fold(buffered, |n, chunk| n.saturating_add(chunk.bytes.len()))
    }

    /// Preserve ordered capture chunks or synthesize them from buffered output.
    pub fn into_output(self, alloc: Alloc<'a>) -> Value<'a> {
        if self.capture_bytes() > MAX_BYTES {
            return Value::error(ShellError::new(
                ErrorKind::Budget, Span::ZERO, "external capture limit exceeded", alloc,
            ), alloc);
        }
        let mut chunks = PVec::new(alloc);
        if !self.chunks.as_slice().is_empty() {
            for ch in &self.chunks {
                chunks.push(ch.clone());
            }
        } else {
            if !self.stdout.as_slice().is_empty() {
                chunks.push(OutputChunk {
                    at: Nanos(0),
                    stream: OutputStream::Stdout,
                    bytes: Rc::from_slice_in(self.stdout.as_slice(), alloc),
                });
            }
            if !self.stderr.as_slice().is_empty() {
                chunks.push(OutputChunk {
                    at: Nanos(0),
                    stream: OutputStream::Stderr,
                    bytes: Rc::from_slice_in(self.stderr.as_slice(), alloc),
                });
            }
        }

        Value::Output(Rc::new_in(
            CommandOutput {
                exit_code: self.exit_code,
                duration: Nanos(self.duration_ns.max(0)),
                chunks,
            },
            alloc,
        ))
    }
}

// Replay clones the reply on every pass. Count the retained payload before storing
// it, including the space occupied by vectors of many tiny host records.
fn answer_bytes(answer: &Answer<'_>) -> usize {
    match answer {
        Answer::DirEntries(entries) => {
            if entries.as_slice().len() > MAX_ITEMS {
                return usize::MAX;
            }
            entries.as_slice().iter().fold(core::mem::size_of_val(entries.as_slice()), |n, e| {
                n.saturating_add(e.name.as_str().len()).saturating_add(e.analysis.as_ref().map_or(0, |s| s.as_str().len()))
            })
        }
        Answer::Stat(e) => e.name.as_str().len().saturating_add(e.analysis.as_ref().map_or(0, |s| s.as_str().len())),
        Answer::Processes(entries) => {
            if entries.as_slice().len() > MAX_ITEMS {
                return usize::MAX;
            }
            entries.as_slice().iter().fold(core::mem::size_of_val(entries.as_slice()), |n, e| {
                n.saturating_add(e.name.as_str().len()).saturating_add(e.status.as_str().len())
            })
        }
        Answer::FileBytes(bytes) => bytes.as_slice().len(),
        Answer::Ok | Answer::Now(_) | Answer::FoundPath(None) => 0,
        Answer::ChangedDir(s) | Answer::FoundPath(Some(s)) | Answer::Forked(s) => s.as_str().len(),
        Answer::Sys(s) => s.host.as_str().len().saturating_add(s.os.as_str().len()).saturating_add(s.arch.as_str().len()),
        Answer::External(res) => res.capture_bytes().saturating_add(core::mem::size_of_val(res.chunks.as_slice())),
        Answer::Rust(res) => res.stdout.as_str().len().saturating_add(res.stderr.as_str().len())
            .saturating_add(res.output_json.as_ref().map_or(0, |s| s.as_str().len())),
        Answer::Err(err) => err.message.as_str().len().saturating_add(err.help.as_ref().map_or(0, |s| s.as_str().len())),
    }
}

/// Sans-IO resumable execution machine for one submitted shell command line.
pub struct Machine<'a> {
    parsed: Result<Block<'a>, ShellError<'a>>,
    initial_state: EngineState<'a>,
    // Replay the failure status together with its answer, including across a catch.
    answers: Scoped<'a, Vec<(Answer<'a>, i32, usize)>>,
    answer_bytes_left: usize,
    emitted_streams: Scoped<'a, Vec<usize>>,
    fuel_limit: u32,
    replay_remaining: u64,
    done: bool,
    pending_state: Option<EngineState<'a>>,
    forked_label: Option<ARc<'a, str>>,
}

impl<'a> Machine<'a> {
    /// Create a new machine for `src` starting from `state` with [`DEFAULT_FUEL`].
    pub fn new(src: &str, state: EngineState<'a>) -> Machine<'a> {
        Machine::new_with_fuel(src, state, DEFAULT_FUEL)
    }

    /// Create a new machine for `src` starting from `state` with an explicit `fuel` budget.
    /// Suspensions together may replay up to 64 full passes of work.
    pub fn new_with_fuel(src: &str, state: EngineState<'a>, fuel: u32) -> Machine<'a> {
        let alloc = state.alloc();
        let parsed = crate::parse::parse(src, alloc);
        Machine {
            parsed,
            initial_state: state,
            answers: Scoped::new(Vec::new(), alloc),
            answer_bytes_left: MAX_BYTES,
            emitted_streams: Scoped::new(Vec::new(), alloc),
            fuel_limit: fuel,
            replay_remaining: u64::from(fuel) * 64,
            done: false,
            pending_state: None,
            forked_label: None,
        }
    }

    /// True once `step()` has returned [`Step::Done`].
    #[inline]
    pub fn is_done(&self) -> bool {
        self.done
    }

    /// Take the last fork committed by a successful line, once.
    pub fn take_forked_label(&mut self) -> Option<ARc<'a, str>> {
        self.forked_label.take()
    }

    /// Cwd and environment for the outstanding [`Step::Need`], including earlier
    /// changes on this line. Returns the initial state outside a request.
    pub fn request_state(&self) -> &EngineState<'a> {
        self.pending_state.as_ref().unwrap_or(&self.initial_state)
    }

    /// Supply the host's [`Answer`] for the last [`Step::Need`] request.
    pub fn answer(&mut self, answer: Answer<'a>) {
        self.record_answer(answer, 1);
    }

    /// Fail the outstanding request with the host's status while retaining the
    /// same catch and transactional rollback semantics as [`Answer::Err`].
    pub fn answer_error(&mut self, err: ShellError<'a>, exit_code: i32) {
        self.record_answer(Answer::Err(err), exit_code);
    }

    fn record_answer(&mut self, answer: Answer<'a>, failure_code: i32) {
        if self.pending_state.take().is_some() {
            let alloc = self.initial_state.alloc();
            let bytes = answer_bytes(&answer);
            let entry = if let Some(left) = self.answer_bytes_left.checked_sub(bytes) {
                self.answer_bytes_left = left;
                (answer, failure_code, bytes)
            } else {
                let err = ShellError::new(ErrorKind::Budget, Span::ZERO, "host reply budget exceeded", alloc);
                (Answer::Err(err), 1, 0)
            };
            with alloc = alloc { self.answers.inner_mut().push(entry); }
        }
    }

    /// Advance execution until the next [`Step::Need`], [`Step::Stream`], or [`Step::Done`].
    pub fn step(&mut self) -> Step<'a> {
        let step = self.advance();
        if self.done {
            // A finished machine will never replay the host's buffers again.
            self.pending_state = None;
            self.answers = Scoped::new(Vec::new(), self.initial_state.alloc());
            self.emitted_streams = Scoped::new(Vec::new(), self.initial_state.alloc());
        }
        step
    }

    fn advance(&mut self) -> Step<'a> {
        let alloc = self.initial_state.alloc();
        if self.done {
            return Step::Done(EvalOutcome {
                value: Value::Nothing,
                state: self.initial_state.fork(),
                exit_code: self.initial_state.last_exit,
                terminal_passthrough: false,
            });
        }
        if self.pending_state.is_some() {
            self.done = true;
            let err = ShellError::new(
                ErrorKind::User,
                Span::ZERO,
                "`Machine::step` called while awaiting `Machine::answer`",
                alloc,
            );
            let mut st = self.initial_state.fork();
            st.last_exit = 1;
            return Step::Done(EvalOutcome {
                value: Value::error(err, alloc),
                state: st,
                exit_code: 1,
                terminal_passthrough: false,
            });
        }

        let block = match &self.parsed {
            Ok(b) => b,
            Err(err) => {
                self.done = true;
                let mut st = self.initial_state.fork();
                st.last_exit = 1;
                return Step::Done(EvalOutcome {
                    value: Value::error(err.clone(), alloc),
                    state: st,
                    exit_code: 1,
                    terminal_passthrough: false,
                });
            }
        };

        let mut eval = Evaluator {
            state: self.initial_state.fork(),
            answers: self.answers.as_slice(),
            answer_cursor: 0,
            pending_requests: 1,
            emitted_streams: self.emitted_streams.as_slice(),
            stream_cursor: 0,
            fuel: self.fuel_limit,
            copy_bytes_left: 4 * MAX_BYTES,
            cells_left: 4 * MAX_ITEMS,
            alias_bytes_left: MAX_ITEMS,
            alloc,
            row_ctx: None,
            current_input: Value::Nothing,
            eval_depth: 0,
            terminal_passthrough: false,
            external_exit_set: false,
            forked_label: None,
        };

        let mut result = eval.eval_block_top_level(block);
        // Bound repeated prefixes without changing fuel inside a replay. Otherwise
        // a catch block could take a different branch and consume the wrong answer.
        if matches!(&result, Err(Control::Need(_) | Control::Stream(_))) {
            let spent = u64::from(self.fuel_limit - eval.fuel);
            // Each successful filesystem reply costs zero bytes. Each successive
            // suspension replays this prefix plus one more unit per request.
            // Check the entire batch before the first effect, but debit only this
            // pass in case the host rejects an operand. n <= MAX_ANSWERS (4096).
            let n = u64::from(eval.pending_requests);
            let required = n * spent + n * (n - 1) / 2;
            if required <= self.replay_remaining {
                self.replay_remaining -= spent;
            } else {
                result = Err(Control::Error(ShellError::new(
                    ErrorKind::Budget, Span::ZERO, "effect replay budget exhausted", alloc,
                )));
            }
        }
        let Evaluator {
            state: mut eval_state,
            stream_cursor,
            terminal_passthrough,
            external_exit_set,
            forked_label,
            ..
        } = eval;

        match result {
            Ok(value) | Err(Control::Return(value)) => {
                self.done = true;
                self.forked_label = forked_label;
                if !external_exit_set {
                    eval_state.last_exit = 0;
                }
                let exit_code = eval_state.last_exit;
                Step::Done(EvalOutcome {
                    value,
                    state: eval_state,
                    exit_code,
                    terminal_passthrough,
                })
            }
            Err(Control::Need(req)) => {
                if self.answers.as_slice().len() >= MAX_ANSWERS {
                    self.done = true;
                    let err = ShellError::new(
                        ErrorKind::Budget,
                        Span::ZERO,
                        "request limit exceeded for single command",
                        alloc,
                    );
                    let mut st = self.initial_state.fork();
                    st.last_exit = 1;
                    return Step::Done(EvalOutcome {
                        value: Value::error(err, alloc),
                        state: st,
                        exit_code: 1,
                        terminal_passthrough: false,
                    });
                }
                self.pending_state = Some(eval_state);
                Step::Need(req)
            }
            Err(Control::Stream(chunk)) => {
                with alloc = alloc { self.emitted_streams.inner_mut().push(stream_cursor); }
                Step::Stream(chunk)
            }
            Err(Control::Break(span)) => {
                self.done = true;
                let err = ShellError::new(ErrorKind::User, span, "`break` outside of loop", alloc);
                let mut st = self.initial_state.fork();
                st.last_exit = 1;
                Step::Done(EvalOutcome {
                    value: Value::error(err, alloc),
                    state: st,
                    exit_code: 1,
                    terminal_passthrough: false,
                })
            }
            Err(Control::Continue(span)) => {
                self.done = true;
                let err = ShellError::new(ErrorKind::User, span, "`continue` outside of loop", alloc);
                let mut st = self.initial_state.fork();
                st.last_exit = 1;
                Step::Done(EvalOutcome {
                    value: Value::error(err, alloc),
                    state: st,
                    exit_code: 1,
                    terminal_passthrough: false,
                })
            }
            Err(Control::Error(err)) => {
                self.done = true;
                let exit_code = if external_exit_set && eval_state.last_exit != 0 {
                    eval_state.last_exit
                } else {
                    1
                };
                let mut st = self.initial_state.fork();
                st.last_exit = exit_code;
                Step::Done(EvalOutcome {
                    value: Value::error(err, alloc),
                    state: st,
                    exit_code,
                    terminal_passthrough: false,
                })
            }
        }
    }
}

// =============================================================================
// Evaluator
// =============================================================================

pub(crate) struct Evaluator<'a, 'm> {
    state: EngineState<'a>,
    answers: &'m [(Answer<'a>, i32, usize)],
    answer_cursor: usize,
    pending_requests: u32,
    emitted_streams: &'m [usize],
    stream_cursor: usize,
    fuel: u32,
    copy_bytes_left: usize,
    cells_left: usize,
    alias_bytes_left: usize,
    alloc: Alloc<'a>,
    row_ctx: Option<Value<'a>>,
    current_input: Value<'a>,
    eval_depth: usize,
    terminal_passthrough: bool,
    external_exit_set: bool,
    forked_label: Option<ARc<'a, str>>,
}

impl<'a, 'm> Evaluator<'a, 'm> {
    #[inline]
    pub(crate) fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }

    #[inline]
    pub(crate) fn state(&self) -> &EngineState<'a> {
        &self.state
    }

    #[inline]
    pub(crate) fn state_mut(&mut self) -> &mut EngineState<'a> {
        &mut self.state
    }

    #[inline]
    pub(crate) fn charge(&mut self, cost: u32, span: Span) -> Result<(), Control<'a>> {
        if self.fuel < cost {
            self.fuel = 0;
            return Err(Control::Error(ShellError::new(
                ErrorKind::Budget,
                span,
                "execution fuel budget exhausted",
                self.alloc,
            )));
        }
        self.fuel -= cost;
        Ok(())
    }

    // Charge copied payloads in 64-byte units. A loop can double its output
    // each iteration even when the syntax tree and loop body are tiny.
    pub(crate) fn charge_bytes(&mut self, bytes: usize, span: Span) -> Result<(), Control<'a>> {
        if bytes > MAX_BYTES {
            return Err(Control::Error(ShellError::new(ErrorKind::Budget, span, "byte limit exceeded", self.alloc)));
        }
        self.copy_bytes_left = self.copy_bytes_left.checked_sub(bytes).ok_or_else(|| {
            Control::Error(ShellError::new(ErrorKind::Budget, span, "copy budget exceeded", self.alloc))
        })?;
        let cost: u32 = Control::integer(
            bytes / 64 + usize::from(bytes % 64 != 0), ErrorKind::Budget, "output exceeds execution fuel", span, self.alloc,
        )?;
        self.charge(cost, span)
    }

    pub(crate) fn charge_cells(&mut self, columns: usize, rows: usize, span: Span) -> Result<(), Control<'a>> {
        let count = columns.saturating_mul(rows);
        if count > MAX_ITEMS || columns > MAX_ITEMS || rows > MAX_ITEMS {
            return Err(Control::Error(ShellError::new(ErrorKind::Budget, span, "collection limit exceeded", self.alloc)));
        }
        self.cells_left = self.cells_left.checked_sub(count).ok_or_else(|| {
            Control::Error(ShellError::new(ErrorKind::Budget, span, "cell budget exceeded", self.alloc))
        })?;
        let cells: u32 = Control::integer(count, ErrorKind::Budget, "table exceeds execution fuel", span, self.alloc)?;
        self.charge(cells, span)
    }

    pub(crate) fn check_request_batch(&mut self, count: usize, span: Span) -> Result<(), Control<'a>> {
        match u32::try_from(count) {
            Ok(cost) if cost > 0 && cost <= self.fuel
                && count <= MAX_ANSWERS.saturating_sub(self.answer_cursor) => {
                if self.answer_cursor == self.answers.len() {
                    self.pending_requests = cost;
                }
                Ok(())
            }
            Ok(_) | Err(_) => Err(Control::Error(ShellError::new(
                ErrorKind::Budget, span, "filesystem batch exceeds request or fuel limit", self.alloc,
            ))),
        }
    }

    pub(crate) fn request(
        &mut self,
        req: Request<'a>,
        span: Span,
    ) -> Result<Answer<'a>, Control<'a>> {
        self.charge(1, span)?;
        // Validate the final OS strings, including interpolations and inherited
        // state. Binary stdin and file contents may contain arbitrary bytes.
        let invalid = match &req {
            Request::ReadDir { path, .. } | Request::Stat { path }
            | Request::ReadFile { path } | Request::WriteFile { path, .. }
            | Request::ChangeDir { path } | Request::Which { name: path }
            | Request::EvalRust { cwd: path, .. }
            | Request::FsOp(FsOp::Rm { path, .. } | FsOp::Mkdir { path, .. } | FsOp::Touch { path }) => {
                path.as_str().contains('\0')
            }
            Request::FsOp(FsOp::Cp { src, dst, .. } | FsOp::Mv { src, dst }) => {
                src.as_str().contains('\0') || dst.as_str().contains('\0')
            }
            Request::SpawnExternal { program, args, cwd, env, .. } => {
                program.as_str().contains('\0') || cwd.as_str().contains('\0')
                    || args.as_slice().iter().any(|arg| arg.as_str().contains('\0'))
                    || env.as_slice().iter().any(|(key, value)| invalid_env_pair(key.as_ref(), value.as_ref()))
            }
            Request::Now | Request::Sleep { .. } | Request::SysInfo
            | Request::ProcessList | Request::ForkSession { .. } => false,
        };
        if invalid {
            return Err(Control::Error(ShellError::new(
                ErrorKind::Format, span, "embedded NUL in OS string or invalid environment name", self.alloc,
            )));
        }
        let answers = self.answers;
        if let Some((answer, failure_code, bytes)) = answers.get(self.answer_cursor) {
            self.answer_cursor += 1;
            self.charge_bytes(*bytes, span)?;
            if let Answer::ChangedDir(path) | Answer::FoundPath(Some(path)) = answer {
                if path.as_str().is_empty() || path.as_str().contains('\0') {
                    return Err(Control::Error(ShellError::new(
                        ErrorKind::Io, span, "empty path or embedded NUL in host reply", self.alloc,
                    )));
                }
            }
            let ans = answer.clone();
            if let Answer::Err(mut err) = ans {
                self.state.last_exit = *failure_code;
                self.external_exit_set = true;
                if err.span == Span::ZERO {
                    err.span = span;
                }
                return Err(Control::Error(err));
            }
            if let (Request::ForkSession { .. }, Answer::Forked(label)) = (&req, &ans) {
                self.forked_label = Some(Rc::from_str_in(label.as_str(), self.alloc));
            }
            Ok(ans)
        } else {
            Err(Control::Need(req))
        }
    }

    pub(crate) fn emit_stream(
        &mut self,
        chunk: impl FnOnce() -> Result<StreamChunk<'a>, Control<'a>>,
    ) -> Result<(), Control<'a>> {
        // A failed print may have been caught before a later successful print.
        // Replay failures and skip only the positions that actually emitted.
        self.stream_cursor += 1;
        if let Some((&position, rest)) = self.emitted_streams.split_first() {
            if position == self.stream_cursor {
                self.emitted_streams = rest;
                return Ok(());
            }
        }
        Err(Control::Stream(chunk()?))
    }

    fn eval_block_top_level(&mut self, block: &Block<'a>) -> Result<Value<'a>, Control<'a>> {
        let mut last = Value::Nothing;
        // Only the line's last statement is in the foreground: an earlier one (`make` in
        // `make; ./a.out`) runs captured, so one line hands at most one program a terminal.
        let n = block.stmts.as_slice().len();
        for (i, stmt) in block.stmts.as_slice().iter().enumerate() {
            last = self.eval_stmt(stmt, i + 1 == n, None)?;
        }
        Ok(last)
    }

    // Count scoped loop bodies too. A function can recurse through a sequence of
    // nested statements without keeping any of the loop conditions on the stack.
    fn enter_eval(&mut self, span: Span) -> Result<(), Control<'a>> {
        if self.eval_depth >= MAX_DEPTH {
            return Err(Control::Error(ShellError::new(
                ErrorKind::Budget, span, "maximum evaluation depth exceeded", self.alloc,
            )));
        }
        self.eval_depth += 1;
        Ok(())
    }

    fn eval_block_scoped(
        &mut self,
        block: &Block<'a>,
        input: Value<'a>,
        extra_bindings: &[(&str, Value<'a>)],
    ) -> Result<Value<'a>, Control<'a>> {
        self.charge_cells(self.state.vars.len(), 1, block.span)?;
        self.enter_eval(block.span)?;
        let alloc = self.alloc;
        let saved_vars = self.state.vars.fork();
        let saved_input = core::mem::replace(&mut self.current_input, input.share());
        let mut locals = PMap::new(alloc);
        for &(name, ref val) in extra_bindings {
            locals.insert(Rc::from_str_in(name, alloc), ());
            self.state.set_var(name, val.share(), false);
        }

        let mut last = Value::Nothing;
        let mut outcome: Result<Value<'a>, Control<'a>> = Ok(Value::Nothing);
        for stmt in &block.stmts {
            match self.eval_stmt(stmt, false, Some(&mut locals)) {
                Ok(v) => last = v,
                Err(ctrl) => {
                    outcome = Err(ctrl);
                    break;
                }
            }
        }
        if outcome.is_ok() {
            outcome = Ok(last);
        }

        // Restore lexical scope while preserving mutations to outer `mut` variables.
        let mut restored = saved_vars.fork();
        saved_vars.for_each(&mut |k, old_slot| {
            if old_slot.mutable && !locals.contains_key(k.as_ref()) {
                if let Some(new_slot) = self.state.vars.get(k.as_ref()) {
                    restored.insert(k.share(), new_slot.share());
                }
            }
        });
        self.state.vars = restored;
        self.current_input = saved_input;
        self.eval_depth -= 1;
        outcome
    }

    fn eval_stmt(
        &mut self,
        stmt: &Stmt<'a>,
        interactive_tail: bool,
        mut locals: Option<&mut PMap<'a, ARc<'a, str>, ()>>,
    ) -> Result<Value<'a>, Control<'a>> {
        match stmt {
            Stmt::Let { name, mutable, ty, value, span } => {
                self.charge(1, *span)?;
                let val = self.eval_expr_inner(value, None, false)?;
                if let Some(t) = ty {
                    check_type_ann(&val, *t, *span, self.alloc)?;
                }
                if let Some(loc) = locals.as_deref_mut() {
                    loc.insert(name.share(), ());
                }
                self.state.set_var(name.as_ref(), val, *mutable);
                Ok(Value::Nothing)
            }
            Stmt::Assign { target, op, value, span } => {
                self.charge(1, *span)?;
                let rhs = self.eval_expr_inner(value, None, false)?;
                self.apply_assign(target, *op, rhs, *span)?;
                Ok(Value::Nothing)
            }
            Stmt::Def { name, params, body, span } => {
                self.charge(1, *span)?;
                let def = Rc::new_in(
                    DefData {
                        name: name.share(),
                        params: params.clone(),
                        body: body.share(),
                        span: *span,
                    },
                    self.alloc,
                );
                self.state.defs.insert(name.share(), def);
                self.state.generation = self.state.generation.wrapping_add(1);
                Ok(Value::Nothing)
            }
            Stmt::Alias { name, expansion, span } => {
                self.charge(1, *span)?;
                self.state.aliases.insert(name.share(), expansion.share());
                self.state.generation = self.state.generation.wrapping_add(1);
                Ok(Value::Nothing)
            }
            Stmt::For { var, iter, body, span } => {
                self.charge(1, *span)?;
                let iterable = self.eval_expr_inner(iter, None, false)?;
                self.eval_for(var.as_ref(), iterable, body, *span)?;
                Ok(Value::Nothing)
            }
            Stmt::While { cond, body, span } => {
                loop {
                    self.charge(1, *span)?;
                    let c = self.eval_expr_inner(cond, None, false)?;
                    if !c.is_truthy() {
                        break;
                    }
                    match self.eval_block_scoped(body, Value::Nothing, &[]) {
                        Ok(_) => {}
                        Err(Control::Break(_)) => break,
                        Err(Control::Continue(_)) => continue,
                        Err(other) => return Err(other),
                    }
                }
                Ok(Value::Nothing)
            }
            Stmt::Loop { body, span } => {
                loop {
                    self.charge(1, *span)?;
                    match self.eval_block_scoped(body, Value::Nothing, &[]) {
                        Ok(_) => {}
                        Err(Control::Break(_)) => break,
                        Err(Control::Continue(_)) => continue,
                        Err(other) => return Err(other),
                    }
                }
                Ok(Value::Nothing)
            }
            Stmt::Break(span) => Err(Control::Break(*span)),
            Stmt::Continue(span) => Err(Control::Continue(*span)),
            Stmt::Return { value, span } => {
                self.charge(1, *span)?;
                let val = match value {
                    Some(e) => self.eval_expr_inner(e, None, false)?,
                    None => Value::Nothing,
                };
                Err(Control::Return(val))
            }
            Stmt::Expr(expr) => self.eval_expr_inner(expr, None, interactive_tail),
        }
    }

    fn eval_for(
        &mut self,
        var: &str,
        iterable: Value<'a>,
        body: &Block<'a>,
        span: Span,
    ) -> Result<(), Control<'a>> {
        match iterable {
            Value::Nothing => Ok(()),
            Value::List(items) => {
                for value in items.iter() {
                    self.charge(1, span)?;
                    let item = value.share();
                    match self.eval_block_scoped(body, Value::Nothing, &[(var, item)]) {
                        Ok(_) => {}
                        Err(Control::Break(_)) => break,
                        Err(Control::Continue(_)) => continue,
                        Err(other) => return Err(other),
                    }
                }
                Ok(())
            }
            Value::Table(t) => {
                for r in 0..t.nrows() {
                    self.charge(1, span)?;
                    self.charge_cells(t.ncols(), 1, span)?;
                    let item = Value::Record(t.require_row(r, span).map_err(Control::Error)?);
                    match self.eval_block_scoped(body, Value::Nothing, &[(var, item)]) {
                        Ok(_) => {}
                        Err(Control::Break(_)) => break,
                        Err(Control::Continue(_)) => continue,
                        Err(other) => return Err(other),
                    }
                }
                Ok(())
            }
            Value::Range(r) => {
                if r.step == 0 {
                    return Err(Control::Error(ShellError::new(
                        ErrorKind::Type,
                        span,
                        "range step cannot be 0",
                        self.alloc,
                    )));
                }
                let mut cur = r.start;
                loop {
                    if let Some(end) = r.end {
                        let in_bounds = if r.step > 0 {
                            if r.inclusive { cur <= end } else { cur < end }
                        } else if r.inclusive {
                            cur >= end
                        } else {
                            cur > end
                        };
                        if !in_bounds {
                            break;
                        }
                    }
                    self.charge(1, span)?;
                    match self.eval_block_scoped(body, Value::Nothing, &[(var, Value::Int(cur))]) {
                        Ok(_) => {}
                        Err(Control::Break(_)) => break,
                        Err(Control::Continue(_)) => {}
                        Err(other) => return Err(other),
                    }
                    match cur.checked_add(r.step) {
                        Some(next) => cur = next,
                        None => break,
                    }
                }
                Ok(())
            }
            other => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span, format_args!("cannot iterate over {} in `for` loop", other.type_name()), self.alloc,
                )))
            }
        }
    }

    fn apply_assign(
        &mut self,
        target: &AssignTarget<'a>,
        op: AssignOp,
        rhs: Value<'a>,
        span: Span,
    ) -> Result<(), Control<'a>> {
        let alloc = self.alloc;
        // `$env.VAR = value`
        if target.var.as_ref() == "env" {
            if let [PathStep { key: PathKey::Field(key), .. }] = target.path.as_slice() {
                if matches!(key.as_ref(), "PWD" | "LAST_EXIT") {
                    return Err(Control::Error(ShellError::formatted(
                        ErrorKind::Immutable, span, format_args!("the shell manages `$env.{}`", key.as_ref()), alloc,
                    )));
                }
                let new_text = match op {
                    AssignOp::Set => rhs.try_display_string(span, alloc).map_err(Control::Error)?,
                    AssignOp::AddSet | AssignOp::AppendSet => {
                        let current = self.state.get_env(key.as_ref()).unwrap_or("");
                        let mut s = Scoped::new(with alloc = alloc { String::from_str(current) }, alloc);
                        let suffix = rhs.try_display_string(span, alloc).map_err(Control::Error)?;
                        with alloc = alloc { s.inner_mut().push_str(suffix.as_str()); }
                        s
                    }
                    AssignOp::SubSet | AssignOp::MulSet | AssignOp::DivSet => {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::Type,
                            span,
                            "unsupported assignment operator on `$env`",
                            alloc,
                        )));
                    }
                };
                self.charge_bytes(new_text.as_str().len(), span)?;
                if invalid_env_pair(key.as_ref(), new_text.as_str()) {
                    return Err(Control::Error(ShellError::new(
                        ErrorKind::Format, span, "invalid environment name or value", alloc,
                    )));
                }
                self.state.set_env(key.as_ref(), new_text.as_str());
                return Ok(());
            }
        }

        let Some(slot) = self.state.get_var(target.var.as_ref()) else {
            return Err(Control::Error(ShellError::formatted(
                ErrorKind::Undefined, target.span, format_args!("undefined variable `${}`", target.var.as_ref()), alloc,
            )));
        };
        if !slot.mutable {
            return Err(Control::Error(
                ShellError::formatted(
                    ErrorKind::Immutable, target.span, format_args!("cannot assign to immutable variable `${}`", target.var.as_ref()), alloc,
                )
                .with_help("declare with `mut` instead of `let`", alloc),
            ));
        }

        let root = slot.value.share();
        let updated = if target.path.as_slice().is_empty() {
            self.apply_assign_op(op, root, rhs, span)?
        } else {
            if target.path.as_slice().len() > MAX_DEPTH.saturating_sub(self.eval_depth) {
                return Err(Control::Error(ShellError::new(
                    ErrorKind::Budget, span, "assignment path too deep", alloc,
                )));
            }
            self.assign_at_path(root, target.path.as_slice(), op, rhs, span)?
        };
        // Compound and path assignments can add nesting outside eval_expr_inner.
        if !target.path.as_slice().is_empty() || op != AssignOp::Set {
            updated.check_structure(span, alloc).map_err(Control::Error)?;
        }
        self.state.set_var(target.var.as_ref(), updated, true);
        Ok(())
    }

    fn apply_assign_op(
        &mut self,
        op: AssignOp,
        lhs: Value<'a>,
        rhs: Value<'a>,
        span: Span,
    ) -> Result<Value<'a>, Control<'a>> {
        match op {
            AssignOp::Set => Ok(rhs),
            AssignOp::AddSet => self.eval_binary_val(BinaryOp::Add, lhs, rhs, span),
            AssignOp::SubSet => self.eval_binary_val(BinaryOp::Sub, lhs, rhs, span),
            AssignOp::MulSet => self.eval_binary_val(BinaryOp::Mul, lhs, rhs, span),
            AssignOp::DivSet => self.eval_binary_val(BinaryOp::Div, lhs, rhs, span),
            AssignOp::AppendSet => self.eval_binary_val(BinaryOp::Append, lhs, rhs, span),
        }
    }

    fn assign_at_path(
        &mut self,
        container: Value<'a>,
        steps: &[PathStep<'a>],
        op: AssignOp,
        rhs: Value<'a>,
        span: Span,
    ) -> Result<Value<'a>, Control<'a>> {
        let alloc = self.alloc;
        let Some((first, rest)) = steps.split_first() else {
            return self.apply_assign_op(op, container, rhs, span);
        };
        match (&first.key, container) {
            (PathKey::Field(name), Value::Record(mut rec)) => {
                if rest.is_empty() {
                    let val = if op == AssignOp::Set {
                        rhs
                    } else {
                        let old = rec.get(name.as_ref()).map(Share::share).ok_or_else(|| {
                            Control::Error(ShellError::formatted(
                                ErrorKind::MissingColumn, first.span, format_args!("record has no field `{}`", name.as_ref()), alloc,
                            ))
                        })?;
                        self.apply_assign_op(op, old, rhs, span)?
                    };
                    rec.insert(name.share(), val);
                } else {
                    let child = rec.get(name.as_ref()).map(Share::share).ok_or_else(|| {
                        Control::Error(ShellError::formatted(
                            ErrorKind::MissingColumn, first.span, format_args!("record has no field `{}`", name.as_ref()), alloc,
                        ))
                    })?;
                    let updated_child = self.assign_at_path(child, rest, op, rhs, span)?;
                    rec.insert(name.share(), updated_child);
                }
                Ok(Value::Record(rec))
            }
            (PathKey::Index(idx), Value::List(mut items)) => {
                let Some(old) = items.get(*idx).map(Share::share) else {
                    return Err(Control::Error(ShellError::formatted(
                        ErrorKind::IndexOutOfBounds, first.span, format_args!("index {} out of bounds for list of length {}", idx, items.len()), alloc,
                    )));
                };
                let updated_elem = if rest.is_empty() {
                    self.apply_assign_op(op, old, rhs, span)?
                } else {
                    self.assign_at_path(old, rest, op, rhs, span)?
                };
                items.set(*idx, updated_elem);
                Ok(Value::List(items))
            }
            (PathKey::Index(row), Value::Table(mut table)) => {
                self.charge_cells(table.ncols(), 1, first.span)?;
                let rec = table.require_row(*row, first.span).map_err(Control::Error)?;
                let updated_rec = if rest.is_empty() {
                    self.apply_assign_op(op, Value::Record(rec), rhs, span)?
                } else {
                    self.assign_at_path(Value::Record(rec), rest, op, rhs, span)?
                };
                let Value::Record(new_rec) = updated_rec else {
                    return Err(Control::Error(ShellError::new(
                        ErrorKind::Type,
                        span,
                        "table row assignment must produce a record",
                        alloc,
                    )));
                };
                for (c, name) in table.columns.iter().enumerate() {
                    let cname = name.as_ref();
                    let cell = new_rec.get(cname).map(Share::share).unwrap_or(Value::Nothing);
                    let Some(mut col) = table.cols.get(c).map(Share::share) else {
                        return Err(Control::Error(ShellError::formatted(
                            ErrorKind::MissingColumn, first.span, format_args!("missing table column `{cname}`"), alloc,
                        )));
                    };
                    if col.set(*row, cell).is_none() {
                        return Err(Control::Error(ShellError::formatted(
                            ErrorKind::IndexOutOfBounds, first.span, format_args!("missing row {row} in column `{cname}`"), alloc,
                        )));
                    }
                    table.cols.set(c, col);
                }
                Ok(Value::Table(table))
            }
            (PathKey::Field(_) | PathKey::Index(_),
            other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::List(_) | Value::Record(_) | Value::Table(_) | Value::Closure(_)
            | Value::CellPath(_) | Value::Error(_))) => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, first.span, format_args!("cannot assign through path on {}", other.type_name()), alloc,
                )))
            }
        }
    }

    pub(crate) fn eval_expr(
        &mut self,
        expr: &Expr<'a>,
        input: Value<'a>,
    ) -> Result<Value<'a>, Control<'a>> {
        let input = if matches!(input, Value::Nothing) { None } else { Some(input) };
        self.eval_expr_inner(expr, input, false)
    }

    pub(crate) fn eval_expr_with_row(
        &mut self,
        expr: &Expr<'a>,
        row: Value<'a>,
    ) -> Result<Value<'a>, Control<'a>> {
        let prev_row = core::mem::replace(&mut self.row_ctx, Some(row.share()));
        let prev_in = core::mem::replace(&mut self.current_input, row.share());
        let res = self.eval_expr_inner(expr, Some(row), false);
        self.row_ctx = prev_row;
        self.current_input = prev_in;
        res
    }

    // None means no upstream stage. Some(Nothing) is an explicit empty pipe.
    fn eval_expr_inner(
        &mut self,
        expr: &Expr<'a>,
        input: Option<Value<'a>>,
        interactive_tail: bool,
    ) -> Result<Value<'a>, Control<'a>> {
        self.enter_eval(expr.span)?;
        let result = self.eval_expr_body(expr, input, interactive_tail);
        self.eval_depth -= 1;
        let value = result?;
        // A shallow loop can construct arbitrarily deep or highly shared trees.
        // Check newly composed results, leaving plain variable reads constant-time.
        if matches!(&expr.kind,
            ExprKind::List(_) | ExprKind::Record(_) | ExprKind::Table { .. }
            | ExprKind::Closure { .. } | ExprKind::Project { .. } | ExprKind::Call(_)
            | ExprKind::Flatten { .. } | ExprKind::RustCell { .. } | ExprKind::Interpolated(_)
            | ExprKind::CellPath { .. } | ExprKind::BarePath(_) | ExprKind::IndexSlice { .. }
            | ExprKind::Filter { .. }
            | ExprKind::Binary { op: BinaryOp::Add | BinaryOp::Append, .. }
        ) {
            let bytes = value.structure_bytes(expr.span, self.alloc).map_err(Control::Error)?;
            // A small loop can retain many fresh builtin results (for example
            // serialized tables) before the enclosing collection is checked.
            if matches!(&expr.kind, ExprKind::Call(_)) {
                self.charge_bytes(bytes.saturating_sub(VALUE_SLOT), expr.span)?;
            }
        }
        Ok(value)
    }

    fn eval_expr_body(
        &mut self,
        expr: &Expr<'a>,
        input: Option<Value<'a>>,
        interactive_tail: bool,
    ) -> Result<Value<'a>, Control<'a>> {
        self.charge(1, expr.span)?;
        let alloc = self.alloc;
        match &expr.kind {
            ExprKind::Nothing => Ok(Value::Nothing),
            ExprKind::Bool(b) => Ok(Value::Bool(*b)),
            ExprKind::Int(n) => Ok(Value::Int(*n)),
            ExprKind::Float(f) => Ok(Value::Float(*f)),
            ExprKind::String(s) => Ok(Value::String(s.share())),
            ExprKind::Size(n) => Ok(Value::Size(Bytes(*n))),
            ExprKind::Duration(n) => Ok(Value::Duration(Nanos(*n))),
            ExprKind::Interpolated(parts) => {
                let mut out = Scoped::new(String::new(), alloc);
                for part in parts {
                    let before = out.as_str().len();
                    match part {
                        InterpPart::Literal(lit) => with alloc = alloc { out.inner_mut().push_str(lit.as_ref()) },
                        InterpPart::Expr(e) => {
                            let v = self.eval_expr_inner(e, None, false)?;
                            let text = v.try_display_string(e.span, alloc).map_err(Control::Error)?;
                            with alloc = alloc { out.inner_mut().push_str(text.as_str()); }
                        }
                    }
                    if out.as_str().len() > MAX_BYTES {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::Budget, expr.span, "interpolated string too large", alloc,
                        )));
                    }
                    self.charge_bytes(out.as_str().len().saturating_sub(before), expr.span)?;
                }
                Ok(Value::string(out.as_str(), alloc))
            }
            ExprKind::List(items) => {
                let mut out = PVec::new(alloc);
                for item in items {
                    out.push(self.eval_expr_inner(item, None, false)?);
                }
                Ok(Value::List(out))
            }
            ExprKind::Record(entries) => {
                let mut rec = Record::new(alloc);
                for (k, vexpr) in entries {
                    let v = self.eval_expr_inner(vexpr, None, false)?;
                    rec.insert(k.share(), v);
                }
                Ok(Value::Record(rec))
            }
            ExprKind::Table { headers, rows } => {
                // Missing cells are materialized too, even for empty source rows.
                self.charge_cells(headers.as_slice().len(), rows.as_slice().len(), expr.span)?;
                let mut cols = PVec::new(alloc);
                for h in headers {
                    cols.push(h.share());
                }
                let mut table = Table::new(cols, alloc);
                for row_exprs in rows {
                    self.charge_cells(row_exprs.as_slice().len(), 1, expr.span)?;
                    let mut vals = Scoped::new(with alloc = alloc { Vec::with_capacity(row_exprs.as_slice().len().min(MAX_ITEMS)) }, alloc);
                    for cell in row_exprs {
                        let value = self.eval_expr_inner(cell, None, false)?;
                        with alloc = alloc { vals.inner_mut().push(value); }
                    }
                    table.push_row_values(vals.as_slice());
                }
                Ok(Value::Table(table))
            }
            ExprKind::Closure { params, body } => {
                self.charge_cells(self.state.vars.len(), 1, expr.span)?;
                let captured = self.state.capture_vars();
                let data = ClosureData {
                    params: params.clone(),
                    body: body.share(),
                    captured,
                    span: expr.span,
                };
                Ok(Value::Closure(Rc::new_in(data, alloc)))
            }
            ExprKind::Var(name) => self.eval_var(name.as_ref(), expr.span),
            ExprKind::DotSubject => {
                if let Some(row) = &self.row_ctx {
                    Ok(row.share())
                } else if !matches!(self.current_input, Value::Nothing) {
                    Ok(self.current_input.share())
                } else if let Some(slot) = self.state.get_var("_") {
                    Ok(slot.value.share())
                } else {
                    Err(Control::Error(ShellError::new(
                        ErrorKind::Undefined,
                        expr.span,
                        "no previous output (`$_`) or pipeline input for `.`",
                        alloc,
                    )))
                }
            }
            ExprKind::CellPath { base, steps } => {
                let mut cur = self.eval_expr_inner(base.inner(), input, false)?;
                for step in steps {
                    let member = match &step.key {
                        PathKey::Field(name) => {
                            PathMember::Field { name: name.share(), optional: step.optional }
                        }
                        PathKey::Index(index) => {
                            PathMember::Index { index: *index, optional: step.optional }
                        }
                    };
                    cur = self.eval_member(&cur, &member, step.span)?;
                }
                Ok(cur)
            }
            ExprKind::Flatten { base } => {
                let val = self.eval_expr_inner(base.inner(), input, false)?;
                self.eval_flatten(val, expr.span)
            }
            ExprKind::IndexSlice { base, index } => {
                let val = self.eval_expr_inner(base.inner(), input, false)?;
                let idx_val = self.eval_expr_inner(index.inner(), None, false)?;
                self.eval_index_slice(val, idx_val, expr.span)
            }
            ExprKind::Filter { base, pred } => {
                let val = self.eval_expr_inner(base.inner(), input, false)?;
                self.eval_filter(val, pred.inner(), expr.span)
            }
            ExprKind::Project { base, fields } => {
                let val = self.eval_expr_inner(base.inner(), input, false)?;
                self.eval_project(val, fields.as_slice(), expr.span)
            }
            ExprKind::BarePath(steps) => {
                self.charge_cells(steps.as_slice().len(), 1, expr.span)?;
                if let Some(row) = self.row_ctx.as_ref().map(Share::share) {
                    let mut cur = row;
                    for step in steps {
                        let member = match &step.key {
                            PathKey::Field(name) => {
                                PathMember::Field { name: name.share(), optional: step.optional }
                            }
                            PathKey::Index(index) => {
                                PathMember::Index { index: *index, optional: step.optional }
                            }
                        };
                        cur = self.eval_member(&cur, &member, step.span)?;
                    }
                    Ok(cur)
                } else {
                    let members = path_steps_to_members(steps.as_slice(), alloc);
                    Ok(Value::CellPath(Rc::from_slice_in(members.as_slice(), alloc)))
                }
            }
            ExprKind::Unary { op, expr: operand } => {
                let val = self.eval_expr_inner(operand.inner(), None, false)?;
                self.eval_unary(*op, val, expr.span)
            }
            ExprKind::Binary { op, left, right } => {
                if *op == BinaryOp::And {
                    let lhs = self.eval_expr_inner(left.inner(), None, false)?;
                    if !lhs.is_truthy() {
                        return Ok(Value::Bool(false));
                    }
                    let rhs = self.eval_expr_inner(right.inner(), None, false)?;
                    return Ok(Value::Bool(rhs.is_truthy()));
                }
                if *op == BinaryOp::Or {
                    let lhs = self.eval_expr_inner(left.inner(), None, false)?;
                    if lhs.is_truthy() {
                        return Ok(Value::Bool(true));
                    }
                    let rhs = self.eval_expr_inner(right.inner(), None, false)?;
                    return Ok(Value::Bool(rhs.is_truthy()));
                }
                let lhs = self.eval_expr_inner(left.inner(), None, false)?;
                let rhs = self.eval_expr_inner(right.inner(), None, false)?;
                self.eval_binary_val(*op, lhs, rhs, expr.span)
            }
            ExprKind::Range { start, step, end, inclusive } => {
                let s = match start {
                    Some(e) => match self.eval_expr_inner(e.inner(), None, false)? {
                        Value::Int(n) => n,
                        other => {
                            return Err(Control::Error(ShellError::formatted(
                                ErrorKind::Type, e.inner().span, format_args!("range start must be int, got {}", other.type_name()), alloc,
                            )));
                        }
                    },
                    None => 0,
                };
                let delta = match step {
                    Some(e) => match self.eval_expr_inner(e.inner(), None, false)? {
                        Value::Int(second) => second.checked_sub(s).ok_or_else(|| {
                            Control::Error(ShellError::new(
                                ErrorKind::Overflow,
                                e.inner().span,
                                "range step overflow",
                                alloc,
                            ))
                        })?,
                        other => {
                            return Err(Control::Error(ShellError::formatted(
                                ErrorKind::Type, e.inner().span, format_args!("range step must be int, got {}", other.type_name()), alloc,
                            )));
                        }
                    },
                    None => 1,
                };
                let e_val = match end {
                    Some(e) => match self.eval_expr_inner(e.inner(), None, false)? {
                        Value::Int(n) => Some(n),
                        other => {
                            return Err(Control::Error(ShellError::formatted(
                                ErrorKind::Type, e.inner().span, format_args!("range end must be int, got {}", other.type_name()), alloc,
                            )));
                        }
                    },
                    None => None,
                };
                Ok(Value::Range(RangeVal { start: s, step: delta, end: e_val, inclusive: *inclusive }))
            }
            ExprKind::Pipeline(stages) => {
                let mut acc = input;
                let last_idx = stages.as_slice().len().saturating_sub(1);
                for (i, stage) in stages.as_slice().iter().enumerate() {
                    let stage_interactive = interactive_tail && i == last_idx;
                    let current = acc.as_ref().map(Share::share).unwrap_or(Value::Nothing);
                    let prev_in = core::mem::replace(&mut self.current_input, current);
                    let res = self.eval_expr_inner(stage, acc, stage_interactive);
                    self.current_input = prev_in;
                    acc = Some(res?);
                }
                Ok(acc.unwrap_or(Value::Nothing))
            }
            ExprKind::Call(call) => self.eval_call(call, input, interactive_tail),
            ExprKind::If { cond, then_block, else_branch } => {
                let c = self.eval_expr_inner(cond.inner(), None, false)?;
                if c.is_truthy() {
                    self.eval_block_scoped(then_block, input.unwrap_or(Value::Nothing), &[])
                } else if let Some(else_expr) = else_branch {
                    self.eval_expr_inner(else_expr.inner(), input, false)
                } else {
                    Ok(Value::Nothing)
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let val = self.eval_expr_inner(scrutinee.inner(), None, false)?;
                for arm in arms {
                    self.charge(1, arm.span)?;
                    if let Some(binding) = self.match_pattern(&arm.pattern, &val, arm.span)? {
                        let saved_vars = self.state.vars.fork();
                        if let Some((name, value)) = &binding {
                            self.state.set_var(name.as_ref(), value.share(), false);
                        }
                        let guard_ok = match &arm.guard {
                            Some(g) => match self.eval_expr_inner(g, None, false) {
                                Ok(gv) => gv.is_truthy(),
                                Err(e) => {
                                    self.state.vars = saved_vars;
                                    return Err(e);
                                }
                            },
                            None => true,
                        };
                        if !guard_ok {
                            self.state.vars = saved_vars;
                            continue;
                        }
                        let res = self.eval_expr_inner(&arm.body, input.as_ref().map(Share::share), false);
                        // Preserve mutations to outer `mut` variables.
                        let mut restored = saved_vars.fork();
                        saved_vars.for_each(&mut |k, old_slot| {
                            let shadowed = binding.as_ref().is_some_and(|(name, _)| name == k);
                            if old_slot.mutable && !shadowed {
                                if let Some(ns) = self.state.vars.get(k.as_ref()) {
                                    restored.insert(k.share(), ns.share());
                                }
                            }
                        });
                        self.state.vars = restored;
                        return res;
                    }
                }
                Ok(Value::Nothing)
            }
            ExprKind::Try { try_block, catch_var, catch_block } => {
                let saved_state = self.state.fork();
                let saved_exit_set = self.external_exit_set;
                let saved_passthrough = self.terminal_passthrough;
                let saved_fork = self.forked_label.as_ref().map(Share::share);
                match self.eval_block_scoped(try_block, input.unwrap_or(Value::Nothing), &[]) {
                    Ok(v) => Ok(v),
                    Err(Control::Error(err)) => {
                        self.state = saved_state;
                        self.external_exit_set = saved_exit_set;
                        self.terminal_passthrough = saved_passthrough;
                        self.forked_label = saved_fork;
                        if let Some(cb) = catch_block {
                            let err_rec = error_to_record(&err, alloc);
                            if let Some(cv) = catch_var {
                                self.eval_block_scoped(
                                    cb,
                                    err_rec.share(),
                                    &[(cv.as_ref(), err_rec)],
                                )
                            } else {
                                self.eval_block_scoped(cb, err_rec, &[])
                            }
                        } else {
                            Ok(Value::Nothing)
                        }
                    }
                    Err(other) => Err(other),
                }
            }
            ExprKind::Block(block) => self.eval_block_scoped(block, input.unwrap_or(Value::Nothing), &[]),
            ExprKind::RustCell { code } => self.eval_rust_cell(code.as_str(), input.unwrap_or(Value::Nothing), expr.span),
        }
    }

    fn eval_member(
        &mut self,
        value: &Value<'a>,
        member: &PathMember<'a>,
        span: Span,
    ) -> Result<Value<'a>, Control<'a>> {
        // A path can materialize a stream or column even when a subsequent
        // suffix selects just one cell. Account for intermediate values too.
        if let PathMember::Field { name, .. } = member {
            if let Value::Output(output) = value {
                self.charge_cells(output.chunks.len(), 1, span)?;
                match name.as_ref() {
                    "stdout" => self.charge_bytes(output.stdout_len(), span)?,
                    "stderr" => self.charge_bytes(output.stderr_len(), span)?,
                    "events" | "chunks" | "streams" => {
                        self.charge_cells(3, output.chunks.len(), span)?;
                        self.charge_bytes(output.stdout_len().saturating_add(output.stderr_len()), span)?;
                    }
                    _ => {}
                }
            } else if let Value::List(items) = value {
                self.charge_cells(items.len(), 1, span)?;
            }
        } else if let Value::Table(table) = value {
            self.charge_cells(table.ncols(), 1, span)?;
        }
        value.follow_member(member, span, self.alloc).map_err(Control::Error)
    }

    fn eval_var(&mut self, name: &str, span: Span) -> Result<Value<'a>, Control<'a>> {
        if name == "env" {
            self.charge_cells(self.state.env.len().saturating_add(1), 1, span)?;
            return Ok(Value::Record(self.state.env_record()));
        }
        if name == "in" {
            return Ok(self.current_input.share());
        }
        if name == "it" {
            if let Some(row) = &self.row_ctx {
                return Ok(row.share());
            }
        }
        if let Some(slot) = self.state.get_var(name) {
            return Ok(slot.value.share());
        }
        Err(Control::Error(ShellError::formatted(
            ErrorKind::Undefined, span, format_args!("undefined variable `${}`", name), self.alloc,
        )))
    }

    /// `base[]`: flatten one level and drop nulls (`Value::Nothing`).
    fn eval_flatten(&mut self, val: Value<'a>, span: Span) -> Result<Value<'a>, Control<'a>> {
        let alloc = self.alloc;
        // Host variables can contain a small shared DAG whose flattened rows
        // would exceed both the input's physical size and the output budget.
        let bytes = val.structure_bytes(span, alloc).map_err(Control::Error)?;
        self.charge_bytes(bytes.saturating_sub(VALUE_SLOT), span)?;
        match val {
            Value::Nothing => Ok(Value::List(PVec::new(alloc))),
            Value::List(items) => {
                let mut out = PVec::new(alloc);
                for item in items.iter() {
                    self.charge(1, span)?;
                    match item {
                        Value::Nothing => {}
                        Value::List(inner) => {
                            for v in inner.iter() {
                                self.charge(1, span)?;
                                if !matches!(v, Value::Nothing) {
                                    out.push(v.share());
                                }
                            }
                        }
                        Value::Table(t) => {
                            self.charge_cells(t.ncols(), t.nrows(), span)?;
                            for r in 0..t.nrows() {
                                self.charge(1, span)?;
                                out.push(Value::Record(t.require_row(r, span).map_err(Control::Error)?));
                            }
                        }
                        other => out.push(other.share()),
                    }
                }
                if let Some(tbl) = Table::try_from_list(&out, alloc) {
                    Ok(Value::Table(tbl))
                } else {
                    Ok(Value::List(out))
                }
            }
            Value::Table(t) => {
                self.charge_cells(t.ncols(), t.nrows(), span)?;
                let mut out = PVec::new(alloc);
                for r in 0..t.nrows() {
                    self.charge(1, span)?;
                    out.push(Value::Record(t.require_row(r, span).map_err(Control::Error)?));
                }
                Ok(Value::List(out))
            }
            Value::Record(r) => {
                let mut out = PVec::new(alloc);
                for (_, v) in r.iter() {
                    self.charge(1, span)?;
                    if !matches!(v, Value::Nothing) {
                        out.push(v.share());
                    }
                }
                Ok(Value::List(out))
            }
            other => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span, format_args!("cannot flatten {} with `[]`", other.type_name()), alloc,
                )))
            }
        }
    }

    /// `base[idx]` / `base[-1]` / `base[a..b]` / `base["key"]`.
    fn eval_index_slice(
        &mut self,
        val: Value<'a>,
        index: Value<'a>,
        span: Span,
    ) -> Result<Value<'a>, Control<'a>> {
        let alloc = self.alloc;
        let out_of_bounds = || Control::Error(ShellError::new(
            ErrorKind::IndexOutOfBounds, span, "index out of bounds", alloc,
        ));
        match index {
            Value::String(k) => {
                let member = PathMember::Field { name: k, optional: false };
                self.eval_member(&val, &member, span)
            }
            Value::Int(i) => {
                let resolve_idx = |len: usize| -> Result<usize, Control<'a>> {
                    let distance = Control::integer::<usize, _>(
                        i.unsigned_abs(), ErrorKind::IndexOutOfBounds, "index out of bounds", span, alloc,
                    )?;
                    let pos = if i < 0 { len.checked_sub(distance) } else { Some(distance) };
                    match pos {
                        Some(p) if p < len => Ok(p),
                        Some(_) | None => Err(out_of_bounds()),
                    }
                };
                match val {
                    Value::List(l) => {
                        let idx = resolve_idx(l.len())?;
                        l.get(idx).map(Share::share).ok_or_else(out_of_bounds)
                    }
                    Value::Table(t) => {
                        let idx = resolve_idx(t.nrows())?;
                        self.charge_cells(t.ncols(), 1, span)?;
                        t.require_row(idx, span).map(Value::Record).map_err(Control::Error)
                    }
                    Value::String(s) => {
                        self.charge_bytes(s.len(), span)?;
                        let len = s.as_ref().chars().count();
                        let idx = resolve_idx(len)?;
                        let ch = s.as_ref().chars().nth(idx).ok_or_else(out_of_bounds)?;
                        let mut buf = [0u8; 4];
                        Ok(Value::string(ch.encode_utf8(&mut buf), alloc))
                    }
                    other => {
                        Err(Control::Error(ShellError::formatted(
                            ErrorKind::Type, span, format_args!("cannot index {}", other.type_name()), alloc,
                        )))
                    }
                }
            }
            Value::Range(r) => {
                let clamp_bounds = |len: usize| -> (usize, usize) {
                    let n = i64::try_from(len).unwrap_or(i64::MAX);
                    let start_i = if r.start < 0 { (n + r.start).max(0) } else { r.start.min(n) };
                    let end_i = match r.end {
                        None => n,
                        Some(e) => {
                            let adj = if e < 0 { n + e } else { e };
                            let excl = if r.inclusive { adj.saturating_add(1) } else { adj };
                            excl.clamp(0, n)
                        }
                    };
                    let s = usize::try_from(start_i).unwrap_or(len);
                    let e = usize::try_from(end_i).unwrap_or(len).max(s);
                    (s, e)
                };
                match val {
                    Value::List(l) => {
                        let (s, e) = clamp_bounds(l.len());
                        let mut out = PVec::new(alloc);
                        for idx in s..e {
                            self.charge(1, span)?;
                            out.push(l.get(idx).ok_or_else(out_of_bounds)?.share());
                        }
                        Ok(Value::List(out))
                    }
                    Value::Table(t) => {
                        let (s, e) = clamp_bounds(t.nrows());
                        self.charge_cells(t.ncols(), e.saturating_sub(s).max(1), span)?;
                        let mut out = t.empty_like();
                        for idx in s..e {
                            self.charge(1, span)?;
                            out.try_push_record(&t.require_row(idx, span).map_err(Control::Error)?, span)
                                .map_err(Control::Error)?;
                        }
                        Ok(Value::Table(out))
                    }
                    Value::String(st) => {
                        self.charge_bytes(st.len(), span)?;
                        let len = st.as_ref().chars().count();
                        let (s, e) = clamp_bounds(len);
                        let start = st.chars().take(s).map(char::len_utf8).sum::<usize>();
                        let tail = st.as_ref().get(start..).ok_or_else(out_of_bounds)?;
                        let width = tail.chars().take(e.saturating_sub(s)).map(char::len_utf8).sum::<usize>();
                        Ok(Value::string(tail.get(..width).ok_or_else(out_of_bounds)?, alloc))
                    }
                    other => {
                        Err(Control::Error(ShellError::formatted(
                            ErrorKind::Type, span, format_args!("cannot slice {}", other.type_name()), alloc,
                        )))
                    }
                }
            }
            other => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span, format_args!("invalid index type {}", other.type_name()), alloc,
                )))
            }
        }
    }

    /// `base[source == null]` inline row/item filter predicate.
    fn eval_filter(
        &mut self,
        val: Value<'a>,
        pred: &Expr<'a>,
        span: Span,
    ) -> Result<Value<'a>, Control<'a>> {
        let alloc = self.alloc;
        match val {
            Value::Table(t) => {
                self.charge_cells(t.ncols(), t.nrows().max(1), span)?;
                let mut out = t.empty_like();
                for r in 0..t.nrows() {
                    self.charge(1, span)?;
                    let rec = t.require_row(r, span).map_err(Control::Error)?;
                    let keep = self.eval_expr_with_row(pred, Value::Record(rec.share()))?;
                    if keep.is_truthy() {
                        out.try_push_record(&rec, span).map_err(Control::Error)?;
                    }
                }
                Ok(Value::Table(out))
            }
            Value::List(items) => {
                let mut out = PVec::new(alloc);
                for value in items.iter() {
                    self.charge(1, span)?;
                    let item = value.share();
                    let keep = self.eval_expr_with_row(pred, item.share())?;
                    if keep.is_truthy() {
                        out.push(item);
                    }
                }
                Ok(Value::List(out))
            }
            other => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span, format_args!("cannot filter {} with `[...]`", other.type_name()), alloc,
                )))
            }
        }
    }

    /// `base.{name, ver: .version}` inline field/column pick & reshape.
    fn eval_project(
        &mut self,
        val: Value<'a>,
        fields: &[(ARc<'a, str>, Option<Expr<'a>>)],
        span: Span,
    ) -> Result<Value<'a>, Control<'a>> {
        let alloc = self.alloc;
        let eval_one_row = |this: &mut Self, row: Value<'a>| -> Result<Record<'a>, Control<'a>> {
            this.charge_cells(fields.len(), 1, span)?;
            let mut rec = Record::new(alloc);
            for (name, expr_opt) in fields {
                let v = match expr_opt {
                    Some(e) => this.eval_expr_with_row(e, row.share())?,
                    None => {
                        let member = PathMember::Field { name: name.share(), optional: true };
                        this.eval_member(&row, &member, span)?
                    }
                };
                rec.insert(name.share(), v);
            }
            Ok(rec)
        };

        match val {
            Value::Record(r) => Ok(Value::Record(eval_one_row(self, Value::Record(r))?)),
            Value::Table(t) => {
                self.charge_cells(t.ncols(), t.nrows(), span)?;
                self.charge_cells(fields.len(), 1, span)?;
                let mut cols = PVec::new(alloc);
                for (name, _) in fields {
                    cols.push(name.share());
                }
                let mut out = Table::new(cols, alloc);
                for r in 0..t.nrows() {
                    self.charge(1, span)?;
                    let row = Value::Record(t.require_row(r, span).map_err(Control::Error)?);
                    let projected = eval_one_row(self, row)?;
                    out.try_push_record(&projected, span).map_err(Control::Error)?;
                }
                Ok(Value::Table(out))
            }
            Value::List(items) => {
                self.charge_cells(fields.len(), 1, span)?;
                let mut cols = PVec::new(alloc);
                for (name, _) in fields {
                    cols.push(name.share());
                }
                let mut out = Table::new(cols, alloc);
                for value in items.iter() {
                    self.charge(1, span)?;
                    let item = value.share();
                    let projected = eval_one_row(self, item)?;
                    out.try_push_record(&projected, span).map_err(Control::Error)?;
                }
                Ok(Value::Table(out))
            }
            other => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span, format_args!("cannot project {} with `.{{...}}`", other.type_name()), alloc,
                )))
            }
        }
    }

    fn eval_unary(&self, op: UnaryOp, val: Value<'a>, span: Span) -> Result<Value<'a>, Control<'a>> {
        let alloc = self.alloc;
        match op {
            UnaryOp::Not => Ok(Value::Bool(!val.is_truthy())),
            UnaryOp::Neg => match val {
                Value::Int(n) => n.checked_neg().map(Value::Int).ok_or_else(|| {
                    Control::Error(ShellError::new(ErrorKind::Overflow, span, "integer negation overflow", alloc))
                }),
                Value::Float(f) => Ok(Value::Float(-f)),
                Value::Size(Bytes(n)) => n.checked_neg().map(|x| Value::Size(Bytes(x))).ok_or_else(|| {
                    Control::Error(ShellError::new(ErrorKind::Overflow, span, "size negation overflow", alloc))
                }),
                Value::Duration(Nanos(n)) => n.checked_neg().map(|x| Value::Duration(Nanos(x))).ok_or_else(|| {
                    Control::Error(ShellError::new(ErrorKind::Overflow, span, "duration negation overflow", alloc))
                }),
                other => {
                    Err(Control::Error(ShellError::formatted(
                        ErrorKind::Type, span, format_args!("cannot negate {}", other.type_name()), alloc,
                    )))
                }
            },
        }
    }

    pub(crate) fn eval_binary_val(
        &mut self,
        op: BinaryOp,
        lhs: Value<'a>,
        rhs: Value<'a>,
        span: Span,
    ) -> Result<Value<'a>, Control<'a>> {
        let alloc = self.alloc;
        // Host-supplied variables can reach recursive equality without a constructor.
        if matches!(op, BinaryOp::Eq | BinaryOp::Ne | BinaryOp::In | BinaryOp::NotIn) {
            for value in [&lhs, &rhs] {
                if matches!(value, Value::List(_) | Value::Record(_) | Value::Table(_)) {
                    value.check_structure(span, alloc).map_err(Control::Error)?;
                }
            }
        }
        match op {
            BinaryOp::Add => match (lhs, rhs) {
                (Value::Int(a), Value::Int(b)) => a.checked_add(b).map(Value::Int).ok_or_else(|| {
                    Control::Error(ShellError::new(ErrorKind::Overflow, span, "integer addition overflow", alloc))
                }),
                (Value::Float(a), Value::Float(b)) => Ok(Value::Float(a + b)),
                (Value::Int(a), Value::Float(b)) => Ok(Value::Float(int_float(a) + b)),
                (Value::Float(a), Value::Int(b)) => Ok(Value::Float(a + int_float(b))),
                (Value::Size(Bytes(a)), Value::Size(Bytes(b))) => {
                    a.checked_add(b).map(|x| Value::Size(Bytes(x))).ok_or_else(|| {
                        Control::Error(ShellError::new(ErrorKind::Overflow, span, "size addition overflow", alloc))
                    })
                }
                (Value::Duration(Nanos(a)), Value::Duration(Nanos(b))) => {
                    a.checked_add(b).map(|x| Value::Duration(Nanos(x))).ok_or_else(|| {
                        Control::Error(ShellError::new(ErrorKind::Overflow, span, "duration addition overflow", alloc))
                    })
                }
                (Value::Date(dt), Value::Duration(Nanos(d)))
                | (Value::Duration(Nanos(d)), Value::Date(dt)) => dt
                    .utc_ns
                    .checked_add(d)
                    .map(|ns| Value::Date(DateTime { utc_ns: ns, offset_secs: dt.offset_secs }))
                    .ok_or_else(|| {
                        Control::Error(ShellError::new(ErrorKind::Overflow, span, "datetime overflow", alloc))
                    }),
                (Value::String(a), Value::String(b)) => {
                    self.charge_bytes(a.len().saturating_add(b.len()), span)?;
                    Ok(with alloc = alloc { concat_text(a.as_ref(), b.as_ref()) })
                }
                (Value::List(a), Value::List(b)) => self.concat_lists(a, b, span),
                (a, b) => binary_type_err("+", &a, &b, span, alloc),
            },
            BinaryOp::Sub => match (lhs, rhs) {
                (Value::Int(a), Value::Int(b)) => a.checked_sub(b).map(Value::Int).ok_or_else(|| {
                    Control::Error(ShellError::new(ErrorKind::Overflow, span, "integer subtraction overflow", alloc))
                }),
                (Value::Float(a), Value::Float(b)) => Ok(Value::Float(a - b)),
                (Value::Int(a), Value::Float(b)) => Ok(Value::Float(int_float(a) - b)),
                (Value::Float(a), Value::Int(b)) => Ok(Value::Float(a - int_float(b))),
                (Value::Size(Bytes(a)), Value::Size(Bytes(b))) => {
                    a.checked_sub(b).map(|x| Value::Size(Bytes(x))).ok_or_else(|| {
                        Control::Error(ShellError::new(ErrorKind::Overflow, span, "size subtraction overflow", alloc))
                    })
                }
                (Value::Duration(Nanos(a)), Value::Duration(Nanos(b))) => {
                    a.checked_sub(b).map(|x| Value::Duration(Nanos(x))).ok_or_else(|| {
                        Control::Error(ShellError::new(ErrorKind::Overflow, span, "duration subtraction overflow", alloc))
                    })
                }
                (Value::Date(dt), Value::Duration(Nanos(d))) => dt
                    .utc_ns
                    .checked_sub(d)
                    .map(|ns| Value::Date(DateTime { utc_ns: ns, offset_secs: dt.offset_secs }))
                    .ok_or_else(|| {
                        Control::Error(ShellError::new(ErrorKind::Overflow, span, "datetime overflow", alloc))
                    }),
                (Value::Date(a), Value::Date(b)) => a
                    .utc_ns
                    .checked_sub(b.utc_ns)
                    .map(|ns| Value::Duration(Nanos(ns)))
                    .ok_or_else(|| {
                        Control::Error(ShellError::new(ErrorKind::Overflow, span, "duration overflow", alloc))
                    }),
                (a, b) => binary_type_err("-", &a, &b, span, alloc),
            },
            BinaryOp::Mul => match (lhs, rhs) {
                (Value::Int(a), Value::Int(b)) => a.checked_mul(b).map(Value::Int).ok_or_else(|| {
                    Control::Error(ShellError::new(ErrorKind::Overflow, span, "integer multiplication overflow", alloc))
                }),
                (Value::Float(a), Value::Float(b)) => Ok(Value::Float(a * b)),
                (Value::Int(a), Value::Float(b)) => Ok(Value::Float(int_float(a) * b)),
                (Value::Float(a), Value::Int(b)) => Ok(Value::Float(a * int_float(b))),
                (Value::Size(Bytes(a)), Value::Int(b)) | (Value::Int(b), Value::Size(Bytes(a))) => {
                    a.checked_mul(b).map(|x| Value::Size(Bytes(x))).ok_or_else(|| {
                        Control::Error(ShellError::new(ErrorKind::Overflow, span, "size multiplication overflow", alloc))
                    })
                }
                (Value::Size(Bytes(a)), Value::Float(b))
                | (Value::Float(b), Value::Size(Bytes(a))) => {
                    let n = scale_unit(a, b, span, alloc, |x, y| x * y)?;
                    Ok(Value::Size(Bytes(n)))
                }
                (Value::Duration(Nanos(a)), Value::Int(b))
                | (Value::Int(b), Value::Duration(Nanos(a))) => {
                    a.checked_mul(b).map(|x| Value::Duration(Nanos(x))).ok_or_else(|| {
                        Control::Error(ShellError::new(ErrorKind::Overflow, span, "duration multiplication overflow", alloc))
                    })
                }
                (Value::Duration(Nanos(a)), Value::Float(b))
                | (Value::Float(b), Value::Duration(Nanos(a))) => {
                    let n = scale_unit(a, b, span, alloc, |x, y| x * y)?;
                    Ok(Value::Duration(Nanos(n)))
                }
                (Value::String(s), Value::Int(n)) => {
                    if n <= 0 || s.is_empty() {
                        return Ok(Value::string("", alloc));
                    }
                    let count: usize = Control::integer(n, ErrorKind::Budget, "repeat count too large", span, alloc)?;
                    let total = s.len().saturating_mul(count);
                    if total > MAX_STRING_REPEAT {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::Budget,
                            span,
                            "repeated string exceeds memory budget",
                            alloc,
                        )));
                    }
                    self.charge_bytes(total, span)?;
                    let mut out = Scoped::new(with alloc = alloc { String::with_capacity(total.min(MAX_STRING_REPEAT)) }, alloc);
                    for _ in 0..count {
                        self.charge(1, span)?;
                        with alloc = alloc { out.inner_mut().push_str(s.as_ref()); }
                    }
                    Ok(Value::string(out.as_str(), alloc))
                }
                (a, b) => binary_type_err("*", &a, &b, span, alloc),
            },
            BinaryOp::Div => match (lhs, rhs) {
                (Value::Int(a), Value::Int(b)) => {
                    if b == 0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "division by zero",
                            alloc,
                        )));
                    }
                    Ok(Value::Float(int_float(a) / int_float(b)))
                }
                (Value::Float(a), Value::Float(b)) => {
                    if b == 0.0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "division by zero",
                            alloc,
                        )));
                    }
                    Ok(Value::Float(a / b))
                }
                (Value::Int(a), Value::Float(b)) => {
                    if b == 0.0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "division by zero",
                            alloc,
                        )));
                    }
                    Ok(Value::Float(int_float(a) / b))
                }
                (Value::Float(a), Value::Int(b)) => {
                    if b == 0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "division by zero",
                            alloc,
                        )));
                    }
                    Ok(Value::Float(a / int_float(b)))
                }
                (Value::Size(Bytes(a)), Value::Int(b)) => {
                    if b == 0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "division by zero",
                            alloc,
                        )));
                    }
                    a.checked_div(b).map(|q| Value::Size(Bytes(q))).ok_or_else(|| {
                        Control::Error(ShellError::new(ErrorKind::Overflow, span, "division overflow", alloc))
                    })
                }
                (Value::Size(Bytes(a)), Value::Float(b)) => {
                    if b == 0.0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "division by zero",
                            alloc,
                        )));
                    }
                    let n = scale_unit(a, b, span, alloc, |x, y| x / y)?;
                    Ok(Value::Size(Bytes(n)))
                }
                (Value::Size(Bytes(a)), Value::Size(Bytes(b))) => {
                    if b == 0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "division by zero",
                            alloc,
                        )));
                    }
                    Ok(Value::Float(int_float(a) / int_float(b)))
                }
                (Value::Duration(Nanos(a)), Value::Int(b)) => {
                    if b == 0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "division by zero",
                            alloc,
                        )));
                    }
                    a.checked_div(b).map(|q| Value::Duration(Nanos(q))).ok_or_else(|| {
                        Control::Error(ShellError::new(ErrorKind::Overflow, span, "division overflow", alloc))
                    })
                }
                (Value::Duration(Nanos(a)), Value::Float(b)) => {
                    if b == 0.0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "division by zero",
                            alloc,
                        )));
                    }
                    let n = scale_unit(a, b, span, alloc, |x, y| x / y)?;
                    Ok(Value::Duration(Nanos(n)))
                }
                (Value::Duration(Nanos(a)), Value::Duration(Nanos(b))) => {
                    if b == 0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "division by zero",
                            alloc,
                        )));
                    }
                    Ok(Value::Float(int_float(a) / int_float(b)))
                }
                (a, b) => binary_type_err("/", &a, &b, span, alloc),
            },
            BinaryOp::FloorDiv => match (lhs, rhs) {
                (Value::Int(a), Value::Int(b)) => floor_quotient(a, b, span, alloc).map(Value::Int),
                (Value::Float(a), Value::Float(b)) => {
                    if b == 0.0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "division by zero",
                            alloc,
                        )));
                    }
                    Ok(Value::Float(f64_floor(a / b)))
                }
                (Value::Int(a), Value::Float(b)) => {
                    if b == 0.0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "division by zero",
                            alloc,
                        )));
                    }
                    Ok(Value::Float(f64_floor(int_float(a) / b)))
                }
                (Value::Float(a), Value::Int(b)) => {
                    if b == 0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "division by zero",
                            alloc,
                        )));
                    }
                    Ok(Value::Float(f64_floor(a / int_float(b))))
                }
                (Value::Size(Bytes(a)), Value::Int(b)) => {
                    floor_quotient(a, b, span, alloc).map(|q| Value::Size(Bytes(q)))
                }
                (Value::Duration(Nanos(a)), Value::Int(b)) => {
                    floor_quotient(a, b, span, alloc).map(|q| Value::Duration(Nanos(q)))
                }
                (a, b) => binary_type_err("//", &a, &b, span, alloc),
            },
            BinaryOp::Mod => match (lhs, rhs) {
                (Value::Int(a), Value::Int(b)) => {
                    if b == 0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "modulo by zero",
                            alloc,
                        )));
                    }
                    a.checked_rem(b).map(Value::Int).ok_or_else(|| {
                        Control::Error(ShellError::new(ErrorKind::Overflow, span, "modulo overflow", alloc))
                    })
                }
                (Value::Float(a), Value::Float(b)) => {
                    if b == 0.0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "modulo by zero",
                            alloc,
                        )));
                    }
                    Ok(Value::Float(a % b))
                }
                (Value::Int(a), Value::Float(b)) => {
                    if b == 0.0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "modulo by zero",
                            alloc,
                        )));
                    }
                    Ok(Value::Float(int_float(a) % b))
                }
                (Value::Float(a), Value::Int(b)) => {
                    if b == 0 {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::DivisionByZero,
                            span,
                            "modulo by zero",
                            alloc,
                        )));
                    }
                    Ok(Value::Float(a % int_float(b)))
                }
                (a, b) => binary_type_err("mod", &a, &b, span, alloc),
            },
            BinaryOp::Pow => match (lhs, rhs) {
                (Value::Int(a), Value::Int(b)) => {
                    if b >= 0 {
                        let exp: u32 = Control::integer(b, ErrorKind::Overflow, "exponent overflow", span, alloc)?;
                        a.checked_pow(exp).map(Value::Int).ok_or_else(|| {
                            Control::Error(ShellError::new(ErrorKind::Overflow, span, "power overflow", alloc))
                        })
                    } else {
                        Ok(Value::Float(f64_powi(int_float(a), b)))
                    }
                }
                (Value::Float(a), Value::Float(b)) => Ok(Value::Float(f64_powf(a, b))),
                (Value::Int(a), Value::Float(b)) => Ok(Value::Float(f64_powf(int_float(a), b))),
                (Value::Float(a), Value::Int(b)) => Ok(Value::Float(f64_powi(a, b))),
                (a, b) => binary_type_err("**", &a, &b, span, alloc),
            },
            BinaryOp::Eq => Ok(Value::Bool(lhs == rhs)),
            BinaryOp::Ne => Ok(Value::Bool(lhs != rhs)),
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let (symbol, ordering, invert) = if op == BinaryOp::Lt {
                    ("<", Ordering::Less, false)
                } else if op == BinaryOp::Le {
                    ("<=", Ordering::Greater, true)
                } else if op == BinaryOp::Gt {
                    (">", Ordering::Greater, false)
                } else {
                    (">=", Ordering::Less, true)
                };
                let Some(ord) = lhs.compare(&rhs) else {
                    return binary_type_err(symbol, &lhs, &rhs, span, alloc);
                };
                Ok(Value::Bool((ord == ordering) != invert))
            }
            BinaryOp::RegexMatch | BinaryOp::RegexNotMatch => {
                let (Some(text), Some(pat)) = (lhs.as_str(), rhs.as_str()) else {
                    return binary_type_err(
                        if op == BinaryOp::RegexMatch { "=~" } else { "!~" },
                        &lhs,
                        &rhs,
                        span,
                        alloc,
                    );
                };
                // A byte of pattern can become a full regex term, even on empty
                // text. Bound the compiled representation separately from DP work.
                if pat.len() > MAX_ITEMS {
                    return Err(Control::Error(ShellError::new(
                        ErrorKind::Budget, span, "pattern too large", alloc,
                    )));
                }
                self.charge_bytes(text.len().max(1).saturating_mul(pat.len().max(1)), span)?;
                let matched = with alloc = alloc { match_pattern_str(text, pat, span) }?;
                Ok(Value::Bool(if op == BinaryOp::RegexMatch { matched } else { !matched }))
            }
            BinaryOp::In | BinaryOp::NotIn => {
                let found = match &rhs {
                    Value::List(items) => {
                        let mut hit = false;
                        for item in items.iter() {
                            self.charge(1, span)?;
                            if item == &lhs {
                                hit = true;
                                break;
                            }
                        }
                        hit
                    }
                    Value::Record(rec) => match lhs.as_str() {
                        Some(k) => rec.contains_key(k),
                        None => false,
                    },
                    Value::Table(t) => match &lhs {
                        Value::String(k) => t.col_index(k.as_ref()).is_some(),
                        Value::Record(r) => {
                            let mut hit = false;
                            for row in 0..t.nrows() {
                                self.charge(1, span)?;
                                self.charge_cells(t.ncols(), 1, span)?;
                                if &t.require_row(row, span).map_err(Control::Error)? == r {
                                    hit = true;
                                    break;
                                }
                            }
                            hit
                        }
                        Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                        | Value::Path { .. } | Value::Size(_) | Value::Duration(_) | Value::Date(_)
                        | Value::Range(_) | Value::Binary(_) | Value::Output(_) | Value::List(_)
                        | Value::Table(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_) => false,
                    },
                    Value::String(haystack) => match lhs.as_str() {
                        Some(needle) => haystack.as_ref().contains(needle),
                        None => return binary_type_err("in", &lhs, &rhs, span, alloc),
                    },
                    Value::Range(r) => match lhs.as_int() {
                        Some(n) => {
                            if r.step == 0 {
                                false
                            } else if r.step > 0 {
                                let after_start = n >= r.start;
                                let before_end = match r.end {
                                    None => true,
                                    Some(e) => if r.inclusive { n <= e } else { n < e },
                                };
                                after_start && before_end && (n.abs_diff(r.start) % r.step.unsigned_abs() == 0)
                            } else {
                                let after_start = n <= r.start;
                                let before_end = match r.end {
                                    None => true,
                                    Some(e) => if r.inclusive { n >= e } else { n > e },
                                };
                                after_start && before_end && (n.abs_diff(r.start) % r.step.unsigned_abs() == 0)
                            }
                        }
                        None => false,
                    },
                    Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                    | Value::Path { .. } | Value::Size(_) | Value::Duration(_) | Value::Date(_)
                    | Value::Binary(_) | Value::Output(_) | Value::Closure(_) | Value::CellPath(_)
                    | Value::Error(_) => return binary_type_err("in", &lhs, &rhs, span, alloc),
                };
                Ok(Value::Bool(if op == BinaryOp::In { found } else { !found }))
            }
            BinaryOp::StartsWith => match (lhs.as_str(), rhs.as_str()) {
                (Some(a), Some(b)) => Ok(Value::Bool(a.starts_with(b))),
                (None, Some(_) | None) | (Some(_), None) => binary_type_err("starts-with", &lhs, &rhs, span, alloc),
            },
            BinaryOp::EndsWith => match (lhs.as_str(), rhs.as_str()) {
                (Some(a), Some(b)) => Ok(Value::Bool(a.ends_with(b))),
                (None, Some(_) | None) | (Some(_), None) => binary_type_err("ends-with", &lhs, &rhs, span, alloc),
            },
            BinaryOp::Append => match (lhs, rhs) {
                (Value::List(a), Value::List(b)) => self.concat_lists(a, b, span),
                (Value::List(mut a), val) => {
                    if a.len() >= MAX_ITEMS {
                        return Err(Control::Error(ShellError::new(ErrorKind::Budget, span, "list too long", alloc)));
                    }
                    a.push(val);
                    Ok(Value::List(a))
                }
                (Value::Table(mut a), Value::Table(b)) => {
                    if !b.is_empty() {
                        let new_cols = b.columns.iter().filter(|key| a.col_index(key.as_ref()).is_none()).count();
                        self.charge_cells(new_cols, a.nrows(), span)?;
                        self.charge_cells(a.ncols().saturating_add(new_cols), b.nrows(), span)?;
                    }
                    for r in 0..b.nrows() {
                        self.charge(1, span)?;
                        a.try_push_record(&b.require_row(r, span).map_err(Control::Error)?, span)
                            .map_err(Control::Error)?;
                    }
                    Ok(Value::Table(a))
                }
                (Value::Table(mut a), Value::Record(r)) => {
                    let new_cols = r.iter().filter(|(key, _)| a.col_index(key).is_none()).count();
                    self.charge_cells(new_cols, a.nrows(), span)?;
                    self.charge_cells(a.ncols().saturating_add(new_cols), 1, span)?;
                    a.try_push_record(&r, span).map_err(Control::Error)?;
                    Ok(Value::Table(a))
                }
                (Value::String(a), Value::String(b)) => {
                    self.charge_bytes(a.len().saturating_add(b.len()), span)?;
                    Ok(with alloc = alloc { concat_text(a.as_ref(), b.as_ref()) })
                }
                (Value::Binary(a), Value::Binary(b)) => {
                    self.charge_bytes(a.len().saturating_add(b.len()), span)?;
                    with alloc = alloc {
                        let mut out = Scoped::new(Vec::with_capacity(a.len().saturating_add(b.len()).min(MAX_BYTES)), alloc);
                        out.inner_mut().extend_from_slice(a.as_ref());
                        out.inner_mut().extend_from_slice(b.as_ref());
                        Ok(Value::binary(out.as_slice(), alloc))
                    }
                }
                (a, b) => binary_type_err("++", &a, &b, span, alloc),
            },
            BinaryOp::And => Ok(Value::Bool(lhs.is_truthy() && rhs.is_truthy())),
            BinaryOp::Or => Ok(Value::Bool(lhs.is_truthy() || rhs.is_truthy())),
            BinaryOp::Xor => Ok(Value::Bool(lhs.is_truthy() ^ rhs.is_truthy())),
        }
    }

    fn concat_lists(
        &mut self,
        mut a: PVec<'a, Value<'a>>,
        b: PVec<'a, Value<'a>>,
        span: Span,
    ) -> Result<Value<'a>, Control<'a>> {
        if a.len().saturating_add(b.len()) > MAX_ITEMS {
            return Err(Control::Error(ShellError::new(ErrorKind::Budget, span, "list too long", self.alloc)));
        }
        self.charge_cells(b.len(), 1, span)?;
        for item in b.iter() {
            a.push(item.share());
        }
        Ok(Value::List(a))
    }

    fn match_pattern(
        &mut self,
        pat: &Pattern<'a>,
        val: &Value<'a>,
        span: Span,
    ) -> Result<Option<Option<(ARc<'a, str>, Value<'a>)>>, Control<'a>> {
        self.charge(1, span)?;
        match pat {
            Pattern::Wildcard => Ok(Some(None)),
            Pattern::Binding(name) => Ok(Some(Some((name.share(), val.share())))),
            Pattern::Literal(expr) => {
                let lit = self.eval_expr_inner(expr, None, false)?;
                if &lit == val { Ok(Some(None)) } else { Ok(None) }
            }
            Pattern::Range { start, end, inclusive } => {
                let matched = match val.as_int() {
                    Some(n) => {
                        if *inclusive {
                            n >= *start && n <= *end
                        } else {
                            n >= *start && n < *end
                        }
                    }
                    None => false,
                };
                if matched { Ok(Some(None)) } else { Ok(None) }
            }
            Pattern::Or(pats) => {
                for p in pats {
                    self.enter_eval(span)?;
                    let matched = self.match_pattern(p, val, span);
                    self.eval_depth -= 1;
                    if let Some(b) = matched? {
                        return Ok(Some(b));
                    }
                }
                Ok(None)
            }
        }
    }

    fn eval_callable_body(&mut self, body: &Block<'a>) -> Result<Value<'a>, Control<'a>> {
        let mut last = Value::Nothing;
        for stmt in &body.stmts {
            match self.eval_stmt(stmt, false, None) {
                Ok(v) => last = v,
                Err(Control::Return(v)) => return Ok(v),
                Err(ctrl) => return Err(ctrl),
            }
        }
        Ok(last)
    }

    pub(crate) fn invoke_closure(
        &mut self,
        closure: &ClosureData<'a>,
        args: &[Value<'a>],
        input: Value<'a>,
        span: Span,
    ) -> Result<Value<'a>, Control<'a>> {
        let alloc = self.alloc;
        self.charge_cells(closure.captured.len().saturating_add(closure.params.as_slice().len()), 1, span)?;
        let saved_vars = self.state.vars.fork();
        let saved_input = core::mem::replace(&mut self.current_input, input.share());
        let next_row = if closure.params.as_slice().is_empty() && !matches!(input, Value::Nothing) {
            Some(input.share())
        } else {
            None
        };
        let saved_row = core::mem::replace(&mut self.row_ctx, next_row);

        // Build lexical closure environment from captured snapshot + parameter bindings.
        let mut c_vars = PMap::new(alloc);
        closure.captured.for_each(&mut |k, v| {
            c_vars.insert(k.share(), VarSlot { value: v.share(), mutable: false });
        });
        for (i, pname) in closure.params.as_slice().iter().enumerate() {
            let v = args.get(i).map(Share::share).unwrap_or(Value::Nothing);
            c_vars.insert(pname.share(), VarSlot { value: v, mutable: false });
        }
        self.state.vars = c_vars;

        let res = self.eval_callable_body(&closure.body);
        self.state.vars = saved_vars;
        self.current_input = saved_input;
        self.row_ctx = saved_row;
        let value = res?;
        value.check_structure(span, alloc).map_err(Control::Error)?;
        Ok(value)
    }

    fn eval_call(
        &mut self,
        call: &CallExpr<'a>,
        input: Option<Value<'a>>,
        interactive_tail: bool,
    ) -> Result<Value<'a>, Control<'a>> {
        let alloc = self.alloc;
        self.charge_cells(call.args.as_slice().len(), 1, call.head_span)?;
        if !call.forced_external {
            // 1. Check aliases.
            if let Some(expansion) = self.state.aliases.get(call.head.as_ref()).map(Share::share) {
                return self.eval_alias(expansion.as_ref(), call, input, interactive_tail);
            }
            // 2. Check user `def`s.
            if let Some(def) = self.state.defs.get(call.head.as_ref()).map(Share::share) {
                return self.invoke_def(&def, call, input.unwrap_or(Value::Nothing));
            }
            // 3. Check builtins.
            let value = input.as_ref().map(Share::share).unwrap_or(Value::Nothing);
            if let Some(val) = dispatch_builtin(self, call, value)? {
                return Ok(val);
            }
        }

        // 4. External process execution via `Request::SpawnExternal`.
        let mut ext_args = Scoped::new(with alloc = alloc { Vec::with_capacity(call.args.as_slice().len().min(MAX_ITEMS)) }, alloc);
        for arg in &call.args {
            match arg {
                CallArg::Positional(e) => {
                    let v = self.eval_expr_inner(e, None, false)?;
                    let arg = with alloc = alloc { value_to_ext_arg(&v, e.span) }?;
                    self.charge_bytes(arg.as_str().len(), e.span)?;
                    with alloc = alloc { ext_args.inner_mut().push(arg); }
                }
                CallArg::Flag { name, short, value, .. } => {
                    let prefix = if *short { "-" } else { "--" };
                    let flag_bytes = prefix.len().saturating_add(name.len());
                    if value.is_none() {
                        self.charge_bytes(flag_bytes, call.head_span)?;
                    }
                    let mut flag = with alloc = alloc {
                        let mut flag = Scoped::new(String::from_str(prefix), alloc);
                        flag.inner_mut().push_str(name.as_ref());
                        flag
                    };
                    // Only an attached `=value` populates this field. A separate
                    // argument remains positional, including after an alias expansion.
                    if let Some(ve) = value {
                        let v = self.eval_expr_inner(ve, None, false)?;
                        let arg = with alloc = alloc { value_to_ext_arg(&v, ve.span) }?;
                        self.charge_bytes(flag_bytes.saturating_add(1).saturating_add(arg.as_str().len()), ve.span)?;
                        with alloc = alloc {
                            flag.inner_mut().push('=');
                            flag.inner_mut().push_str(arg.as_str());
                        }
                    }
                    with alloc = alloc { ext_args.inner_mut().push(flag); }
                }
            }
        }

        let stdin = match input.as_ref() {
            None => None,
            Some(Value::Nothing) => Some(Scoped::new(Vec::new(), alloc)),
            Some(Value::Binary(b)) => {
                self.charge_bytes(b.len(), call.head_span)?;
                Some(Scoped::new(with alloc = alloc { Vec::from_slice(b.as_ref()) }, alloc))
            }
            Some(Value::Output(o)) => {
                self.charge_bytes(o.stdout_len(), call.head_span)?;
                Some(o.stdout_bytes(alloc))
            }
            Some(Value::String(s)) => {
                self.charge_bytes(s.len(), call.head_span)?;
                Some(Scoped::new(with alloc = alloc { Vec::from_slice(s.as_bytes()) }, alloc))
            }
            Some(other) => {
                let text = to_text_string(other, call.head_span, alloc).map_err(Control::Error)?;
                self.charge_bytes(text.as_str().len(), call.head_span)?;
                Some(Scoped::new(with alloc = alloc { Vec::from_slice(text.as_str().as_bytes()) }, alloc))
            }
        };

        self.charge_bytes(call.head.len().saturating_add(self.state.cwd.len()), call.head_span)?;
        self.charge_cells(self.state.env.len(), 1, call.head_span)?;
        let mut env_pairs = Scoped::new(with alloc = alloc { Vec::with_capacity(self.state.env.len().min(MAX_ITEMS)) }, alloc);
        with alloc = alloc { self.state.env.collect_entries(env_pairs.inner_mut()); }
        let env_bytes = env_pairs.as_slice().iter().fold(0usize, |n, (key, value)| {
            n.saturating_add(key.len()).saturating_add(value.len())
        });
        self.charge_bytes(env_bytes, call.head_span)?;
        env_pairs.as_mut_slice().sort_unstable_by(|a, b| a.0.as_ref().cmp(b.0.as_ref()));

        // The PTY consumes terminal input. A pipeline must deliver its own stdin,
        // even when it supplies zero bytes to the final stage.
        let mode = if interactive_tail && stdin.is_none() {
            ExternalMode::Interactive
        } else {
            ExternalMode::Capture
        };

        let req = Request::SpawnExternal {
            program: Scoped::new(with alloc = alloc { String::from_str(call.head.as_ref()) }, alloc),
            args: ext_args,
            cwd: Scoped::new(with alloc = alloc { String::from_str(self.state.cwd.as_ref()) }, alloc),
            env: env_pairs,
            stdin,
            mode,
            forced_external: call.forced_external,
        };
        let ans = self.request(req, call.head_span)?;
        let Answer::External(res) = ans else {
            return Err(Control::Error(ShellError::new(
                ErrorKind::External,
                call.head_span,
                "unexpected host answer for external command",
                alloc,
            )));
        };

        self.state.last_exit = res.exit_code;
        self.external_exit_set = true;

        if res.interactive {
            self.terminal_passthrough = true;
            return Ok(Value::Nothing);
        }

        Ok(res.into_output(alloc))
    }

    fn eval_alias(
        &mut self,
        expansion: &str,
        call: &CallExpr<'a>,
        input: Option<Value<'a>>,
        interactive_tail: bool,
    ) -> Result<Value<'a>, Control<'a>> {
        let alloc = self.alloc;
        // Each alias call already holds an eval depth slot. Additionally debit
        // reparsed source and cloned argument subtrees across the entire pass.
        let bytes = call.args.as_slice().iter().fold(expansion.len(), |n, arg| {
            let span = match arg {
                CallArg::Positional(e) => e.span,
                CallArg::Flag { span, value: Some(e), .. } => span.merge(e.span),
                CallArg::Flag { span, value: None, .. } => *span,
            };
            n.saturating_add(usize::try_from(span.len()).unwrap_or(usize::MAX).max(1))
        });
        self.alias_bytes_left = self.alias_bytes_left.checked_sub(bytes).ok_or_else(|| {
            Control::Error(ShellError::new(
                ErrorKind::Budget, call.head_span, "alias expansion budget exceeded", alloc,
            ))
        })?;
        self.charge_bytes(bytes, call.head_span)?;
        let mut parsed = crate::parse::parse(expansion, alloc).map_err(Control::Error)?;
        // Append invocation args onto the expanded head call if applicable.
        if !call.args.as_slice().is_empty() {
            if let [Stmt::Expr(expr)] = parsed.stmts.as_mut_slice() {
                if let ExprKind::Call(target) = &mut expr.kind {
                    for arg in &call.args {
                        with alloc = alloc { target.args.inner_mut().push(arg.clone()); }
                    }
                } else if let ExprKind::Pipeline(stages) = &mut expr.kind {
                    if let Some(first) = stages.as_mut_slice().first_mut() {
                        if let ExprKind::Call(target) = &mut first.kind {
                            for arg in &call.args {
                                with alloc = alloc { target.args.inner_mut().push(arg.clone()); }
                            }
                        }
                    }
                }
            }
        }
        let mut last = Value::Nothing;
        let n = parsed.stmts.as_slice().len();
        for (i, stmt) in parsed.stmts.as_slice().iter().enumerate() {
            last = match stmt {
                Stmt::Expr(e) => self.eval_expr_inner(
                    e,
                    if i == 0 { input.as_ref().map(Share::share) } else { None },
                    interactive_tail && i + 1 == n,
                ),
                other @ (Stmt::Let { .. } | Stmt::Assign { .. } | Stmt::Def { .. }
                | Stmt::Alias { .. } | Stmt::For { .. } | Stmt::While { .. } | Stmt::Loop { .. }
                | Stmt::Break(_) | Stmt::Continue(_) | Stmt::Return { .. }) => self.eval_stmt(other, false, None),
            }?;
        }
        Ok(last)
    }

    fn invoke_def(
        &mut self,
        def: &DefData<'a>,
        call: &CallExpr<'a>,
        input: Value<'a>,
    ) -> Result<Value<'a>, Control<'a>> {
        let alloc = self.alloc;

        // Evaluate all call arguments in the caller's scope before entering the callee.
        let mut pos_vals = Scoped::new(Vec::new(), alloc);
        let mut flag_vals = Scoped::new(Vec::new(), alloc);
        let mut arg_i = 0usize;
        while let Some(arg) = call.args.as_slice().get(arg_i) {
            match arg {
                CallArg::Positional(e) => {
                    let v = self.eval_expr_inner(e, None, false)?;
                    with alloc = alloc { pos_vals.inner_mut().push((v, e.span)); }
                    arg_i += 1;
                }
                CallArg::Flag { name, short, value, span } => {
                    let takes_val = def.params.as_slice().iter().any(|p| {
                        p.kind == ParamKind::Named
                            && if *short {
                                p.short.is_some_and(|ch| {
                                    let mut buf = [0u8; 4];
                                    name.as_ref() == ch.encode_utf8(&mut buf)
                                })
                            } else {
                                name.as_ref() == p.name.as_ref()
                            }
                    });
                    let v = match value {
                        Some(ve) => Some(self.eval_expr_inner(ve, None, false)?),
                        None if takes_val => {
                            if let Some(CallArg::Positional(next_e)) = call.args.as_slice().get(arg_i + 1) {
                                arg_i += 1;
                                Some(self.eval_expr_inner(next_e, None, false)?)
                            } else {
                                None
                            }
                        }
                        None => None,
                    };
                    with alloc = alloc { flag_vals.inner_mut().push((name.share(), *short, v, *span)); }
                    arg_i += 1;
                }
            }
        }

        let mut callee_vars = PMap::new(alloc);
        let mut pos_idx = 0usize;
        for param in &def.params {
            let bound = match param.kind {
                ParamKind::Positional => {
                    if let Some((v, _)) = pos_vals.as_slice().get(pos_idx) {
                        pos_idx += 1;
                        v.share()
                    } else if let Some(default_expr) = &param.default {
                        self.eval_expr_inner(default_expr, None, false)?
                    } else {
                        return Err(Control::Error(ShellError::formatted(
                            ErrorKind::Arity, call.head_span, format_args!("missing required argument `{}` for `{}`", param.name.as_ref(), def.name.as_ref()), alloc,
                        )));
                    }
                }
                ParamKind::OptionalPositional => {
                    if let Some((v, _)) = pos_vals.as_slice().get(pos_idx) {
                        pos_idx += 1;
                        v.share()
                    } else if let Some(default_expr) = &param.default {
                        self.eval_expr_inner(default_expr, None, false)?
                    } else {
                        Value::Nothing
                    }
                }
                ParamKind::Rest => {
                    let mut rest = PVec::new(alloc);
                    while let Some((value, _)) = pos_vals.as_slice().get(pos_idx) {
                        rest.push(value.share());
                        pos_idx += 1;
                    }
                    let value = Value::List(rest);
                    value.check_structure(call.head_span, alloc).map_err(Control::Error)?;
                    value
                }
                ParamKind::Flag => {
                    let present = flag_vals.as_slice().iter().any(|(fname, is_short, _, _)| {
                        if *is_short {
                            param.short.is_some_and(|ch| {
                                let mut buf = [0u8; 4];
                                fname.as_ref() == ch.encode_utf8(&mut buf)
                            })
                        } else {
                            fname.as_ref() == param.name.as_ref()
                        }
                    });
                    Value::Bool(present)
                }
                ParamKind::Named => {
                    let found = flag_vals.as_slice().iter().find(|(fname, is_short, _, _)| {
                        if *is_short {
                            param.short.is_some_and(|ch| {
                                let mut buf = [0u8; 4];
                                fname.as_ref() == ch.encode_utf8(&mut buf)
                            })
                        } else {
                            fname.as_ref() == param.name.as_ref()
                        }
                    });
                    if let Some((_, _, Some(v), _)) = found {
                        v.share()
                    } else if let Some(default_expr) = &param.default {
                        self.eval_expr_inner(default_expr, None, false)?
                    } else {
                        Value::Nothing
                    }
                }
            };

            if let Some(ty) = param.ty {
                check_type_ann(&bound, ty, call.head_span, alloc)?;
            }
            callee_vars.insert(param.name.share(), VarSlot { value: bound, mutable: false });
        }

        let saved_vars = core::mem::replace(&mut self.state.vars, callee_vars);
        let saved_input = core::mem::replace(&mut self.current_input, input);
        let saved_row = self.row_ctx.take();

        let res = self.eval_callable_body(&def.body);
        self.state.vars = saved_vars;
        self.current_input = saved_input;
        self.row_ctx = saved_row;
        res
    }

    fn eval_rust_cell(
        &mut self,
        code: &str,
        input: Value<'a>,
        span: Span,
    ) -> Result<Value<'a>, Control<'a>> {
        let alloc = self.alloc;
        let input_json = to_json_string(&input, true, span, alloc).map_err(Control::Error)?;
        self.charge_bytes(input_json.as_str().len(), span)?;
        self.charge_bytes(code.len().saturating_add(self.state.cwd.len()), span)?;
        self.charge_cells(self.state.rust_cells.len(), 1, span)?;
        let mut prior_cells = Scoped::new(with alloc = alloc { Vec::with_capacity(self.state.rust_cells.len().min(MAX_ITEMS)) }, alloc);
        for cell in self.state.rust_cells.iter() {
            with alloc = alloc { prior_cells.inner_mut().push(cell.code.share()); }
        }
        let req = Request::EvalRust {
            prior_cells,
            code: Scoped::new(with alloc = alloc { String::from_str(code) }, alloc),
            input_json,
            cwd: Scoped::new(with alloc = alloc { String::from_str(self.state.cwd.as_ref()) }, alloc),
        };
        let ans = self.request(req, span)?;
        let Answer::Rust(res) = ans else {
            return Err(Control::Error(ShellError::new(
                ErrorKind::RustCell,
                span,
                "unexpected host answer for `rust { ... }` cell",
                alloc,
            )));
        };
        if !res.ok {
            let msg = if !res.stderr.as_str().is_empty() {
                res.stderr.as_str()
            } else {
                "rust cell failed"
            };
            return Err(Control::Error(ShellError::new(ErrorKind::RustCell, span, msg, alloc)));
        }
        let value = if let Some(json_out) = &res.output_json {
            from_json_bytes(json_out.as_str().as_bytes(), span, alloc).map_err(Control::Error)?
        } else {
            Value::string(res.stdout.as_str(), alloc)
        };
        self.state.push_rust_cell(code);
        Ok(value)
    }
}

// =============================================================================
// Helpers
// =============================================================================

fn floor_quotient<'a>(a: i64, b: i64, span: Span, alloc: Alloc<'a>) -> Result<i64, Control<'a>> {
    if b == 0 {
        return Err(Control::Error(ShellError::new(
            ErrorKind::DivisionByZero, span, "division by zero", alloc,
        )));
    }
    let q = a.checked_div(b).ok_or_else(|| {
        Control::Error(ShellError::new(ErrorKind::Overflow, span, "division overflow", alloc))
    })?;
    // A nonzero remainder excludes i64::MIN as the truncated quotient.
    let r = a % b;
    Ok(if r != 0 && ((r < 0) != (b < 0)) { q - 1 } else { q })
}

fn scale_unit<'a>(
    value: i64,
    factor: f64,
    span: Span,
    alloc: Alloc<'a>,
    scale: impl FnOnce(f64, f64) -> f64,
) -> Result<i64, Control<'a>> {
    // Converting i64::MAX to f64 would round even an identity operation to 2^63.
    if factor == 1.0 {
        Ok(value)
    } else if factor == -1.0 {
        value.checked_neg().ok_or_else(|| {
            Control::Error(ShellError::new(ErrorKind::Overflow, span, "unit overflow", alloc))
        })
    } else {
        integer_result(scale(int_float(value), factor), span, alloc)
    }
}

fn concat_text<'a>(left: &str, right: &str) -> Value<'a> using alloc: Alloc<'a> {
    let mut out = Scoped::new(String::with_capacity(left.len().saturating_add(right.len()).min(MAX_BYTES)), alloc);
    out.inner_mut().push_str(left);
    out.inner_mut().push_str(right);
    Value::string(out.as_str(), alloc)
}

fn invalid_env_pair(key: &str, value: &str) -> bool {
    key.is_empty() || key.contains('=') || key.contains('\0') || value.contains('\0')
}

fn value_to_ext_arg<'a>(
    v: &Value<'a>,
    span: Span,
) -> Result<Scoped<'a, String>, Control<'a>> using alloc: Alloc<'a> {
    match v {
        Value::CellPath(_) => crate::builtins::require_string(v, "argument", span, alloc).map_err(Control::Error),
        other => other.try_display_string(span, alloc).map_err(Control::Error),
    }
}

fn error_to_record<'a>(err: &ShellError<'a>, alloc: Alloc<'a>) -> Value<'a> {
    let mut rec = Record::new(alloc);
    rec.insert_str("kind", Value::string(err.kind.as_str(), alloc));
    rec.insert_str("msg", Value::string(err.message.as_str(), alloc));
    rec.insert_str("message", Value::string(err.message.as_str(), alloc));
    rec.insert_str(
        "help",
        match &err.help {
            Some(h) => Value::string(h.as_str(), alloc),
            None => Value::Nothing,
        },
    );
    Value::Record(rec)
}

fn check_type_ann<'a>(
    val: &Value<'a>,
    ty: TypeAnn,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<(), Control<'a>> {
    let ok = match ty {
        TypeAnn::Any => true,
        TypeAnn::Nothing => matches!(val, Value::Nothing),
        TypeAnn::Bool => matches!(val, Value::Bool(_)),
        TypeAnn::Int => matches!(val, Value::Int(_)),
        TypeAnn::Float => matches!(val, Value::Float(_)),
        TypeAnn::Number => matches!(val, Value::Int(_) | Value::Float(_)),
        TypeAnn::String => matches!(val, Value::String(_)),
        TypeAnn::Size => matches!(val, Value::Size(_)),
        TypeAnn::Duration => matches!(val, Value::Duration(_)),
        TypeAnn::Date => matches!(val, Value::Date(_)),
        TypeAnn::Range => matches!(val, Value::Range(_)),
        TypeAnn::Binary => matches!(val, Value::Binary(_)),
        TypeAnn::List => matches!(val, Value::List(_) | Value::Table(_)),
        TypeAnn::Record => matches!(val, Value::Record(_)),
        TypeAnn::Table => matches!(val, Value::Table(_)),
        TypeAnn::Closure => matches!(val, Value::Closure(_)),
    };
    if ok {
        Ok(())
    } else {
        Err(Control::Error(ShellError::formatted(
            ErrorKind::Type, span, format_args!("type mismatch: expected {:?}, got {}", ty, val.type_name()), alloc,
        )))
    }
}

fn binary_type_err<'a>(
    op: &str,
    lhs: &Value<'a>,
    rhs: &Value<'a>,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<Value<'a>, Control<'a>> {
    Err(Control::Error(ShellError::formatted(
        ErrorKind::Type, span, format_args!("cannot apply `{op}` to {} and {}", lhs.type_name(), rhs.type_name()), alloc,
    )))
}

// =============================================================================
// Polynomial-time `no_std` Regex / Glob Matcher for `=~` and `!~`
// =============================================================================

#[derive(Clone)]
enum Atom<'a> {
    Any,
    Lit(char),
    Digit,
    NotDigit,
    Word,
    NotWord,
    Space,
    NotSpace,
    Class { negated: bool, ranges: Scoped<'a, Vec<(char, char)>> },
}

impl Atom<'_> {
    fn matches(&self, c: char) -> bool {
        match self {
            Atom::Any => c != '\n',
            Atom::Lit(ch) => c == *ch,
            Atom::Digit => c.is_ascii_digit(),
            Atom::NotDigit => !c.is_ascii_digit(),
            Atom::Word => c.is_ascii_alphanumeric() || c == '_',
            Atom::NotWord => !(c.is_ascii_alphanumeric() || c == '_'),
            Atom::Space => c.is_whitespace(),
            Atom::NotSpace => !c.is_whitespace(),
            Atom::Class { negated, ranges } => {
                let hit = ranges.as_slice().iter().any(|&(lo, hi)| c >= lo && c <= hi);
                if *negated { !hit } else { hit }
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Quant {
    One,
    ZeroOrMore,
    OneOrMore,
    ZeroOrOne,
}

struct RegexTerm<'a> {
    atom: Atom<'a>,
    quant: Quant,
}

fn match_pattern_str<'a>(
    text: &str,
    pat: &str,
    span: Span,
) -> Result<bool, Control<'a>> using alloc: Alloc<'a> {
    // Support glob syntax when the pattern starts with `*` (e.g. `*.rs`).
    if pat.starts_with('*') {
        let glob = blaze_glob::Pattern::new_in(pat, alloc).map_err(|e| {
            Control::Error(ShellError::formatted(
                ErrorKind::Format, span, format_args!("invalid pattern `{pat}`: {e}"), alloc,
            ))
        })?;
        return Ok(glob.matches(text));
    }

    let mut chars = Scoped::new(Vec::new(), alloc);
    chars.inner_mut().extend_from_iter(text.chars());
    let mut pattern = Scoped::new(Vec::new(), alloc);
    pattern.inner_mut().extend_from_iter(pat.chars());
    let mut rest = pattern.as_slice();
    let mut matched = false;
    loop {
        // Only the parser knows whether a pipe is escaped or inside a class.
        // Parse every branch so malformed suffixes always report an error.
        let (hit, used) = match_regex_branch(chars.as_slice(), rest, span)?;
        matched |= hit;
        if used == rest.len() {
            return Ok(matched);
        }
        rest = rest.get(used.saturating_add(1)..).ok_or_else(|| {
            Control::Error(ShellError::new(ErrorKind::Format, span, "invalid regex branch", alloc))
        })?;
    }
}

fn match_regex_branch<'a>(
    text: &[char],
    bchars: &[char],
    span: Span,
) -> Result<(bool, usize), Control<'a>> using alloc: Alloc<'a> {
    let anchored_start = bchars.first() == Some(&'^');
    let mut at = if anchored_start { 1 } else { 0 };
    let mut anchored_end = false;
    let mut terms = Scoped::new(Vec::new(), alloc);
    while let Some(&ch) = bchars.get(at) {
        if ch == '|' {
            break;
        }
        if ch == '$' && matches!(bchars.get(at + 1), None | Some('|')) {
            anchored_end = true;
            at += 1;
            break;
        }
        let atom = match ch {
            '.' => {
                at += 1;
                Atom::Any
            }
            '\\' => {
                at += 1;
                let Some(&esc) = bchars.get(at) else {
                    return Err(Control::Error(ShellError::new(
                        ErrorKind::Format,
                        span,
                        "trailing backslash in regex pattern",
                        alloc,
                    )));
                };
                at += 1;
                match esc {
                    'd' => Atom::Digit,
                    'D' => Atom::NotDigit,
                    'w' => Atom::Word,
                    'W' => Atom::NotWord,
                    's' => Atom::Space,
                    'S' => Atom::NotSpace,
                    'n' => Atom::Lit('\n'),
                    't' => Atom::Lit('\t'),
                    'r' => Atom::Lit('\r'),
                    other => Atom::Lit(other),
                }
            }
            '[' => {
                at += 1;
                let negated = if matches!(bchars.get(at), Some('^' | '!')) {
                    at += 1;
                    true
                } else {
                    false
                };
                let mut ranges = Scoped::new(Vec::new(), alloc);
                let endpoint = |pos: &mut usize| -> Result<char, Control<'a>> {
                    let Some(&c) = bchars.get(*pos) else {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::Format, span, "missing character class endpoint", alloc,
                        )));
                    };
                    *pos += 1;
                    if c != '\\' {
                        return Ok(c);
                    }
                    let Some(&escaped) = bchars.get(*pos) else {
                        return Err(Control::Error(ShellError::new(
                            ErrorKind::Format, span, "trailing backslash in character class", alloc,
                        )));
                    };
                    *pos += 1;
                    Ok(match escaped {
                        'n' => '\n',
                        't' => '\t',
                        'r' => '\r',
                        other => other,
                    })
                };
                let mut closed = false;
                while let Some(&current) = bchars.get(at) {
                    if current == ']' && !ranges.as_slice().is_empty() {
                        at += 1;
                        closed = true;
                        break;
                    }
                    let lo = endpoint(&mut at)?;
                    if bchars.get(at) == Some(&'-') && matches!(bchars.get(at + 1), Some(&c) if c != ']') {
                        at += 1;
                        let hi = endpoint(&mut at)?;
                        if lo > hi {
                            return Err(Control::Error(ShellError::new(
                                ErrorKind::Format, span, "reversed range in character class", alloc,
                            )));
                        }
                        ranges.inner_mut().push((lo, hi));
                    } else {
                        ranges.inner_mut().push((lo, lo));
                    }
                }
                if !closed {
                    return Err(Control::Error(ShellError::new(
                        ErrorKind::Format,
                        span,
                        "unclosed character class `[` in regex pattern",
                        alloc,
                    )));
                }
                Atom::Class { negated, ranges }
            }
            c => {
                at += 1;
                Atom::Lit(c)
            }
        };

        let quant = if let Some(&suffix) = bchars.get(at) {
            match suffix {
                '*' => {
                    at += 1;
                    Quant::ZeroOrMore
                }
                '+' => {
                    at += 1;
                    Quant::OneOrMore
                }
                '?' => {
                    at += 1;
                    Quant::ZeroOrOne
                }
                _ => Quant::One,
            }
        } else {
            Quant::One
        };
        terms.inner_mut().push(RegexTerm { atom, quant });
    }

    Ok((dp_match(text, terms.as_slice(), anchored_start, anchored_end), at))
}

/// Each slot records reachability before its term. Carry the previous row's
/// diagonal through the scan so nullable terms can advance in the same pass.
fn dp_match(
    text: &[char],
    terms: &[RegexTerm<'_>],
    anchored_start: bool,
    anchored_end: bool,
) -> bool using alloc: Alloc<'_> {
    let mut row = Scoped::new(Vec::from_elem(false, terms.len()), alloc);
    let mut accepted = true;
    for (slot, term) in row.as_mut_slice().iter_mut().zip(terms) {
        *slot = accepted;
        accepted &= matches!(term.quant, Quant::ZeroOrMore | Quant::ZeroOrOne);
    }
    if accepted && !anchored_end {
        return true;
    }

    for &ch in text {
        let mut advance = !anchored_start;
        for (slot, term) in row.as_mut_slice().iter_mut().zip(terms) {
            let hit = *slot && term.atom.matches(ch);
            let repeat = matches!(term.quant, Quant::ZeroOrMore | Quant::OneOrMore);
            *slot = advance || (hit && repeat);
            let nullable = matches!(term.quant, Quant::ZeroOrMore | Quant::ZeroOrOne);
            advance = hit || (*slot && nullable);
        }
        accepted = advance;
        if accepted && !anchored_end {
            return true;
        }
        if anchored_start && !accepted && !row.as_slice().iter().any(|&b| b) {
            return false;
        }
    }
    accepted
}
