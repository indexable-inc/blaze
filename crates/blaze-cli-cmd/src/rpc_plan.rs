//! Plan canonical RPC requests and capture command output for RPC responses.

use blaze_own::Vec;
use blaze_tool_rt::guarded;
use bstd::Cx;
use bstd::mem::Frame;
use bstd::out::Out;

/// Maximum size of a JSON request read from stdin by `blaze rpc` (1 MiB, rule 18).
const MAX_RPC_INPUT_BYTES: usize = 1024 * 1024;
/// Maximum captured bytes per stream in one `blaze rpc` invocation (16 MiB, rule 18).
const MAX_RPC_CAPTURE_BYTES: usize = 16 * 1024 * 1024;

pub struct RpcCaptureSink {
    pub buf: std::sync::Arc<std::sync::Mutex<std::vec::Vec<u8>>>,
}

pub struct CapturePair {
    out_buf: std::sync::Arc<std::sync::Mutex<std::vec::Vec<u8>>>,
    err_buf: std::sync::Arc<std::sync::Mutex<std::vec::Vec<u8>>>,
    pub out: Out,
    pub err: Out,
}

impl CapturePair {
    pub fn new(heap: &'static blaze_own::Heap) -> Self {
        let out_buf = std::sync::Arc::new(std::sync::Mutex::new(std::vec::Vec::new()));
        let err_buf = std::sync::Arc::new(std::sync::Mutex::new(std::vec::Vec::new()));
        let out = Out::with_sink_in(
            bstd::out::Stream::Out,
            bstd::term::Tty::NotTerminal,
            RpcCaptureSink { buf: std::sync::Arc::clone(&out_buf) },
            heap.shared(),
        );
        let err = Out::with_sink_in(
            bstd::out::Stream::Err,
            bstd::term::Tty::NotTerminal,
            RpcCaptureSink { buf: std::sync::Arc::clone(&err_buf) },
            heap.shared(),
        );
        Self { out_buf, err_buf, out, err }
    }

    pub fn take_strings<'a>(
        &self,
        alloc: blaze_own::Alloc<'a>,
    ) -> (blaze_own::String<blaze_own::Alloc<'a>>, blaze_own::String<blaze_own::Alloc<'a>>) {
        let out_g = self.out_buf.lock().unwrap_or_else(|e| e.into_inner());
        let out_s = blaze_own::String::from_str_in(&std::string::String::from_utf8_lossy(&out_g), alloc);
        let err_g = self.err_buf.lock().unwrap_or_else(|e| e.into_inner());
        let err_s = blaze_own::String::from_str_in(&std::string::String::from_utf8_lossy(&err_g), alloc);
        (out_s, err_s)
    }
}

impl bstd::out::OutSink for RpcCaptureSink {
    fn write_chunk(&self, _cx: &Cx, bytes: &[u8]) -> Result<(), &'static str> {
        let mut guard = self.buf.lock().map_err(|_| "rpc capture buffer lock poisoned")?;
        let room = MAX_RPC_CAPTURE_BYTES.saturating_sub(guard.len());
        if bytes.len() > room {
            return Err("RPC output exceeds the 16 MiB capture limit");
        }
        guard.extend_from_slice(bytes);
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn rpc_capture_rejects_the_whole_chunk_on_overflow() -> Result<(), &'static str> {
    use bstd::out::{OutError, OutWhy, Stream};

    let io = bstd::io::Io::sim(73);
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).map_err(|_| "RPC test context stopped")?;
    let capture = CapturePair::new(blaze_own::testing::heap());
    capture.out_buf.lock().map_err(|_| "RPC test buffer lock poisoned")?.resize(MAX_RPC_CAPTURE_BYTES - 1, 0);
    assert_eq!(
        capture.out.write_all(&cx, b"ab"),
        Err(OutError { stream: Stream::Out, why: OutWhy::Sink("RPC output exceeds the 16 MiB capture limit") }),
    );
    assert_eq!(capture.out.write_all(&cx, b"c"), Ok(()));
    let buf = capture.out_buf.lock().map_err(|_| "RPC test buffer lock poisoned")?;
    assert_eq!(buf.len(), MAX_RPC_CAPTURE_BYTES);
    assert_eq!(buf.last(), Some(&b'c'));
    Ok(())
}

/// Direct causal queries need no target lookup or workspace fallback.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DirectWhyQuery {
    Summary { limit: usize },
    Top { limit: usize },
    Wasted { limit: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RpcDispatchKind {
    Check,
    Build,
    Run,
    Test,
    WhyDirect(DirectWhyQuery),
    WhyTarget,
}

pub struct RpcDispatch<'r, 'a> {
    pub kind: RpcDispatchKind,
    pub argv: guarded::Scratch<'a, &'r str>,
    pub artifact: Option<&'r str>,
    pub stats: bool,
    pub plain: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RpcPlanError {
    pub code: &'static str,
    pub path: Option<&'static str>,
    pub message: &'static str,
}

fn rpc_push_safety<'r, 'a>(argv: &mut guarded::Scratch<'a, &'r str>, safety: &'r blaze_api::ASafetyPolicy<'a>) using alloc: blaze_own::Alloc<'a> {
    if safety.allow_all_unsafe {
        argv.push("--allow-unsafe");
    }
}

fn rpc_push_debug<'r, 'a>(argv: &mut guarded::Scratch<'a, &'r str>, debug: blaze_api::DebugOpts) using alloc: blaze_own::Alloc<'a> {
    if debug.stats {
        argv.push("--stats");
    }
    argv.push("--color");
    argv.push("never");
    argv.push("--view");
    argv.push(if debug.plain { "agent" } else { "json" });
}

/// Sans-IO planner translating a canonical [`blaze_api::Request`] into an internal command
/// dispatch plan and canonical argv.
pub fn rpc_plan<'r, 'a>(req: &'r blaze_api::ARequest<'a>, alloc: blaze_own::Alloc<'a>) -> Result<RpcDispatch<'r, 'a>, RpcPlanError> {
    use blaze_api::{CompileMode, Request, Target, WhyQuery};

    with alloc = alloc {
        let mut argv = guarded::Scratch::new();
        argv.push("blaze");
        match req {
            Request::Check { target, safety, debug } => {
                argv.push("check");
                match target {
                    Target::Workspace => {}
                    Target::Package(pkg) => {
                        argv.push("-p");
                        argv.push(pkg.as_str());
                    }
                    Target::Packages(pkgs) => {
                        if pkgs.is_empty() {
                            return Err(RpcPlanError {
                                code: "invalid_target",
                                path: Some("target.names"),
                                message: "target kind `packages` requires at least one package name; use `workspace` for all packages",
                            });
                        }
                        for pkg in pkgs.iter() {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                    }
                    Target::Bin { .. } => {
                        return Err(RpcPlanError {
                            code: "invalid_target",
                            path: Some("target"),
                            message: "target kind `bin` is not valid for `check`",
                        });
                    }
                    Target::Test { package, filter } => {
                        if filter.is_some() {
                            return Err(RpcPlanError {
                                code: "invalid_target",
                                path: Some("target.filter"),
                                message: "target kind `test` with `filter` is only valid for `test`",
                            });
                        }
                        if let Some(pkg) = package {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                    }
                }
                rpc_push_safety(&mut argv, safety);
                rpc_push_debug(&mut argv, *debug);
                Ok(RpcDispatch {
                    kind: RpcDispatchKind::Check,
                    argv,
                    artifact: None,
                    stats: debug.stats,
                    plain: debug.plain,
                })
            }
            Request::Build { target, mode, out, safety, debug } => {
                argv.push("build");
                match target {
                    Target::Workspace => {}
                    Target::Package(pkg) => {
                        argv.push("-p");
                        argv.push(pkg.as_str());
                    }
                    Target::Packages(pkgs) => {
                        if pkgs.is_empty() {
                            return Err(RpcPlanError {
                                code: "invalid_target",
                                path: Some("target.names"),
                                message: "target kind `packages` requires at least one package name; use `workspace` for all packages",
                            });
                        }
                        for pkg in pkgs.iter() {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                    }
                    Target::Bin { package, name } => {
                        if let Some(pkg) = package {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                        argv.push("--bin");
                        argv.push(name.as_str());
                    }
                    Target::Test { .. } => {
                        return Err(RpcPlanError {
                            code: "invalid_target",
                            path: Some("target"),
                            message: "target kind `test` is not valid for `build`",
                        });
                    }
                }
                match *mode {
                    CompileMode::Jit { eager: false } => {
                        argv.push("--jit");
                    }
                    CompileMode::Jit { eager: true } => {
                        argv.push("--jit");
                        argv.push("--compile-all");
                    }
                    CompileMode::ExperimentalAot { opt_all: false } => {
                        argv.push("--aot-experimental");
                    }
                    CompileMode::ExperimentalAot { opt_all: true } => {
                        argv.push("--aot-experimental");
                        argv.push("--opt-all");
                    }
                }
                if let Some(out_path) = out {
                    argv.push("--output");
                    argv.push(out_path.as_str());
                }
                rpc_push_safety(&mut argv, safety);
                rpc_push_debug(&mut argv, *debug);
                Ok(RpcDispatch {
                    kind: RpcDispatchKind::Build,
                    argv,
                    artifact: out.as_ref().map(|s| s.as_str()),
                    stats: debug.stats,
                    plain: debug.plain,
                })
            }
            Request::Run { target, args, safety, debug } => {
                argv.push("run");
                argv.push("--quiet");
                match target {
                    Target::Workspace => {}
                    Target::Package(pkg) => {
                        argv.push("-p");
                        argv.push(pkg.as_str());
                    }
                    Target::Packages(pkgs) => {
                        if pkgs.is_empty() {
                            return Err(RpcPlanError {
                                code: "invalid_target",
                                path: Some("target.names"),
                                message: "target kind `packages` requires at least one package name; use `workspace` for all packages",
                            });
                        }
                        for pkg in pkgs.iter() {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                    }
                    Target::Bin { package, name } => {
                        if let Some(pkg) = package {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                        argv.push("--bin");
                        argv.push(name.as_str());
                    }
                    Target::Test { .. } => {
                        return Err(RpcPlanError {
                            code: "invalid_target",
                            path: Some("target"),
                            message: "target kind `test` is not valid for `run`",
                        });
                    }
                }
                rpc_push_safety(&mut argv, safety);
                rpc_push_debug(&mut argv, *debug);
                if !args.is_empty() {
                    argv.push("--");
                    for arg in args.iter() {
                        argv.push(arg.as_str());
                    }
                }
                Ok(RpcDispatch {
                    kind: RpcDispatchKind::Run,
                    argv,
                    artifact: None,
                    stats: debug.stats,
                    plain: debug.plain,
                })
            }
            Request::Test { target, safety, debug } => {
                argv.push("test");
                let mut test_filter: Option<&'r str> = None;
                match target {
                    Target::Workspace => {}
                    Target::Package(pkg) => {
                        argv.push("-p");
                        argv.push(pkg.as_str());
                    }
                    Target::Packages(pkgs) => {
                        if pkgs.is_empty() {
                            return Err(RpcPlanError {
                                code: "invalid_target",
                                path: Some("target.names"),
                                message: "target kind `packages` requires at least one package name; use `workspace` for all packages",
                            });
                        }
                        for pkg in pkgs.iter() {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                    }
                    Target::Bin { package, name } => {
                        if let Some(pkg) = package {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                        argv.push("--bin");
                        argv.push(name.as_str());
                    }
                    Target::Test { package, filter } => {
                        if let Some(pkg) = package {
                            argv.push("-p");
                            argv.push(pkg.as_str());
                        }
                        test_filter = filter.as_ref().map(|f| f.as_str());
                    }
                }
                rpc_push_safety(&mut argv, safety);
                rpc_push_debug(&mut argv, *debug);
                if let Some(flt) = test_filter {
                    argv.push("--");
                    argv.push(flt);
                }
                Ok(RpcDispatch {
                    kind: RpcDispatchKind::Test,
                    argv,
                    artifact: None,
                    stats: debug.stats,
                    plain: debug.plain,
                })
            }
            Request::Why { query } => {
                argv.push("why");
                let kind = match query {
                    WhyQuery::Summary { limit } => RpcDispatchKind::WhyDirect(DirectWhyQuery::Summary {
                        limit: usize::try_from(*limit).unwrap_or(usize::MAX),
                    }),
                    WhyQuery::Top { limit } => RpcDispatchKind::WhyDirect(DirectWhyQuery::Top {
                        limit: usize::try_from(*limit).unwrap_or(usize::MAX),
                    }),
                    WhyQuery::Wasted { limit } => RpcDispatchKind::WhyDirect(DirectWhyQuery::Wasted {
                        limit: usize::try_from(*limit).unwrap_or(usize::MAX),
                    }),
                    WhyQuery::Target { target } => {
                        argv.push(target.as_str());
                        RpcDispatchKind::WhyTarget
                    }
                };
                Ok(RpcDispatch { kind, argv, artifact: None, stats: false, plain: false })
            }
        }
    }
}

/// Parses `--view json` finding/note/refused lines emitted by `blaze-report` into canonical
/// [`blaze_api::Diagnostic`] entries.
pub fn parse_json_diagnostics<'a>(
    text: &str,
    alloc: blaze_own::Alloc<'a>,
) -> Vec<blaze_api::ADiagnostic<'a>, blaze_own::Alloc<'a>> {
    use blaze_api::{Diagnostic, DiagnosticSeverity};
    use bstd::data::Value;

    let mut diags = Vec::new_in(alloc);
    for raw_line in text.lines() {
        let line = raw_line.trim();
        if !line.starts_with('{') {
            continue;
        }
        let Ok(Value::Map(ref map)) = bstd::json::read_in(line.as_bytes(), bstd::json::Limits::SHIPPED, alloc) else {
            continue;
        };
        if let (Some(Value::Text(sev)), Some(Value::Text(msg))) = (map.get("severity"), map.get("message")) {
            let severity = match sev.as_str() {
                "error" => DiagnosticSeverity::Error,
                "warning" | "advice" => DiagnosticSeverity::Warning,
                "help" => DiagnosticSeverity::Help,
                _other => DiagnosticSeverity::Note,
            };
            let text_field = |key: &str| {
                map.get(key).and_then(Value::as_str).filter(|s| !s.is_empty())
                    .map(|s| blaze_own::String::from_str_in(s, alloc))
            };
            let position = |key: &str| map.get(key).and_then(Value::as_u64).and_then(|v| u32::try_from(v).ok());
            diags.push(Diagnostic {
                severity,
                message: blaze_own::String::from_str_in(msg.as_str(), alloc),
                code: text_field("code"),
                file: text_field("path"),
                line: position("line"),
                column: position("col"),
            });
        } else if let Some(Value::Text(note)) = map.get("note") {
            diags.push(Diagnostic {
                severity: DiagnosticSeverity::Note,
                message: blaze_own::String::from_str_in(note.as_str(), alloc),
                code: None,
                file: None,
                line: None,
                column: None,
            });
        } else if let Some(Value::Text(refused)) = map.get("refused") {
            diags.push(Diagnostic {
                severity: DiagnosticSeverity::Error,
                message: blaze_own::String::from_str_in(refused.as_str(), alloc),
                code: None,
                file: None,
                line: None,
                column: None,
            });
        }
    }
    diags
}

pub fn read_rpc_stdin<'f>(frame: &'f Frame) -> Result<&'f str, &'static str> {
    use std::io::Read as _;
    let stdin = std::io::stdin();
    let mut locked = stdin.lock().take(bstd::int::Cast::<usize, u64>::widen(MAX_RPC_INPUT_BYTES) + 1);
    let mut bytes = std::vec::Vec::new();
    if locked.read_to_end(&mut bytes).is_err() {
        return Err("failed to read JSON request from stdin");
    }
    if bytes.len() > MAX_RPC_INPUT_BYTES {
        return Err("JSON request on stdin exceeded 1 MiB limit");
    }
    let text = core::str::from_utf8(&bytes).map_err(|_| "stdin request is not valid UTF-8")?;
    Ok(&*frame.alloc_str(text))
}
