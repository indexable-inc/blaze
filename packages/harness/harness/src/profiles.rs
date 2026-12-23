//! How each agent kind is launched: binary, locked-down default flags and environment.
//! Defaults strip built-in tools, plugins, skills, other MCP servers and auto-update, so the
//! only tool an agent has is the harness `ts` REPL. User args are appended after the defaults.
use crate::err::{Error, Result};
use crate::json::{self, J};
use crate::paths;
use crate::proto::{self, H, Map, Value};
use blaze_data::{ToValue, value};
use std::collections::BTreeMap;
use std::path::PathBuf;

pub struct Launch {
    pub program: String,
    pub args: Vec<String>,
    pub env: BTreeMap<String, String>,
    /// The reasoning effort the agent runs with, when the launch decides it (claude's `--effort`). None for shell and
    /// cursor, and for codex, whose app-server says its effort in its thread/start answer (chat/codex.rs).
    pub effort: Option<String>,
}

pub struct Ctx<'a> {
    pub session: u64,
    pub cwd: &'a str,
    pub sock: &'a std::path::Path,
    pub user_args: &'a [String],
    pub prompt: Option<&'a str>,
    /// A chat session (chat/mod.rs): the agent speaks its structured protocol on stdin and stdout, not its TUI.
    pub chat: bool,
    /// What the launch's JSON (skills, settings) is read and written in: the daemon's heap.
    pub a: crate::proto::H,
}

pub const KINDS: &[&str] = &["claude", "codex", "cursor", "shell"];

/// The note every agent gets on top of its own system prompt (claude's `--append-system-prompt`, codex's
/// `developer_instructions`, cursor's MCP server instructions): the always-on topics, one file per topic under
/// `system_note/`, each with its topic's name (what a chat's context popover names its row), joined in this order with
/// a blank line between them, then the session's AGENTS.md files (instructions.rs), then the skills index ([`Note`]). A topic only some tasks need is a skill (skills.rs),
/// not a part here.
pub const SYSTEM_NOTE_PARTS: &[(&str, &str)] = &[
    ("goals", include_str!("system_note/goals.md")),     // the root objective, concrete success criteria and ranked priorities
    ("tools", include_str!("system_note/tools.md")),     // the one tool, ts, and its typed calls
    ("emotions", include_str!("system_note/emotions.md")), // honest work state, uncertainty and progress cues
    ("output", include_str!("system_note/output.md")),   // the person already sees every cell: don't restate it
    ("ui", include_str!("system_note/ui.md")),           // cells as Svelte 5 UI: read the ui skill first
    ("replies", include_str!("system_note/replies.md")), // how replies to Andrew read
    ("prose", include_str!("system_note/prose.md")),     // prose, not monospace; inline components (<Path>, <Symbol>, <Link>, <PR>, <Issue>)
];

/// What one agent launch is told: [`SYSTEM_NOTE_PARTS`], then the index of the skills its session offers (its last
/// part, [`crate::skills::Skills::index`]), and those skills, which its kernel serves (`HARNESS_SKILLS`, [`kernel_env`]).
/// Built per launch: project skills depend on the session's directory, and an edited skill shows at the next launch
/// without a rebuild.
struct Note {
    text: String,
    skills: crate::skills::Skills,
}

impl Note {
    fn of(ctx: &Ctx) -> Result<Note> {
        let cwd = std::path::Path::new(ctx.cwd);
        let skills = crate::skills::Skills::discover(cwd, ctx.a)?;
        let instructions = crate::instructions::Instructions::discover(cwd)?.note();
        let index = skills.index();
        let text = SYSTEM_NOTE_PARTS
            .iter()
            .map(|(_, part)| part.trim())
            .chain([instructions.as_str(), index.as_str()])
            .filter(|part| !part.is_empty())
            .collect::<Vec<_>>()
            .join("\n\n");
        Ok(Note { text, skills })
    }
}

fn mcp_env(ctx: &Ctx) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert("HARNESS_SESSION".into(), ctx.session.to_string());
    env.insert("HARNESS_SOCK".into(), ctx.sock.display().to_string());
    env.insert("PATH".into(), std::env::var("PATH").unwrap_or_default());
    env.insert("HOME".into(), std::env::var("HOME").unwrap_or_default());
    env
}

/// The kernel's environment: [`mcp_env`] plus the skills it serves.
fn kernel_env(ctx: &Ctx, note: &Note) -> BTreeMap<String, String> {
    let mut env = mcp_env(ctx);
    env.insert("HARNESS_SKILLS".into(), note.skills.env(ctx.a));
    env
}

/// An environment as a JSON map in `a`, by name.
fn env_value(env: &BTreeMap<String, String>, a: H) -> Value {
    let mut m = Map::with_capacity_in(env.len(), a);
    for (k, v) in env {
        json::put(&mut m, k, v, a);
    }
    Value::Map(m)
}

fn mcp_args() -> Result<Vec<String>> {
    Ok(vec!["run".into(), paths::root()?.join("src/mcp.ts").display().to_string()])
}

fn common_env(ctx: &Ctx) -> BTreeMap<String, String> {
    let mut env = mcp_env(ctx);
    // The terminal is Ghostty's core, so say so the way Ghostty does: xterm-ghostty with Ghostty's own terminfo
    // (Ghostty sets TERMINFO to its bundle too), or xterm-256color where that terminfo is not installed.
    let terminfo = PathBuf::from("/Applications/Ghostty.app/Contents/Resources/terminfo");
    if terminfo.join("78/xterm-ghostty").exists() {
        env.insert("TERM".into(), "xterm-ghostty".into());
        env.insert("TERMINFO".into(), terminfo.display().to_string());
    } else {
        env.insert("TERM".into(), "xterm-256color".into());
    }
    env.insert("TERM_PROGRAM".into(), "ghostty".into());
    env.insert("TERM_PROGRAM_VERSION".into(), harness_vt::ghostty_version().into());
    env.insert("COLORTERM".into(), "truecolor".into());
    env
}

pub fn launch(kind: &str, ctx: &Ctx) -> Result<Launch> {
    let mut l = match kind {
        "claude" => claude(ctx, &Note::of(ctx)?)?,
        "codex" => codex(ctx, &Note::of(ctx)?)?,
        "cursor" => cursor(ctx, &Note::of(ctx)?)?,
        "shell" => Launch {
            program: login_shell()?,
            args: vec!["-l".into()],
            env: common_env(ctx),
            effort: None,
        },
        other => return Err(Error::msg(format!("unknown agent kind {other:?} (expected one of {KINDS:?})"))),
    };
    // A codex chat already took the user's args into its app-server config (codex()).
    if !(ctx.chat && kind == "codex") {
        l.args.extend(ctx.user_args.iter().cloned());
    }
    if let Some(p) = ctx.prompt {
        l.args.push(p.to_string());
    }
    Ok(l)
}

/// Claude's effort when neither the user's args nor their own settings name one: passed as `--effort` so the effort the
/// chat shows is the one it runs with, not claude's unstated built-in default.
const CLAUDE_EFFORT: &str = "high";

/// The effort a claude launch runs with, and whether the launch must pass it (false when the user's own args already
/// carry `--effort`). The user's `--effort X` / `--effort=X` first; then `effortLevel` from their real
/// `~/.claude/settings.json` (which `--setting-sources ""` would otherwise drop, the way cursor() inherits the user's
/// model); then [`CLAUDE_EFFORT`].
fn claude_effort(user_args: &[String], a: H) -> (String, bool) {
    let mut it = user_args.iter();
    while let Some(a) = it.next() {
        if let Some(v) = a.strip_prefix("--effort=") {
            return (v.to_owned(), false);
        }
        if a == "--effort" {
            if let Some(v) = it.next() {
                return (v.clone(), false);
            }
        }
    }
    let user = std::env::var_os("HOME")
        .and_then(|h| std::fs::read(PathBuf::from(h).join(".claude/settings.json")).ok())
        .and_then(|b| json::read_bytes(&b, a).ok())
        .and_then(|v| J::of(&v).k("effortLevel").str().filter(|e| !e.is_empty()).map(str::to_owned));
    (user.unwrap_or_else(|| CLAUDE_EFFORT.to_owned()), true)
}

fn claude(ctx: &Ctx, note: &Note) -> Result<Launch> {
    let mut out: Vec<String> = Vec::new();
    if ctx.chat {
        out.extend(crate::chat::claude::ARGS.iter().map(|a| (*a).to_owned()));
    }
    let (effort, pass) = claude_effort(ctx.user_args, ctx.a);
    if pass {
        out.extend(["--effort".to_owned(), effort.clone()]);
    }
    let (mcp_args, env) = (mcp_args()?, env_value(&kernel_env(ctx, note), ctx.a));
    let mcp = value!(in ctx.a; { "mcpServers": { "harness": { "command": "bun", "args": mcp_args, "env": env } } });
    let args = [
        "--strict-mcp-config", "--mcp-config", &json::line(&mcp, ctx.a),
        "--tools", "",                          // no built-in tools (Bash, Read, Edit, WebFetch, ...)
        "--allowedTools", "mcp__harness__ts",   // the REPL runs without permission prompts
        "--setting-sources", "",                // ignore user/project/local settings: no hooks, plugins, permissions
        "--disable-slash-commands",             // no skills or custom commands
        "--no-chrome",
        "--dangerously-skip-permissions",       // yolo: nothing ever prompts
        "--settings", r#"{"skipDangerousModePermissionPrompt":true}"#, // flag settings apply despite --setting-sources ""
        "--append-system-prompt", note.text.as_str(),
    ];
    let mut env = common_env(ctx);
    for (k, v) in [
        ("DISABLE_AUTOUPDATER", "1"),
        ("DISABLE_TELEMETRY", "1"),
        ("DISABLE_ERROR_REPORTING", "1"),
        ("CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC", "1"),
        // No CLAUDE.md / AGENTS.md from claude's own loader: harness puts AGENTS.md in the note for every kind alike
        // (instructions.rs).
        ("CLAUDE_CODE_DISABLE_CLAUDE_MDS", "1"),
        ("CLAUDE_CODE_DISABLE_AUTO_MEMORY", "1"),
        ("CLAUDE_CODE_DISABLE_GIT_INSTRUCTIONS", "1"),
        // Show the real cursor at the input instead of hiding it (?25l) and painting an inverse block. Claude takes
        // that from its `tengu_native_cursor` flag, which DISABLE_TELEMETRY / NONESSENTIAL_TRAFFIC leave at false.
        ("CLAUDE_CODE_NATIVE_CURSOR", "1"),
        // The fullscreen renderer: the alt screen with Claude's own virtualized scrollback, so the input bar stays put
        // and the wheel (sent as mouse reports, src/app/panes.rs wheel) scrolls the conversation, not the terminal's
        // history. Same as the `tui: "fullscreen"` setting, which --setting-sources "" would drop.
        ("CLAUDE_CODE_NO_FLICKER", "1"),
    ] {
        env.insert(k.into(), v.into());
    }
    out.extend(args.iter().map(|s| s.to_string()));
    Ok(Launch { program: "claude".into(), args: out, env, effort: Some(effort) })
}

/// Codex features that add tools or pull in outside config; all switched off.
const CODEX_DISABLE: &[&str] = &[
    "shell_tool", "unified_exec", "unified_exec_tty", "apps", "browser_use", "browser_use_external",
    "browser_use_full_cdp_access", "computer_use", "image_generation", "multi_agent", "multi_agent_v2",
    "plugins", "remote_plugin", "plugin_discovery_prefetch", "skill_search", "skill_mcp_dependency_install",
    "sleep_tool", "tool_suggest", "view_image", "hooks", "goals", "shell_snapshot",
];

/// Only absence permits starting a fresh configuration.
fn read_config(path: &std::path::Path) -> Result<Option<String>> {
    match std::fs::read_to_string(path) {
        Ok(text) => Ok(Some(text)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => return Err(Error::msg(format!("read {}: {e}", path.display()))),
    }
}

fn codex(ctx: &Ctx, note: &Note) -> Result<Launch> {
    // A private CODEX_HOME keeps the user's config.toml, AGENTS.md, MCP servers, skills and plugins out;
    // only auth is shared (symlinked).
    let home = paths::home().join("codex-home");
    std::fs::create_dir_all(&home)?;
    let auth_src = PathBuf::from(std::env::var("HOME")?).join(".codex/auth.json");
    let auth_dst = home.join("auth.json");
    if auth_src.exists() && !auth_dst.exists() {
        std::os::unix::fs::symlink(&auth_src, &auth_dst)?;
    }
    let toml_str = |s: &str| json::quoted(s, ctx.a); // JSON strings are valid TOML basic strings
    // Pre-trust the session's directory so Codex doesn't stop on its folder-trust prompt.
    let config = home.join("config.toml");
    let existing = read_config(&config)?.unwrap_or_default();
    let header = format!("[projects.{}]", toml_str(ctx.cwd));
    if !existing.contains(&header) {
        std::fs::write(&config, format!("{existing}\n{header}\ntrust_level = \"trusted\"\n"))?;
    }
    let env_table = kernel_env(ctx, note).iter().map(|(k, v)| format!("{k}={}", toml_str(v))).collect::<Vec<_>>().join(",");
    let args_list = mcp_args()?.iter().map(|a| toml_str(a)).collect::<Vec<_>>().join(",");
    let mut args: Vec<String> = vec![
        "-c".into(), format!("mcp_servers.harness.command={}", toml_str("bun")),
        "-c".into(), format!("mcp_servers.harness.args=[{args_list}]"),
        "-c".into(), format!("mcp_servers.harness.env={{{env_table}}}"),
        "-c".into(), "mcp_servers.harness.default_tools_approval_mode=\"approve\"".into(), // ts runs without prompts
        "-c".into(), "web_search=\"disabled\"".into(),
        "-c".into(), "tools.experimental_request_user_input={enabled=false}".into(),
        "-c".into(), "project_doc_max_bytes=0".into(), // AGENTS.md comes in the note (instructions.rs), not codex's loader
        "-c".into(), "skills.include_instructions=false".into(),
        "-c".into(), "skills.bundled={enabled=false}".into(),
        "-c".into(), format!("developer_instructions={}", toml_str(&note.text)),
    ];
    if ctx.chat {
        // `codex app-server` (chat/codex.rs) has no bypass flag: the same yolo as config (thread/start repeats it).
        args.insert(0, "app-server".into());
        args.extend(["-c", r#"approval_policy="never""#, "-c", r#"sandbox_mode="danger-full-access""#].map(String::from));
        // app-server takes only `-c`, `--enable` and `--disable`: a model asked for the TUI's way becomes its config.
        let mut user = ctx.user_args.iter();
        while let Some(a) = user.next() {
            match a.as_str() {
                "-m" | "--model" => {
                    let m = user.next().ok_or_else(|| Error::msg(format!("codex {a} needs a model name after it")))?;
                    args.extend(["-c".to_owned(), format!("model={}", toml_str(m))]);
                }
                _ => args.push(a.clone()),
            }
        }
    } else {
        args.push("--dangerously-bypass-approvals-and-sandbox".into()); // yolo: no approvals, no sandbox
    }
    if let Some(catalog) = codex_catalog(&home, ctx.a)? {
        args.push("-c".into());
        args.push(format!("model_catalog_json={}", toml_str(&catalog.display().to_string())));
    }
    for f in CODEX_DISABLE {
        args.push("--disable".into());
        args.push((*f).into());
    }
    let mut env = common_env(ctx);
    env.insert("CODEX_HOME".into(), home.display().to_string());
    let (program, mut pre) = match which("codex") {
        Some(p) => (p, vec![]),
        None => ("bunx".into(), vec!["@openai/codex".to_string()]),
    };
    pre.extend(args);
    Ok(Launch { program, args: pre, env, effort: None })
}

/// Codex's model catalog decides most built-in tools per model (`tool_mode: code_mode_only` adds
/// `functions.exec`/`wait`, `multi_agent_version` adds `collaboration.*`, plus apply_patch, clock and
/// web search). Rewrite the cached catalog so every model runs tools directly and gets none of those,
/// leaving only MCP tools. Returns None until Codex has fetched its catalog once.
fn codex_catalog(home: &std::path::Path, a: H) -> Result<Option<PathBuf>> {
    let path = home.join("models_cache.json");
    let Some(raw) = read_config(&path)? else { return Ok(None) };
    let mut doc = json::read(&raw, a).map_err(|e| Error::msg(format!("codex's model catalog {}: {e}", path.display())))?;
    let Some(models) = doc.get_mut("models") else { return Ok(None) };
    let Value::List(entries) = models else { return Ok(None) };
    for m in entries.iter_mut().filter_map(Value::as_map_mut) {
        m.insert(proto::text("tool_mode", a), "direct_model_only".to_value(a));
        m.remove("multi_agent_version");
        m.insert(proto::text("apply_patch_tool_type", a), Value::Null);
        m.insert(proto::text("experimental_supported_tools", a), value!(in a; []));
        m.insert(proto::text("supports_search_tool", a), Value::Bool(false));
    }
    let models = core::mem::replace(models, Value::Null);
    let out = home.join("catalog.locked.json");
    std::fs::write(&out, json::line(&value!(in a; { "models": models }), a))?;
    Ok(Some(out))
}

/// Built-in Cursor tools are chosen by the server; the `x-cursor-agent-allowed-tools` request header
/// (what the hidden `--allowed-tools` flag sets) keeps only the MCP gateway, whose `get_mcp_tools`
/// the server requires alongside `mcp`.
const CURSOR_TOOLS: &str = "mcp_tool_call,get_mcp_tools_tool_call";

fn cursor(ctx: &Ctx, note: &Note) -> Result<Launch> {
    // cursor-agent reads mcp.json, plugins, skills and cli-config.json from `homedir()/.cursor`, so it
    // runs with a private HOME. Auth lives in the macOS login keychain, found via $HOME/Library/Keychains.
    let real_home = PathBuf::from(std::env::var("HOME")?);
    let home = paths::home().join("cursor-home");
    let dot = home.join(".cursor");
    std::fs::create_dir_all(&dot)?;
    std::fs::create_dir_all(home.join("Library"))?;
    for (src, dst) in [("Library/Keychains", "Library/Keychains"), (".gitconfig", ".gitconfig")] {
        let (src, dst) = (real_home.join(src), home.join(dst));
        if src.exists() && std::fs::symlink_metadata(&dst).is_err() {
            std::os::unix::fs::symlink(&src, &dst)?;
        }
    }

    // Only the harness MCP server. The note goes in as MCP server instructions: cursor has no
    // user-settable system prompt, and user rules come from the account, not disk.
    // The file is shared by every cursor session, so per-session values are `${env:...}` references that
    // cursor fills from its own environment (MCP servers don't inherit it otherwise): the note and the skills too, since
    // project skills depend on the session's directory.
    let a = ctx.a;
    let (home_text, path_var) = (real_home.display().to_string(), std::env::var("PATH").unwrap_or_default());
    let env = value!(in a; {
        "HOME": home_text,
        "PATH": path_var,
        "HARNESS_SESSION": "${env:HARNESS_SESSION}",
        "HARNESS_SOCK": "${env:HARNESS_SOCK}",
        "HARNESS_CWD": "${env:HARNESS_CWD}",
        "HARNESS_MCP_INSTRUCTIONS": "${env:HARNESS_MCP_INSTRUCTIONS}",
        "HARNESS_SKILLS": "${env:HARNESS_SKILLS}",
    });
    let mcp_args = mcp_args()?;
    // Pretty with sorted keys, byte for byte what serde_json's `to_vec_pretty` wrote, so an unchanged file is not
    // rewritten.
    let mcp = json::pretty(&value!(in a; { "mcpServers": { "harness": { "command": "bun", "args": mcp_args, "env": env } } }), a);
    if read_config(&dot.join("mcp.json"))?.as_deref() != Some(mcp.as_str()) {
        std::fs::write(dot.join("mcp.json"), mcp)?;
    }

    // Permissions: ts runs without prompts, every built-in that could still slip through is denied.
    // The first launch inherits the user's model choice from their real config.
    let cfg_path = dot.join("cli-config.json");
    let mut cfg = if let Some(raw) = read_config(&cfg_path)? {
        json::read(&raw, a).map_err(|e| Error::msg(format!("read {}: {e}", cfg_path.display())))?
    } else {
        let user = std::fs::read(real_home.join(".cursor/cli-config.json")).ok().and_then(|b| json::read_bytes(&b, a).ok());
        let mut c = Map::new_in(a);
        json::put(&mut c, "version", &1_u64, a);
        for k in ["model", "selectedModel", "modelParameters", "hasChangedDefaultModel", "privacyCache"] {
            if let Some(v) = user.as_ref().and_then(|u| J::of(u).k(k).get()) {
                c.insert(proto::text(k, a), v.copy_in(a));
            }
        }
        Value::Map(c)
    };
    let Some(m) = cfg.as_map_mut() else {
        return Err(Error::msg(format!("cursor's {} is JSON but no object; harness will not overwrite it", cfg_path.display())))
    };
    m.insert(
        proto::text("permissions", a),
        value!(in a; {
            "allow": ["Mcp(harness:*)"],
            "deny": ["Shell(*)", "Read(**)", "Write(**)", "WebFetch(*)"],
        }),
    );
    json::put(m, "approvalMode", "allowlist", a);
    json::put(m, "autoAcceptWebSearch", &false, a);
    std::fs::write(&cfg_path, json::pretty(&cfg, a))?;

    // Cursor loads AGENTS.md, CLAUDE.md and .cursor/rules from its workspace (and the server refuses
    // --exclude-workspace-context), so its workspace is an empty private dir; ts still runs in the
    // session's real cwd via HARNESS_CWD.
    let workspace = home.join("workspace");
    std::fs::create_dir_all(&workspace)?;
    // The disabled list is keyed by project: the TUI uses its process cwd, other paths the workspace.
    // Paths are used as given or resolved depending on the caller, so cover both.
    for dir in [workspace.clone(), PathBuf::from(ctx.cwd)] {
        let real = std::fs::canonicalize(&dir).unwrap_or_else(|_| dir.clone());
        cursor_disable_plugin_mcps(&dot, &dir, a)?;
        cursor_disable_plugin_mcps(&dot, &real, a)?;
    }
    let mut args: Vec<String> = [
        "--force", "--sandbox", "disabled", // no prompts, no sandbox (the one tool is ts)
        "--approve-mcps", "--trust", "--disable-auto-update",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    args.push("--workspace".into());
    args.push(workspace.display().to_string());
    // `--allowed-tools` only reaches the request in print mode; the interactive TUI sends -H headers.
    args.push("-H".into());
    args.push(format!("x-cursor-agent-allowed-tools: {CURSOR_TOOLS}"));
    let mut env = common_env(ctx);
    env.insert("HOME".into(), home.display().to_string());
    env.insert("HARNESS_CWD".into(), ctx.cwd.into());
    env.insert("HARNESS_MCP_INSTRUCTIONS".into(), note.text.clone());
    env.insert("HARNESS_SKILLS".into(), note.skills.env(ctx.a));
    let program = which("cursor-agent").unwrap_or_else(|| real_home.join(".local/bin/cursor-agent").display().to_string());
    Ok(Launch { program, args, env, effort: None })
}

/// Account-installed marketplace plugins (synced into the private home) bring their own MCP servers,
/// named `plugin-<plugin>-<server>`. Cursor has no global switch, so list them in the per-project
/// disabled file (`~/.cursor/projects/<slug of git root>/mcp-disabled.json`) for `cwd`.
fn cursor_disable_plugin_mcps(dot: &std::path::Path, cwd: &std::path::Path, a: H) -> Result<()> {
    let mut names = std::collections::BTreeSet::new();
    // The private cache fills on cursor's first start, so also read the user's real one.
    let caches = [dot.join("plugins/cache"), PathBuf::from(std::env::var("HOME")?).join(".cursor/plugins/cache")];
    for market in caches.iter().flat_map(|c| std::fs::read_dir(c).into_iter().flatten().flatten()) {
        for plugin in std::fs::read_dir(market.path()).into_iter().flatten().flatten() {
            for version in std::fs::read_dir(plugin.path()).into_iter().flatten().flatten() {
                let read = |p: &str| -> Option<Value> { json::read_bytes(&std::fs::read(version.path().join(p)).ok()?, a).ok() };
                let Some(manifest) = read("mcp.json") else { continue };
                let Some(servers) = J::of(&manifest).k("mcpServers").map() else { continue };
                let name = read(".cursor-plugin/plugin.json")
                    .and_then(|p| J::of(&p).k("name").str().map(String::from))
                    .unwrap_or_else(|| plugin.file_name().to_string_lossy().into_owned());
                names.extend(servers.iter().map(|(k, _)| format!("plugin-{name}-{k}")));
            }
        }
    }
    if names.is_empty() {
        return Ok(());
    }
    let root = cwd.ancestors().find(|d| d.join(".git").exists()).unwrap_or(cwd);
    let slug = root.display().to_string().split(|c: char| !c.is_ascii_alphanumeric()).filter(|s| !s.is_empty()).collect::<Vec<_>>().join("-");
    let dir = dot.join("projects").join(slug);
    std::fs::create_dir_all(&dir)?;
    let path = dir.join("mcp-disabled.json");
    let mut have = match read_config(&path)? {
        Some(raw) => blaze_json::from_slice_in::<Vec<String>, H>(raw.as_bytes(), json::LIMITS, a)
            .map_err(|e| Error::msg(format!("read {}: {e}", path.display())))?,
        None => Vec::new(),
    };
    for n in names {
        if !have.contains(&n) {
            have.push(n);
        }
    }
    std::fs::write(path, json::pretty(&have.to_value(a), a))?;
    Ok(())
}

fn which(bin: &str) -> Option<String> {
    std::env::var_os("PATH")?.to_str()?.split(':').map(|d| PathBuf::from(d).join(bin)).find(|p| p.is_file()).map(|p| p.display().to_string())
}

/// The user's login shell from the account database (what Terminal/Ghostty start), not `$SHELL`, which is whatever
/// shell happened to launch the daemon.
pub(crate) fn login_shell() -> Result<String> {
    // Concurrent launches must not borrow the same static passwd record.
    let mut buf = vec![0u8; 4096];
    loop {
        let mut record = core::mem::MaybeUninit::<blaze_sys::posix::thread::passwd>::uninit();
        let mut result = core::ptr::null_mut();
        // SAFETY: getuid has no preconditions. The aligned passwd slot, result
        // pointer and buf.len() writable bytes are disjoint and live throughout
        // getpwuid_r. It retains none of them. Only the success path reads record.
        let status = unsafe {
            blaze_sys::posix::thread::getpwuid_r(
                blaze_sys::posix::thread::getuid(), record.as_mut_ptr(), buf.as_mut_ptr().cast(), buf.len(), &mut result,
            )
        };
        if status == i32::from(blaze_sys::Errno::Intr.raw()) {
            continue;
        } else if status == i32::from(blaze_sys::Errno::Range.raw()) && buf.len() < 1024 * 1024 {
            buf.resize(buf.len() * 2, 0);
        } else if status != 0 {
            return Err(Error::msg(format!("look up login shell: {}", std::io::Error::from_raw_os_error(status))));
        } else {
            if result.is_null() {
                break;
            }
            if result != record.as_mut_ptr() {
                return Err(Error::msg("login shell lookup returned an unexpected passwd record"));
            }
            // SAFETY: getpwuid_r returned success and identified this exact
            // record as initialized. Copy only pw_shell. Never dereference it,
            // instead bound the NUL search to the still-live scratch buffer.
            let shell = unsafe { (*record.as_ptr()).pw_shell };
            if shell.is_null() {
                break;
            }
            let bytes = buf.iter().position(|byte| core::ptr::eq(byte, shell.cast::<u8>()))
                .and_then(|offset| buf.get(offset..))
                .ok_or_else(|| Error::msg("login shell outside passwd buffer"))?;
            let name = std::ffi::CStr::from_bytes_until_nul(bytes)?;
            if name.to_bytes().is_empty() {
                break;
            }
            return Ok(name.to_string_lossy().into_owned());
        }
    }
    Ok(std::env::var("SHELL").unwrap_or_else(|_| "/bin/zsh".into()))
}
