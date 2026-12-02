/**
 * Blaze canonical zero-dependency TypeScript frontend (`sdk/ts/blaze.ts`).
 *
 * Mirrors `crates/blaze-api` 1-to-1 with strict discriminated unions (zero aliases,
 * illegal combinations unrepresentable) and deterministic compact JSON encoding
 * (sorted keys, byte-for-byte identical to `blaze_api::encode_request_json`).
 *
 * Works with zero third-party dependencies in Bun, Node.js (18+), Deno, and TS REPLs.
 *
 * @example
 * ```ts
 * import { Blaze, jit, targetPackage } from "./sdk/ts/blaze.ts";
 *
 * const blaze = new Blaze({ cwd: "." });
 * const res = await blaze.build({
 *   target: targetPackage("hello"),
 *   mode: jit(false),
 * });
 * ```
 */

/** Default row/root limit for `WhyQuery` variants (`summary`, `top`, `wasted`). */
export const DEFAULT_WHY_LIMIT = 20 as const;

// ---------------------------------------------------------------------------
// Canonical Request ADT (1-to-1 with `crates/blaze-api`)
// ---------------------------------------------------------------------------

export interface TargetWorkspace {
  readonly kind: "workspace";
}

export interface TargetPackage {
  readonly kind: "package";
  readonly name: string;
}

export interface TargetBin {
  readonly kind: "bin";
  readonly name: string;
  readonly package?: string;
}

export interface TargetTest {
  readonly kind: "test";
  readonly package?: string;
  readonly filter?: string;
}

export type Target = TargetWorkspace | TargetPackage | TargetBin | TargetTest;

/**
 * Primary path:
 * - `eager: false` = lazy JIT + PGO warm-up
 * - `eager: true` = compile all reachable `CodeRecord`s in parallel, zero AOT linking
 * Stubs are always refused.
 */
export interface CompileModeJit {
  readonly kind: "jit";
  readonly eager: boolean;
}

/**
 * Standalone Mach-O/ELF export via ThinLTO + native link.
 * Stubs are always refused.
 */
export interface CompileModeExperimentalAot {
  readonly kind: "experimental_aot";
  readonly opt_all: boolean;
}

export type CompileMode = CompileModeJit | CompileModeExperimentalAot;

/** Unsafe allowlist policy. Default is strict: zero `unsafe` allowed. */
export interface SafetyPolicy {
  readonly allow_unsafe_scripts: readonly string[];
  readonly allow_all_unsafe: boolean;
}

/** Diagnostic and instrumentation switches. */
export interface DebugOpts {
  readonly stats: boolean;
  readonly causal_parquet: boolean;
  readonly plain: boolean;
}

export interface WhySummary {
  readonly kind: "summary";
  readonly limit: number;
}

export interface WhyTop {
  readonly kind: "top";
  readonly limit: number;
}

export interface WhyWasted {
  readonly kind: "wasted";
  readonly limit: number;
}

export interface WhyTarget {
  readonly kind: "target";
  readonly target: string;
}

export type WhyQuery = WhySummary | WhyTop | WhyWasted | WhyTarget;

export interface CheckRequest {
  readonly cmd: "check";
  readonly target: Target;
  readonly safety: SafetyPolicy;
  readonly debug: DebugOpts;
}

export interface BuildRequest {
  readonly cmd: "build";
  readonly target: Target;
  /** Required — no implicit default. */
  readonly mode: CompileMode;
  readonly out?: string;
  readonly safety: SafetyPolicy;
  readonly debug: DebugOpts;
}

export interface RunRequest {
  readonly cmd: "run";
  readonly target: Target;
  readonly args: readonly string[];
  readonly safety: SafetyPolicy;
  readonly debug: DebugOpts;
}

export interface TestRequest {
  readonly cmd: "test";
  readonly target: Target;
  readonly safety: SafetyPolicy;
  readonly debug: DebugOpts;
}

export interface WhyRequest {
  readonly cmd: "why";
  readonly query: WhyQuery;
}

export type BlazeRequest =
  | CheckRequest
  | BuildRequest
  | RunRequest
  | TestRequest
  | WhyRequest;

// ---------------------------------------------------------------------------
// Canonical Response ADT (1-to-1 with `crates/blaze-api`)
// ---------------------------------------------------------------------------

export type DiagnosticSeverity = "error" | "warning" | "note" | "help";

export interface Diagnostic {
  readonly severity: DiagnosticSeverity;
  readonly message: string;
  readonly code?: string;
  readonly file?: string;
  readonly line?: number;
  readonly column?: number;
}

export interface CommandStats {
  readonly wall_ms: number;
  readonly tasks_total: number;
  readonly tasks_cached: number;
  readonly tasks_executed: number;
  readonly peak_rss_bytes?: number;
}

export interface ResponseError {
  readonly code: string;
  readonly message: string;
  readonly path?: string;
}

export interface BlazeResponseOk {
  readonly status: "ok";
  readonly exit_code: number;
  readonly diagnostics: readonly Diagnostic[];
  readonly artifact?: string;
  readonly stdout?: string;
  readonly stderr?: string;
  readonly tab?: string;
  readonly stats?: CommandStats;
}

export interface BlazeResponseErr {
  readonly status: "error";
  readonly error: ResponseError;
  readonly diagnostics: readonly Diagnostic[];
}

export type BlazeResponse = BlazeResponseOk | BlazeResponseErr;

// ---------------------------------------------------------------------------
// Ergonomic REPL constructors
// ---------------------------------------------------------------------------

export function targetWorkspace(): TargetWorkspace {
  return { kind: "workspace" };
}

export function targetPackage(name: string): TargetPackage {
  return { kind: "package", name };
}

export function targetBin(name: string, pkg?: string): TargetBin {
  return pkg === undefined ? { kind: "bin", name } : { kind: "bin", package: pkg, name };
}

export function targetTest(opts?: { package?: string; filter?: string }): TargetTest {
  return {
    kind: "test",
    ...(opts?.package !== undefined ? { package: opts.package } : {}),
    ...(opts?.filter !== undefined ? { filter: opts.filter } : {}),
  };
}

export function jit(eager = false): CompileModeJit {
  return { kind: "jit", eager };
}

export function experimentalAot(optAll = false): CompileModeExperimentalAot {
  return { kind: "experimental_aot", opt_all: optAll };
}

export function strictSafety(opts?: Partial<SafetyPolicy>): SafetyPolicy {
  return {
    allow_unsafe_scripts: opts?.allow_unsafe_scripts ? [...opts.allow_unsafe_scripts] : [],
    allow_all_unsafe: opts?.allow_all_unsafe ?? false,
  };
}

export function debugOpts(opts?: Partial<DebugOpts>): DebugOpts {
  return {
    stats: opts?.stats ?? false,
    causal_parquet: opts?.causal_parquet ?? false,
    plain: opts?.plain ?? false,
  };
}

export function whySummary(limit: number = DEFAULT_WHY_LIMIT): WhySummary {
  return { kind: "summary", limit };
}

export function whyTop(limit: number = DEFAULT_WHY_LIMIT): WhyTop {
  return { kind: "top", limit };
}

export function whyWasted(limit: number = DEFAULT_WHY_LIMIT): WhyWasted {
  return { kind: "wasted", limit };
}

export function whyTarget(target: string): WhyTarget {
  return { kind: "target", target };
}

// ---------------------------------------------------------------------------
// Deterministic canonical JSON codec & strict client-side validation
// ---------------------------------------------------------------------------

function assertNoExtraKeys(
  obj: Record<string, unknown>,
  allowed: readonly string[],
  path: string,
): void {
  const allowedSet = new Set(allowed);
  for (const key of Object.keys(obj)) {
    if (!allowedSet.has(key)) {
      const prefix = path.length === 0 ? "the value" : path;
      const known = allowed.map((k) => JSON.stringify(k)).join(", ");
      throw new TypeError(`${prefix}: unknown field ${JSON.stringify(key)}; known: ${known}`);
    }
  }
}

function assertBoolean(val: unknown, path: string): boolean {
  if (typeof val !== "boolean") {
    throw new TypeError(`${path}: expected bool, found ${typeof val}`);
  }
  return val;
}

function assertString(val: unknown, path: string): string {
  if (typeof val !== "string") {
    throw new TypeError(`${path}: expected text, found ${typeof val}`);
  }
  return val;
}

function assertU32(val: unknown, path: string): number {
  if (typeof val !== "number" || !Number.isInteger(val) || val < 0 || val > 0xffff_ffff) {
    throw new TypeError(`${path}: out of range for u32`);
  }
  return val;
}

function canonicalizeTarget(target: Target, path: string): Record<string, unknown> {
  const raw = target as unknown as Record<string, unknown>;
  switch (target.kind) {
    case "workspace":
      assertNoExtraKeys(raw, ["kind"], path);
      return { kind: "workspace" };
    case "package":
      assertNoExtraKeys(raw, ["kind", "name"], path);
      return { kind: "package", name: assertString(target.name, `${path}.name`) };
    case "bin": {
      assertNoExtraKeys(raw, ["kind", "package", "name"], path);
      const out: Record<string, unknown> = {
        kind: "bin",
        name: assertString(target.name, `${path}.name`),
      };
      if (target.package !== undefined) {
        out.package = assertString(target.package, `${path}.package`);
      }
      return out;
    }
    case "test": {
      assertNoExtraKeys(raw, ["kind", "package", "filter"], path);
      const out: Record<string, unknown> = { kind: "test" };
      if (target.filter !== undefined) {
        out.filter = assertString(target.filter, `${path}.filter`);
      }
      if (target.package !== undefined) {
        out.package = assertString(target.package, `${path}.package`);
      }
      return out;
    }
    default:
      throw new TypeError(
        `${path}.kind: unknown variant ${JSON.stringify((target as { kind?: unknown }).kind)}; known: "workspace", "package", "bin", "test"`,
      );
  }
}

function canonicalizeCompileMode(mode: CompileMode, path: string): Record<string, unknown> {
  if (mode === null || typeof mode !== "object") {
    throw new TypeError(`${path}: missing`);
  }
  const raw = mode as unknown as Record<string, unknown>;
  switch (mode.kind) {
    case "jit":
      assertNoExtraKeys(raw, ["kind", "eager"], path);
      return {
        eager: assertBoolean(mode.eager, `${path}.eager`),
        kind: "jit",
      };
    case "experimental_aot":
      assertNoExtraKeys(raw, ["kind", "opt_all"], path);
      return {
        kind: "experimental_aot",
        opt_all: assertBoolean(mode.opt_all, `${path}.opt_all`),
      };
    default:
      throw new TypeError(
        `${path}.kind: unknown variant ${JSON.stringify((mode as { kind?: unknown }).kind)}; known: "jit", "experimental_aot"`,
      );
  }
}

function canonicalizeSafety(safety: SafetyPolicy, path: string): Record<string, unknown> {
  assertNoExtraKeys(
    safety as unknown as Record<string, unknown>,
    ["allow_unsafe_scripts", "allow_all_unsafe"],
    path,
  );
  if (!Array.isArray(safety.allow_unsafe_scripts)) {
    throw new TypeError(`${path}.allow_unsafe_scripts: expected list`);
  }
  const scripts = safety.allow_unsafe_scripts.map((s, i) =>
    assertString(s, `${path}.allow_unsafe_scripts[${i}]`),
  );
  return {
    allow_all_unsafe: assertBoolean(safety.allow_all_unsafe, `${path}.allow_all_unsafe`),
    allow_unsafe_scripts: scripts,
  };
}

function canonicalizeDebug(debug: DebugOpts, path: string): Record<string, unknown> {
  assertNoExtraKeys(
    debug as unknown as Record<string, unknown>,
    ["stats", "causal_parquet", "plain"],
    path,
  );
  return {
    causal_parquet: assertBoolean(debug.causal_parquet, `${path}.causal_parquet`),
    plain: assertBoolean(debug.plain, `${path}.plain`),
    stats: assertBoolean(debug.stats, `${path}.stats`),
  };
}

function canonicalizeWhyQuery(query: WhyQuery, path: string): Record<string, unknown> {
  if (query === null || typeof query !== "object") {
    throw new TypeError(`${path}: missing`);
  }
  const raw = query as unknown as Record<string, unknown>;
  switch (query.kind) {
    case "summary":
    case "top":
    case "wasted":
      assertNoExtraKeys(raw, ["kind", "limit"], path);
      return {
        kind: query.kind,
        limit: assertU32(query.limit, `${path}.limit`),
      };
    case "target":
      assertNoExtraKeys(raw, ["kind", "target"], path);
      return {
        kind: "target",
        target: assertString(query.target, `${path}.target`),
      };
    default:
      throw new TypeError(
        `${path}.kind: unknown variant ${JSON.stringify((query as { kind?: unknown }).kind)}; known: "summary", "top", "wasted", "target"`,
      );
  }
}

function sortKeysDeep(value: unknown): unknown {
  if (Array.isArray(value)) {
    return value.map(sortKeysDeep);
  }
  if (value !== null && typeof value === "object") {
    const obj = value as Record<string, unknown>;
    const sorted: Record<string, unknown> = {};
    for (const key of Object.keys(obj).sort()) {
      const v = obj[key];
      if (v !== undefined) {
        sorted[key] = sortKeysDeep(v);
      }
    }
    return sorted;
  }
  return value;
}

/**
 * Encode a [`CompileMode`] into canonical compact JSON with sorted keys
 * (for `blaze build --opts '<json>'`).
 */
export function encodeCompileModeJson(mode: CompileMode): string {
  return JSON.stringify(sortKeysDeep(canonicalizeCompileMode(mode, "mode")));
}

/**
 * Encode a [`BlazeRequest`] into canonical compact JSON with sorted keys,
 * byte-for-byte identical to `blaze_api::encode_request_json`.
 */
export function encodeRequestJson(request: BlazeRequest): string {
  const raw = request as unknown as Record<string, unknown>;
  let wire: Record<string, unknown>;

  switch (request.cmd) {
    case "check":
      assertNoExtraKeys(raw, ["cmd", "target", "safety", "debug"], "");
      wire = {
        cmd: "check",
        debug: canonicalizeDebug(request.debug, "debug"),
        safety: canonicalizeSafety(request.safety, "safety"),
        target: canonicalizeTarget(request.target, "target"),
      };
      break;
    case "build":
      assertNoExtraKeys(raw, ["cmd", "target", "mode", "out", "safety", "debug"], "");
      wire = {
        cmd: "build",
        debug: canonicalizeDebug(request.debug, "debug"),
        mode: canonicalizeCompileMode(request.mode, "mode"),
        ...(request.out !== undefined ? { out: assertString(request.out, "out") } : {}),
        safety: canonicalizeSafety(request.safety, "safety"),
        target: canonicalizeTarget(request.target, "target"),
      };
      break;
    case "run":
      assertNoExtraKeys(raw, ["cmd", "target", "args", "safety", "debug"], "");
      if (!Array.isArray(request.args)) {
        throw new TypeError("args: expected list");
      }
      wire = {
        args: request.args.map((a, i) => assertString(a, `args[${i}]`)),
        cmd: "run",
        debug: canonicalizeDebug(request.debug, "debug"),
        safety: canonicalizeSafety(request.safety, "safety"),
        target: canonicalizeTarget(request.target, "target"),
      };
      break;
    case "test":
      assertNoExtraKeys(raw, ["cmd", "target", "safety", "debug"], "");
      wire = {
        cmd: "test",
        debug: canonicalizeDebug(request.debug, "debug"),
        safety: canonicalizeSafety(request.safety, "safety"),
        target: canonicalizeTarget(request.target, "target"),
      };
      break;
    case "why":
      assertNoExtraKeys(raw, ["cmd", "query"], "");
      wire = {
        cmd: "why",
        query: canonicalizeWhyQuery(request.query, "query"),
      };
      break;
    default:
      throw new TypeError(
        `cmd: unknown variant ${JSON.stringify((request as { cmd?: unknown }).cmd)}; known: "check", "build", "run", "test", "why"`,
      );
  }

  return JSON.stringify(sortKeysDeep(wire));
}

/** Error raised when spawning `blaze rpc` fails or stdout is not a valid [`BlazeResponse`]. */
export class BlazeRpcError extends Error {
  readonly exitCode: number | null;
  readonly stdout: string;
  readonly stderr: string;

  constructor(message: string, details: { exitCode: number | null; stdout: string; stderr: string }) {
    super(message);
    this.name = "BlazeRpcError";
    this.exitCode = details.exitCode;
    this.stdout = details.stdout;
    this.stderr = details.stderr;
  }
}

/** Parse and structurally validate a JSON [`BlazeResponse`] emitted by `blaze rpc`. */
export function decodeResponseJson(raw: string): BlazeResponse {
  let parsed: unknown;
  try {
    parsed = JSON.parse(raw);
  } catch (err) {
    throw new BlazeRpcError(
      `blaze rpc returned invalid JSON: ${err instanceof Error ? err.message : String(err)}`,
      { exitCode: null, stdout: raw, stderr: "" },
    );
  }
  if (parsed === null || typeof parsed !== "object" || Array.isArray(parsed)) {
    throw new BlazeRpcError("blaze rpc response must be a JSON object", {
      exitCode: null,
      stdout: raw,
      stderr: "",
    });
  }
  const obj = parsed as Record<string, unknown>;
  if (obj.status === "ok" && typeof obj.exit_code === "number") {
    return parsed as BlazeResponseOk;
  }
  if (obj.status === "error" && obj.error !== null && typeof obj.error === "object") {
    return parsed as BlazeResponseErr;
  }
  throw new BlazeRpcError(
    `blaze rpc response has invalid status ${JSON.stringify(obj.status)}; expected "ok" or "error"`,
    { exitCode: null, stdout: raw, stderr: "" },
  );
}

// ---------------------------------------------------------------------------
// Runtime-portable subprocess driver (Bun / Deno / Node.js, zero deps)
// ---------------------------------------------------------------------------

interface SpawnOutput {
  exitCode: number | null;
  stdout: string;
  stderr: string;
}

interface BunSubprocess {
  readonly stdout: ReadableStream<Uint8Array>;
  readonly stderr: ReadableStream<Uint8Array>;
  readonly exited: Promise<number>;
}

interface BunGlobal {
  spawn(
    cmd: string[],
    opts: {
      cwd?: string;
      env?: Record<string, string | undefined>;
      stdin: Uint8Array;
      stdout: "pipe";
      stderr: "pipe";
    },
  ): BunSubprocess;
}

interface DenoCommandOutput {
  readonly code: number;
  readonly stdout: Uint8Array;
  readonly stderr: Uint8Array;
}

interface DenoChildProcess {
  readonly stdin: WritableStream<Uint8Array>;
  output(): Promise<DenoCommandOutput>;
}

interface DenoGlobal {
  Command: new (
    command: string,
    opts: {
      args: string[];
      cwd?: string;
      env?: Record<string, string>;
      stdin: "piped";
      stdout: "piped";
      stderr: "piped";
    },
  ) => { spawn(): DenoChildProcess };
}

async function readStreamText(stream: ReadableStream<Uint8Array>): Promise<string> {
  const reader = stream.getReader();
  const chunks: Uint8Array[] = [];
  let total = 0;
  for (;;) {
    const { value, done } = await reader.read();
    if (done) break;
    if (value) {
      chunks.push(value);
      total += value.byteLength;
    }
  }
  const merged = new Uint8Array(total);
  let offset = 0;
  for (const chunk of chunks) {
    merged.set(chunk, offset);
    offset += chunk.byteLength;
  }
  return new TextDecoder().decode(merged);
}

async function spawnBlazeRpc(
  bin: string,
  payload: string,
  opts: { cwd?: string; env?: Record<string, string> },
): Promise<SpawnOutput> {
  const g = globalThis as unknown as { Bun?: BunGlobal; Deno?: DenoGlobal };
  const inputBytes = new TextEncoder().encode(payload);

  if (g.Bun !== undefined) {
    const proc = g.Bun.spawn([bin, "rpc"], {
      cwd: opts.cwd,
      env: opts.env,
      stdin: inputBytes,
      stdout: "pipe",
      stderr: "pipe",
    });
    const [stdout, stderr, exitCode] = await Promise.all([
      readStreamText(proc.stdout),
      readStreamText(proc.stderr),
      proc.exited,
    ]);
    return { exitCode, stdout, stderr };
  }

  if (g.Deno !== undefined) {
    const cmd = new g.Deno.Command(bin, {
      args: ["rpc"],
      cwd: opts.cwd,
      env: opts.env,
      stdin: "piped",
      stdout: "piped",
      stderr: "piped",
    });
    const child = cmd.spawn();
    const writer = child.stdin.getWriter();
    await writer.write(inputBytes);
    await writer.close();
    const out = await child.output();
    const dec = new TextDecoder();
    return {
      exitCode: out.code,
      stdout: dec.decode(out.stdout),
      stderr: dec.decode(out.stderr),
    };
  }

  // Node.js fallback via built-in `node:child_process`.
  const modName = "node:child_process";
  const cp = (await import(/* @vite-ignore */ modName)) as {
    spawn(
      command: string,
      args: readonly string[],
      options: { cwd?: string; env?: Record<string, string | undefined>; stdio: ["pipe", "pipe", "pipe"] },
    ): {
      stdin: { end(data: string, encoding: "utf8"): void };
      stdout: { setEncoding(enc: "utf8"): void; on(ev: "data", cb: (chunk: string) => void): void };
      stderr: { setEncoding(enc: "utf8"): void; on(ev: "data", cb: (chunk: string) => void): void };
      on(ev: "error", cb: (err: Error) => void): void;
      on(ev: "close", cb: (code: number | null) => void): void;
    };
  };

  return new Promise<SpawnOutput>((resolve, reject) => {
    const child = cp.spawn(bin, ["rpc"], {
      cwd: opts.cwd,
      env: opts.env ? { ...((globalThis as unknown as { process?: { env?: Record<string, string | undefined> } }).process?.env ?? {}), ...opts.env } : undefined,
      stdio: ["pipe", "pipe", "pipe"],
    });
    let stdout = "";
    let stderr = "";
    child.stdout.setEncoding("utf8");
    child.stderr.setEncoding("utf8");
    child.stdout.on("data", (chunk) => {
      stdout += chunk;
    });
    child.stderr.on("data", (chunk) => {
      stderr += chunk;
    });
    child.on("error", (err) => {
      reject(
        new BlazeRpcError(`failed to spawn ${JSON.stringify(bin)} rpc: ${err.message}`, {
          exitCode: null,
          stdout,
          stderr,
        }),
      );
    });
    child.on("close", (code) => {
      resolve({ exitCode: code, stdout, stderr });
    });
    child.stdin.end(payload, "utf8");
  });
}

// ---------------------------------------------------------------------------
// Blaze Client
// ---------------------------------------------------------------------------

export interface BlazeClientOptions {
  /** Path or name of the `blaze` executable (default: `"blaze"`). */
  readonly bin?: string;
  /** Working directory for spawned `blaze rpc` calls. */
  readonly cwd?: string;
  /** Optional extra environment variables passed to `blaze rpc`. */
  readonly env?: Record<string, string>;
}

export interface CheckOptions {
  readonly target?: Target;
  readonly safety?: Partial<SafetyPolicy>;
  readonly debug?: Partial<DebugOpts>;
}

export interface BuildOptions {
  readonly target?: Target;
  /** Compilation mode is REQUIRED (no implicit default). */
  readonly mode: CompileMode;
  readonly out?: string;
  readonly safety?: Partial<SafetyPolicy>;
  readonly debug?: Partial<DebugOpts>;
}

export interface RunOptions {
  readonly target?: Target;
  readonly args?: readonly string[];
  readonly safety?: Partial<SafetyPolicy>;
  readonly debug?: Partial<DebugOpts>;
}

export interface TestOptions {
  readonly target?: Target;
  readonly safety?: Partial<SafetyPolicy>;
  readonly debug?: Partial<DebugOpts>;
}

/**
 * Typed zero-dependency client for `blaze rpc`.
 */
export class Blaze {
  readonly bin: string;
  readonly cwd: string | undefined;
  readonly env: Record<string, string> | undefined;

  constructor(opts: BlazeClientOptions = {}) {
    this.bin = opts.bin ?? "blaze";
    this.cwd = opts.cwd;
    this.env = opts.env;
  }

  /** Send a canonical [`BlazeRequest`] to `blaze rpc` over stdin and parse its [`BlazeResponse`]. */
  async rpc(request: BlazeRequest): Promise<BlazeResponse> {
    const payload = encodeRequestJson(request);
    const { exitCode, stdout, stderr } = await spawnBlazeRpc(this.bin, payload, {
      cwd: this.cwd,
      env: this.env,
    });
    const trimmed = stdout.trim();
    if (trimmed.length === 0) {
      throw new BlazeRpcError(
        `blaze rpc produced empty stdout (exit code ${String(exitCode)})${stderr ? `: ${stderr.trim()}` : ""}`,
        { exitCode, stdout, stderr },
      );
    }
    try {
      return decodeResponseJson(trimmed);
    } catch (err) {
      if (err instanceof BlazeRpcError) {
        throw new BlazeRpcError(err.message, { exitCode, stdout, stderr });
      }
      throw err;
    }
  }

  /** Run `check` (defaults: `workspace`, strict zero-unsafe policy, debug off). */
  async check(opts: CheckOptions = {}): Promise<BlazeResponse> {
    return this.rpc({
      cmd: "check",
      target: opts.target ?? targetWorkspace(),
      safety: strictSafety(opts.safety),
      debug: debugOpts(opts.debug),
    });
  }

  /** Run `build` (`mode` is required; no implicit default). */
  async build(opts: BuildOptions): Promise<BlazeResponse> {
    return this.rpc({
      cmd: "build",
      target: opts.target ?? targetWorkspace(),
      mode: opts.mode,
      ...(opts.out !== undefined ? { out: opts.out } : {}),
      safety: strictSafety(opts.safety),
      debug: debugOpts(opts.debug),
    });
  }

  /** Run `run` (defaults: `workspace`, empty args, strict zero-unsafe policy, debug off). */
  async run(opts: RunOptions = {}): Promise<BlazeResponse> {
    return this.rpc({
      cmd: "run",
      target: opts.target ?? targetWorkspace(),
      args: opts.args ? [...opts.args] : [],
      safety: strictSafety(opts.safety),
      debug: debugOpts(opts.debug),
    });
  }

  /** Run `test` (defaults: `workspace`, strict zero-unsafe policy, debug off). */
  async test(opts: TestOptions = {}): Promise<BlazeResponse> {
    return this.rpc({
      cmd: "test",
      target: opts.target ?? targetWorkspace(),
      safety: strictSafety(opts.safety),
      debug: debugOpts(opts.debug),
    });
  }

  /** Run causal provenance `why` query (defaults to `whySummary(20)`). */
  async why(query: WhyQuery = whySummary(DEFAULT_WHY_LIMIT)): Promise<BlazeResponse> {
    return this.rpc({
      cmd: "why",
      query,
    });
  }
}
