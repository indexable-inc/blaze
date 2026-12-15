// Minimal vanilla ES2022 loader & DOM shim for `crates/blaze-site-wasm` (zero TS, zero bundler).
const scriptEl = document.currentScript || document.querySelector('script[data-wasm]');
const wasmUrl = scriptEl?.dataset?.wasm || './blaze_site.wasm';
const enc = new TextEncoder();
const dec = new TextDecoder('utf-8');
const scores = ['cargo', 'blaze'].map(name => ({
  bar: `[data-bar="${name}"]`, value: `[data-v="${name}"]`, pct: name + 'Pct', text: name + 'Text',
}));

let wasm = null;
let handle = 0;
let rafId = null;

function readOut() {
  const ptr = wasm.site_wasm_out_ptr(handle);
  const len = wasm.site_wasm_out_len(handle);
  return len ? dec.decode(new Uint8Array(wasm.memory.buffer, ptr, len)) : '';
}

function callStr(fn, arg, ...prefix) {
  const bytes = enc.encode(arg);
  const ptr = bytes.length ? wasm.site_wasm_alloc(handle, bytes.length) : 0;
  if (bytes.length) new Uint8Array(wasm.memory.buffer, ptr, bytes.length).set(bytes);
  const rc = fn(handle, ...prefix, ptr, bytes.length);
  if (bytes.length) wasm.site_wasm_dealloc(handle, ptr, bytes.length);
  return rc === 0 ? readOut() : '';
}

function dispatch(code, arg = '', source) {
  if (wasm) applyPatches(callStr(wasm.site_wasm_dispatch, arg, code), source);
}

function applyPatches(raw, source) {
  if (raw) JSON.parse(raw).forEach(p => applyPatch(p, source));
}

// A new request or platform switch invalidates both pending writes and their feedback.
let activeCopy;
function clearCopy() {
  if (!activeCopy) return;
  const {source, status, timer} = activeCopy;
  clearTimeout(timer);
  delete source.dataset.state;
  if (status) status.textContent = '';
  activeCopy = null;
}

async function copyCommand(source, text) {
  clearCopy();
  const status = source.closest('.install')?.querySelector('[data-cmd-said]');
  const request = {source, status};
  activeCopy = request;
  const focus = document.activeElement;
  try {
    await navigator.clipboard.writeText(text);
  } catch {
    if (activeCopy !== request) return;
    source.dataset.state = 'failed';
    if (status) status.textContent = 'Copy unavailable. Select and copy the command manually.';
    const line = source.querySelector('.cmd-line') || source.closest('.cmd')?.querySelector('pre code');
    if (line && document.activeElement === focus) document.getSelection()?.selectAllChildren(line);
    return;
  }
  if (activeCopy !== request) return;
  source.dataset.state = 'copied';
  if (status) status.textContent = 'Copied';
  request.timer = setTimeout(clearCopy, 1800);
}

function applyPatch(p, source) {
  if (p.op === 'os') {
    clearCopy();
    for (const box of document.querySelectorAll('.install')) {
      box.dataset.os = p.a;
      for (const tab of box.querySelectorAll('button.os-tab[data-os-pick]')) {
        tab.setAttribute('aria-selected', String(tab.dataset.osPick === p.a));
      }
      const cmd = box.querySelector('code.cmd[data-copy]');
      if (cmd) {
        cmd.dataset.copy = p.b;
        const pr = cmd.querySelector('.cmd-prompt');
        const ln = cmd.querySelector('.cmd-line');
        if (pr) pr.textContent = p.c;
        if (ln) ln.textContent = p.b;
      }
    }
  } else if (p.op === 'copy') {
    copyCommand(source, p.a);
  } else if (p.op === 'pick') {
    for (const btn of document.querySelectorAll('button.pick[data-pick]')) {
      const on = btn.dataset.pick === p.a;
      btn.setAttribute('aria-pressed', String(on));
      btn.toggleAttribute('data-running', on && p.b === 'running');
    }
    setReplayLabel(p.a, p.b === 'running');
    if (rafId !== null) cancelAnimationFrame(rafId);
    rafId = p.b === 'running' ? requestAnimationFrame(tick) : null;
  } else if (p.op === 'bars') {
    const row = document.querySelector(`button.pick[data-pick="${CSS.escape(p.target)}"]`);
    if (!row) return;
    for (const {bar, value, pct, text} of scores) {
      for (const el of row.querySelectorAll(bar)) el.setAttribute('width', p[pct]);
      const label = row.querySelector(value);
      if (label) label.textContent = p[text];
    }
    if (p.done) {
      row.removeAttribute('data-running');
      setReplayLabel(p.target, false);
    }
  } else if (p.op === 'sidebar') {
    document.documentElement.classList.toggle('side-shut', p.a === 'shut');
  } else if (p.op === 'drawer') {
    document.querySelector('.side')?.classList.toggle('open', p.a === 'open');
  } else if (p.op === 'path_cursor') {
    const idx = Number(p.a);
    document.querySelectorAll('.paths .path').forEach((el, i) => el.classList.toggle('path-on', i === idx));
  } else if (p.op === 'tip') {
    const pop = document.getElementById('tip-pop');
    if (pop) { pop.textContent = p.b; pop.hidden = p.a !== 'show'; }
  }
}

function setReplayLabel(project, running) {
  const label = document.querySelector('[data-run-label]');
  label.textContent = running ? 'Skip' : 'Run it';
  label.closest('button').setAttribute('aria-label', running ? `Skip ${project} replay` : `Run it again for ${project}`);
}

function tick(now) {
  const more = wasm.site_wasm_tick(handle, Math.round(now) >>> 0);
  applyPatches(readOut());
  rafId = more > 0 ? requestAnimationFrame(tick) : null;
}

async function boot() {
  const res = await fetch(wasmUrl);
  const inst = WebAssembly.instantiateStreaming
    ? await WebAssembly.instantiateStreaming(res, {}).catch(async () => WebAssembly.instantiate(await (await fetch(wasmUrl)).arrayBuffer(), {}))
    : await WebAssembly.instantiate(await res.arrayBuffer(), {});
  wasm = inst.instance.exports;
  handle = wasm.site_wasm_new();

  document.addEventListener('click', (e) => {
    const os = e.target.closest?.('button.os-tab[data-os-pick]');
    if (os) return dispatch(1, os.dataset.osPick || 'unix');
    const cp = e.target.closest?.('[data-copy]');
    if (cp) return dispatch(2, cp.dataset.copy || '', cp);
    const pk = e.target.closest?.('button.pick[data-pick]');
    if (pk) return dispatch(3, pk.dataset.pick || '');
    if (e.target.closest?.('[data-run]')) return dispatch(4, '');
    if (e.target.closest?.('[data-side-toggle]')) return dispatch(5, '');
    if (e.target.closest?.('[data-drawer-open]')) { e.preventDefault(); return dispatch(6, 'open'); }
    if (e.target.closest?.('[data-drawer-close]')) { e.preventDefault(); return dispatch(6, 'close'); }
    if (e.target.closest?.('[data-search-open]')) openSearch();
  });

  document.addEventListener('pointerover', (e) => {
    const tip = e.target.closest?.('[data-tip]');
    if (!tip) return;
    const key = tip.dataset.tip;
    const note = document.getElementById(key);
    dispatch(8, note ? note.textContent : key);
  });
  document.addEventListener('pointerout', (e) => {
    if (e.target.closest?.('[data-tip]')) dispatch(9, '');
  });

  document.addEventListener('keydown', (e) => {
    if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === 'k') { e.preventDefault(); openSearch(); }
  });
}

let searchLoaded = false;
async function openSearch() {
  const dlg = document.getElementById('search-dialog');
  const inp = document.getElementById('search-input');
  const ul = document.getElementById('search-results');
  if (!dlg || !inp || !ul) return;
  if (!searchLoaded && wasm) {
    searchLoaded = true;
    const json = await fetch(dlg.dataset.searchUrl || './search.json').then((r) => r.text()).catch(() => '[]');
    callStr(wasm.site_wasm_load_search, json);
  }
  inp.oninput = () => { ul.innerHTML = callStr(wasm.site_wasm_query_search, inp.value); };
  dlg.showModal();
  inp.focus();
}

boot().catch((err) => console.error('[blaze-site-wasm]', err));
