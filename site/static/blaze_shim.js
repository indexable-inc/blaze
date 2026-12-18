// Minimal vanilla ES2022 loader & DOM shim for `crates/blaze-site-wasm` (zero TS, zero bundler).
const scriptEl = document.currentScript || document.querySelector('script[data-wasm]');
const wasmUrl = scriptEl?.dataset?.wasm || './blaze_site.wasm';
const enc = new TextEncoder();
const dec = new TextDecoder('utf-8', {fatal: true});
const lifetime = new AbortController();
const {signal} = lifetime;
const scores = ['cargo', 'blaze'].map(name => ({
  bar: `[data-bar="${name}"]`, value: `[data-v="${name}"]`, pct: name + 'Pct', text: name + 'Text',
}));

let wasm = null;
let handle = 0;
let rafId = null;

// wasm32 returns signed JS integers. Reacquire the buffer after every possible grow.
function span(ptr, len) {
  const buffer = wasm.memory.buffer;
  if (!ptr || len > buffer.byteLength - ptr) throw new RangeError('Invalid WASM buffer');
  return new Uint8Array(buffer, ptr, len);
}

function readOut() {
  const ptr = wasm.site_wasm_out_ptr(handle) >>> 0;
  const len = wasm.site_wasm_out_len(handle) >>> 0;
  return len ? dec.decode(span(ptr, len)) : '';
}

function callStr(fn, arg, ...prefix) {
  const bytes = enc.encode(arg);
  const len = bytes.length;
  if (len > 0x7fffffff) throw new RangeError('Input exceeds wasm32 allocation limit');
  const ptr = len ? wasm.site_wasm_alloc(handle, len) >>> 0 : 0;
  const input = len ? span(ptr, len) : null;
  try {
    input?.set(bytes);
    const rc = fn(handle, ...prefix, ptr, len);
    if (rc !== 0) throw new Error('WASM call failed with status ' + rc);
  } finally {
    if (len) wasm.site_wasm_dealloc(handle, ptr, len);
  }
}

function dispatch(code, arg = '', source) {
  callStr(wasm.site_wasm_dispatch, arg, code);
  applyPatches(readOut(), source);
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
        delete cmd.dataset.state;
        cmd.dataset.copy = p.b;
        const pr = cmd.querySelector('.cmd-prompt');
        const ln = cmd.querySelector('.cmd-line');
        if (pr) pr.textContent = p.c;
        if (ln) ln.textContent = p.b;
      }
    }
  } else if (p.op === 'copy') {
    copyCommand(source, p.a).catch(report);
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
  }
}

function setReplayLabel(project, running) {
  const label = document.querySelector('[data-run-label]');
  label.textContent = running ? 'Skip' : 'Replay';
  label.closest('button').setAttribute('aria-label', running ? `Skip ${project} replay` : `Replay ${project}`);
}

function tick(now) {
  rafId = null;
  const more = wasm.site_wasm_tick(handle, Math.round(now) >>> 0);
  if (more < 0) throw new Error('WASM tick failed with status ' + more);
  applyPatches(readOut());
  rafId = more > 0 ? requestAnimationFrame(tick) : null;
}

async function fetchAsset(url) {
  const res = await fetch(url, {signal});
  if (!res.ok) throw new Error(url + ' returned HTTP ' + res.status);
  return res;
}

async function boot() {
  const res = await fetchAsset(wasmUrl);
  const inst = WebAssembly.instantiateStreaming && res.headers.get('content-type') === 'application/wasm'
    ? await WebAssembly.instantiateStreaming(res, {})
    : await WebAssembly.instantiate(await res.arrayBuffer(), {});
  if (signal.aborted) return;
  wasm = inst.instance.exports;
  handle = wasm.site_wasm_new() >>> 0;
  if (!handle) throw new Error('Could not allocate WASM client');
  for (const row of document.querySelectorAll('button.pick[data-pick]')) row.disabled = false;
  document.querySelector('.board-run')?.removeAttribute('hidden');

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
  }, {signal});

  const paths = [...document.querySelectorAll('nav.paths a.path')];
  for (const [index, path] of paths.entries()) {
    path.addEventListener('keydown', e => {
      if (e.altKey || e.ctrlKey || e.metaKey || e.shiftKey) return;
      if (e.key !== 'ArrowUp' && e.key !== 'ArrowDown') return;
      e.preventDefault();
      const step = e.key === 'ArrowDown' ? 1 : -1;
      paths[(index + step + paths.length) % paths.length].focus();
    }, {signal});
  }

  document.addEventListener('keydown', (e) => {
    if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === 'k') { e.preventDefault(); openSearch(); }
  }, {signal});
}

// Decode only the fixed query_search_html wire format in blaze-site-wasm/src/state.rs.
function unescapeField(field) {
  const entities = {amp: '&', lt: '<', gt: '>', quot: '"', middot: '·'};
  return field.replace(/&(amp|lt|gt|quot|middot);/g, (_, name) => entities[name]);
}

function renderResults(ul, raw) {
  const results = document.createDocumentFragment();
  if (raw === '<li class="none">No matching pages.</li>') {
    const li = document.createElement('li');
    li.className = 'none';
    li.textContent = 'No matching pages.';
    results.append(li);
  } else {
    const row = /<li><a href="([^"<>]*)"><span class="t">([^<>]*)<\/span><span class="p">([^<>]*)<\/span><\/a><\/li>/y;
    while (row.lastIndex < raw.length) {
      const match = row.exec(raw);
      if (!match) throw new Error('Unexpected WASM search result format');
      const li = document.createElement('li');
      const link = document.createElement('a');
      const href = unescapeField(match[1]);
      // Match blaze-site/src/href.rs. Rust trims Unicode White_Space, which excludes U+FEFF.
      const rejected = href.startsWith('//') || /^\p{White_Space}|\p{White_Space}$/u.test(href)
        || /[\x00-\x1f\x7f-\x9f\\]/.test(href)
        || (/^[^/:?#]*:/.test(href) && !/^(?:https?|mailto|tel):/i.test(href));
      link.setAttribute('href', rejected ? '#' : href);
      for (const [name, field] of [['t', match[2]], ['p', match[3]]]) {
        const span = document.createElement('span');
        span.className = name;
        span.textContent = unescapeField(field);
        link.append(span);
      }
      li.append(link);
      results.append(li);
    }
  }
  ul.replaceChildren(results);
}

async function loadSearch(dlg, inp, ul) {
  const res = await fetchAsset(dlg.dataset.searchUrl || './search.json');
  const json = dec.decode(await res.arrayBuffer());
  if (signal.aborted) return;
  if (!Array.isArray(JSON.parse(json))) throw new Error('Expected a search index array');
  callStr(wasm.site_wasm_load_search, json);
  inp.addEventListener('input', () => {
    callStr(wasm.site_wasm_query_search, inp.value);
    renderResults(ul, readOut());
  }, {signal});
}

let searchReady;
function openSearch() {
  const dlg = document.getElementById('search-dialog');
  const inp = document.getElementById('search-input');
  const ul = document.getElementById('search-results');
  if (!dlg || !inp || !ul) return;
  searchReady ??= loadSearch(dlg, inp, ul).catch(err => {
    searchReady = null;
    throw err;
  });
  searchReady.then(() => {
    if (signal.aborted) return;
    if (!dlg.open) dlg.showModal();
    inp.focus();
  }).catch(report);
}

function report(err) {
  if (!signal.aborted) console.error('[blaze-site-wasm]', err);
}

window.addEventListener('pagehide', event => {
  if (event.persisted) return;
  lifetime.abort();
  if (rafId !== null) cancelAnimationFrame(rafId);
  clearCopy();
  if (handle) wasm.site_wasm_free(handle);
  handle = 0;
  wasm = null;
}, {signal});

boot().catch(report);
