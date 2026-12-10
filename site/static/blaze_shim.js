// Minimal vanilla ES2022 loader & DOM shim for `crates/blaze-site-wasm` (zero TS, zero bundler).
const scriptEl = document.currentScript || document.querySelector('script[data-wasm]');
const wasmUrl = scriptEl?.dataset?.wasm || './blaze_site.wasm';
const enc = new TextEncoder();
const dec = new TextDecoder('utf-8');

let wasm = null;
let handle = 0;
let rafId = 0;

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

function dispatch(code, arg = '') {
  if (!wasm) return;
  const raw = callStr(wasm.site_wasm_dispatch, arg, code);
  if (!raw) return;
  for (const p of JSON.parse(raw)) applyPatch(p);
}

function applyPatch(p) {
  if (p.op === 'os') {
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
    navigator.clipboard?.writeText(p.a).catch(() => {});
  } else if (p.op === 'pick') {
    for (const btn of document.querySelectorAll('button.pick[data-pick]')) {
      const on = btn.dataset.pick === p.a;
      btn.setAttribute('aria-pressed', String(on));
      btn.toggleAttribute('data-running', on && p.b === 'running');
    }
    if (p.b === 'running') {
      startTickLoop();
    } else if (rafId) {
      cancelAnimationFrame(rafId);
      rafId = 0;
    }
  } else if (p.op === 'bars') {
    const row = document.querySelector(`button.pick[data-pick="${CSS.escape(p.target)}"]`);
    if (!row) return;
    for (const el of row.querySelectorAll('[data-bar="cargo"]')) el.setAttribute('width', p.cargoPct);
    for (const el of row.querySelectorAll('[data-bar="blaze"]')) el.setAttribute('width', p.blazePct);
    const cv = row.querySelector('[data-v="cargo"]');
    const bv = row.querySelector('[data-v="blaze"]');
    if (cv) cv.textContent = p.cargoText;
    if (bv) bv.textContent = p.blazeText;
    if (p.done) row.removeAttribute('data-running');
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

function startTickLoop() {
  if (rafId) cancelAnimationFrame(rafId);
  const step = (now) => {
    const more = wasm.site_wasm_tick(handle, Math.round(now) >>> 0);
    const raw = readOut();
    if (raw) for (const p of JSON.parse(raw)) applyPatch(p);
    rafId = more > 0 ? requestAnimationFrame(step) : 0;
  };
  rafId = requestAnimationFrame(step);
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
    if (cp) {
      dispatch(2, cp.dataset.copy || '');
      cp.dataset.state = 'copied';
      setTimeout(() => delete cp.dataset.state, 1800);
      return;
    }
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
    if (tip) dispatch(8, tip.dataset.tip || '');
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
