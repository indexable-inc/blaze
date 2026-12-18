// The still is the first frame of first-fire.sim. Only load the simulation while
// a desktop visitor can see it, independently of the install and search runtime.
const figure = document.querySelector('figure.print');
const desktop = matchMedia('(min-width: 821px) and (prefers-reduced-motion: no-preference)');
const asset = path => new URL(path, import.meta.url).href;
const source = asset('js/hero.js');
let visible = false;
let loading = false;
let failed = false;
let scene;
let frame;
let soundWanted = false;
let watchedAudio;

// The scene fades its own mix, but leaves the shared context running for
// the piano. Suspend it when neither player needs it, including if the sound
// module finishes loading after the user has muted or left the scene.
function syncAudio() {
  const world = globalThis[Symbol.for('blaze.sharedAudioWorld')];
  if (!world?.ctx || world.pianoPlaying) return;
  if (watchedAudio !== world) {
    watchedAudio = world;
    world.onStateChange(syncAudio);
  }
  const ctx = world.ctx;
  const play = scene && visible && !document.hidden && soundWanted;
  const operation = play && ctx.state === 'suspended' ? ctx.resume()
    : !play && ctx.state === 'running' ? ctx.suspend() : null;
  operation?.catch(error => console.warn('[first-fire] Audio state change failed:', error));
}

// The same module builds geometry in a worker and renders it on the page.
function makeModel() {
  const worker = new Worker(source, { type: 'module', name: 'hero-model' });
  let begin, cancel;
  const started = new Promise(resolve => { begin = resolve; });
  const model = new Promise((resolve, reject) => {
    cancel = reject;
    worker.onmessage = ({ data }) => {
      if (data.started) begin();
      else if (data.failed) reject(new Error(data.failed));
      else resolve(data);
    };
    worker.onerror = event => reject(new Error(event.message));
    worker.onmessageerror = () => reject(new Error('Unreadable scene geometry'));
  });
  const finish = () => { begin(); worker.terminate(); };
  model.then(finish, finish);
  worker.postMessage({ phone: false });
  return { phone: false, started, model, stop() { cancel(new Error('Scene stopped')); } };
}

function stop() {
  cancelAnimationFrame(frame);
  const current = scene;
  scene = null;
  soundWanted = false;
  current?.stop();
  syncAudio();
}

function fail(reason) {
  failed = true;
  stop();
  console.warn('[first-fire] Keeping the still artwork:', reason);
}

// Measure visible time after the first GPU draw. Ignore the first second after
// startup or resume, and tolerate an isolated slow window during page loads.
function watchPacing() {
  cancelAnimationFrame(frame);
  if (!visible || document.hidden || !figure.hasAttribute('data-live')) return;
  let start = performance.now() + 1000;
  let count = 0, slow = 0;
  function sample(now) {
    if (now >= start) {
      count++;
      const elapsed = now - start;
      if (elapsed >= 2000) {
        slow = count * 1000 < 24 * elapsed ? slow + 1 : 0;
        if (slow === 2) return fail('Sustained frame rate below 24 fps');
        start = now;
        count = 0;
      }
    }
    frame = requestAnimationFrame(sample);
  }
  frame = requestAnimationFrame(sample);
}

function eligible() {
  return desktop.matches && !navigator.connection?.saveData && !failed;
}

async function sync() {
  if (!eligible()) return stop();
  // The engine itself suspends drawing out of view or in a hidden tab.
  syncAudio();
  if (scene) return watchPacing();
  if (loading || !visible || document.hidden) return;
  loading = true;
  try {
    const adapter = await navigator.gpu.requestAdapter({ powerPreference: 'high-performance' });
    if (!adapter) return fail('No WebGPU adapter');
    const info = adapter.info;
    if (info?.isFallbackAdapter || adapter.isFallbackAdapter ||
        /swiftshader|llvmpipe|software|\bwarp\b/i.test([info?.architecture, info?.device, info?.description].join(' '))) {
      return fail('Software WebGPU adapter');
    }
    if (!eligible() || !visible || document.hidden) return;
    const { default: mount } = await import(source);
    if (!eligible() || !visible || document.hidden) return;
    // The original engine treats a missing preference as permission on a
    // scene click. Start muted and let its speaker button manage the choice.
    try {
      if (!sessionStorage.getItem('bz.sound')) sessionStorage.setItem('bz.sound', 'off');
    } catch {
      // Storage can be disabled. The hero-sound handler below still enforces
      // an explicit sound choice without blocking the simulation.
    }
    const model = makeModel();
    try {
      scene = mount(figure, model, () => fail('Scene initialization failed'));
    } catch (error) {
      model.stop();
      throw error;
    }
  } catch (error) {
    fail(error);
  } finally {
    loading = false;
  }
}

if (figure && navigator.gpu && window.Worker && window.IntersectionObserver) {
  figure.addEventListener('hero-sound', ({ detail }) => {
    // With no stored preference the historical player tries to start audio
    // on a scene click. Its own mute control cancels that before import resolves.
    if (detail.via === 'scene' && detail.on && !soundWanted) {
      document.querySelector('button.print-sound[aria-pressed="true"]')?.click();
      return;
    }
    soundWanted = detail.on;
    syncAudio();
  });
  Object.assign(figure.dataset, {
    hero: source, heroSound: asset('js/hero-sound.js'), heroState: asset('brand/first-fire.sim'),
    igniter: asset('sound/igniter.wav'), thorn: asset('sound/thorn.wav'), squirrel: asset('sound/squirrel.wav'),
  });
  new MutationObserver(() => {
    if (!figure.hasAttribute('data-live')) return;
    const current = scene;
    const context = figure.querySelector('.print-live').getContext('webgpu');
    context?.getConfiguration?.()?.device.lost.then(info => {
      if (scene === current) fail(info.message || 'WebGPU device lost');
    });
    watchPacing();
  }).observe(figure, { attributes: true, attributeFilter: ['data-live'] });
  desktop.addEventListener('change', sync);
  navigator.connection?.addEventListener('change', sync);
  document.addEventListener('visibilitychange', sync);
  new IntersectionObserver(entries => {
    visible = entries.at(-1).isIntersecting;
    sync();
  }).observe(figure);
}
