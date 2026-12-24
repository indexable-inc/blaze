// The page's side of the sound. A browser gives no sound before the first press, so nothing plays until then.
{
let ac = null, gate = 1, node = null, queue = [], starting = false; const beds = {};
async function wake() {
  if (ac) { if (ac.state !== 'running') ac.resume(); return; } if (starting) return; starting = true;
  try { const a = new AudioContext({ latencyHint: 'interactive' }); await a.audioWorklet.addModule('synth.js'); node = new AudioWorkletNode(a, 'blaze-sound', { numberOfInputs: 0, outputChannelCount: [2] }); node.connect(a.destination); ac = a; a.resume(); send(['vol', 1]); } catch (e) { console.warn('No sound:', e); }
}
function send(m) { if (!node) return; if (!queue.length) queueMicrotask(() => { node.port.postMessage(queue); queue = []; }); queue.push(m); }
const Sound = window.Sound = {
  wake, get on() { return !!node && ac.state === 'running'; }, get now() { return ac?.currentTime ?? 0; }, get context() { return ac; },
  /** While a frame of an object runs: 0 if nobody has pressed that object lately. */ through(v) { gate = v; }, play(...m) { if (Sound.on && gate > .05) send(m); }, bed(name, v, p = 0, x = 0) { v *= gate; v = v < .004 ? 0 : v; const o = beds[name] ??= [0, 0]; if (!Sound.on || Math.abs(o[0] - v) < .004 && Math.abs(o[1] - p) < .05 && (v > 0) === (o[0] > 0)) return; beds[name] = [v, p]; send(['bed', name, v, p, x]); },
  hush() { for (const k in beds) beds[k] = [0, 0]; send(['hush']); },
};
for (const t of ['pointerdown', 'keydown']) addEventListener(t, wake, { capture: true, passive: true });
document.addEventListener('visibilitychange', () => { if (!ac) return; if (document.hidden) { Sound.hush(); ac.suspend(); } else ac.resume(); });
}
