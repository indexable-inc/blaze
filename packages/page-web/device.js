// All WebGPU surfaces in a document share a device, including concurrent first paints.
let current;
export function unavailable(canvas,error) {
  console.warn('WebGPU surface unavailable.',error);
  const note = document.createElement('p');
  note.className = 'hint';
  note.setAttribute('role','status');
  note.textContent = canvas.getAttribute('aria-label') + ' — This demo needs hardware WebGPU.';
  canvas.replaceWith(note);
}

export function device() {
  if (!current) {
    const request = (async () => {
      const adapter = await navigator.gpu?.requestAdapter({powerPreference:'high-performance'});
      if (!adapter || adapter.info?.isFallbackAdapter) throw Error('Hardware WebGPU unavailable.');
      return adapter.requestDevice();
    })();
    const reset = () => { if (current === request) current = undefined; };
    current = request;
    request.then(gpu => gpu.lost.then(reset),reset);
  }
  return current;
}
