// All WebGPU surfaces in a document share a device, including concurrent first paints.
let current;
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
