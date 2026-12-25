// Browser bindings for the mixer. Each AudioWorklet runs the same compiled
// module in a separate instance, without page state or shared memory.
import {decks} from './decks.js';

if (typeof registerProcessor === 'function') {
  registerProcessor('blaze-channel', class extends AudioWorkletProcessor {
    constructor({processorOptions}) {
      super();
      const w = this.w = new WebAssembly.Instance(processorOptions.module).exports;
      if (!w.channel_setup(sampleRate)) throw Error('Unsupported audio device rate');
      this.port.onmessage = ({data}) => {
        if (data === null) this.closed = true;
        else if (data === 'reset') w.channel_setup(sampleRate);
        else if (data instanceof Float64Array) {
          for (let i=0;i<data.length;i+=5)
            w.channel_effect(data[i],data[i+1],data[i+2],data[i+3],data[i+4]);
        }
        else w.channel_trigger(currentTime,...data);
      };
    }

    process(_, [output]) {
      if (this.closed) return false;
      const n = output[0].length, w = this.w;
      if (!w.channel_render(n)) return false;
      if (this.size !== n) {
        this.size = n;
        this.planes = output.map((_,i) => new Float32Array(w.memory.buffer,w.channel_plane(i),n));
      }
      for (let i = 0; i < output.length; i++) output[i].set(this.planes[i]);
      return true;
    }
  });
}

function connect(ac,settings,channels,w) {
  const filter = (type,frequency) => new BiquadFilterNode(ac,{type,frequency,Q:settings.q});
  const master = new GainNode(ac,{gain:0});
  const limiter = new DynamicsCompressorNode(ac,settings.limiter);
  const meter = new AnalyserNode(ac,{fftSize:settings.meter});
  master.connect(limiter).connect(meter).connect(ac.destination);
  const split = meter.connect(ac.createChannelSplitter(2));
  const analysers = [meter];
  const buses = channels.map((p,i) => {
    const peak = new AnalyserNode(ac,{fftSize:settings.peak});
    split.connect(peak,i);
    analysers.push(peak);
    const low = filter('lowshelf',p.low[0]), high = filter('highshelf',p.high[0]);
    const hp = filter('highpass',p.hp), lp = filter('lowpass',p.lp);
    const gate = ac.createGain(), duck = ac.createGain(), fade = ac.createGain();
    if (p.drive) {
      const {points,oversample,tone} = settings.bass;
      const curve = Float32Array.from({length:points},(_,j) => w.mixer_drive(j));
      gate.connect(new WaveShaperNode(ac,{curve,oversample})).connect(filter('lowpass',tone)).connect(low);
    } else gate.connect(low);
    low.connect(high).connect(hp).connect(lp).connect(duck).connect(fade).connect(master);
    return {gate,duck,low,high,hp,lp,fade};
  });
  const samples = analysers.map(a => new Float32Array(a.fftSize));
  return {master,buses,inputs:buses.map(b => b.low),sample() {
    analysers.forEach((a,i) => {
      const s = samples[i];
      a.getFloatTimeDomainData(s);
      for (let j=0;j<s.length;j+=8)
        w.mixer_samples(i,j,s[j],s[j+1],s[j+2],s[j+3],s[j+4],s[j+5],s[j+6],s[j+7]);
    });
  }};
}

export function audio(w,module,text,send,control,patch) {
  const settings = JSON.parse(text(w.mixer_graph()));
  const files = decks(send);
  let ac, registration, graph, sources, opening, timer, release, closing;
  let ambient, pending;

  async function context() {
    ac ??= new AudioContext({latencyHint:'interactive'});
    registration ??= ac.audioWorklet.addModule(import.meta.url);
    await Promise.all([ac.resume(),registration]);
  }

  function channel() {
    return new AudioWorkletNode(ac,'blaze-channel',{
      numberOfInputs:0,outputChannelCount:[2],processorOptions:{module}
    });
  }

  function flush() {
    if (!ambient && pending) return;
    const n = w.effect_words();
    if (!ambient || !n) return;
    const data = new Float64Array(w.memory.buffer,w.effects(),n).slice();
    ambient.port.postMessage(data,[data.buffer]);
  }

  function wake() {
    if (pending || (ambient && ac.state === 'running')) return;
    pending = context().then(() => {
      if (!ambient) {
        ambient = channel();
        ambient.onprocessorerror = e => {
          console.warn(e);
          ambient.disconnect();
          ambient = undefined;
        };
        ambient.connect(ac.destination);
      }
      flush();
    }).catch(error => {
      registration = undefined;
      console.warn(error);
    }).finally(() => pending = undefined);
  }

  function dispose() {
    clearTimeout(release);
    for (const node of closing ?? []) {
      node.onprocessorerror = null;
      node.port.postMessage(null);
      node.disconnect();
      node.port.close();
    }
    closing = undefined;
  }

  function stop() {
    opening = undefined;
    if (!sources) return;
    clearInterval(timer);
    closing = sources;
    sources = undefined;
    graph.master.gain.setTargetAtTime(settings.close[0],ac.currentTime,settings.close[1]);
    release = setTimeout(dispose,settings.release);
  }

  async function start(channels) {
    const request = opening = {};
    try {
      await context();
      if (opening !== request) return;
      dispose();
      graph ??= connect(ac,settings,channels,w);
      sources = [];
      for (const bus of graph.buses) {
        const source = channel();
        source.onprocessorerror = () => { if (sources?.includes(source)) send(settings.error); };
        source.connect(bus.gate);
        sources.push(source);
        bus.duck.gain.cancelScheduledValues(ac.currentTime);
        bus.duck.gain.setValueAtTime(1,ac.currentTime);
      }
      graph.master.gain.setTargetAtTime(settings.open[0],ac.currentTime,settings.open[1]);
      timer = setInterval(() => {
        patch(control(settings.tick,0));
        sync();
      },settings.interval);
      sync();
      opening = undefined;
    } catch (error) {
      if (opening !== request) return;
      registration = undefined;
      console.warn(error);
      send(settings.error);
    }
  }

  function sync() {
    const now = ac?.currentTime ?? 0;
    const plan = JSON.parse(text(w.mixer_plan(now,+!!sources)));
    files(plan,ac,sources && graph.inputs);
    if (!plan.active) return stop();
    if (!sources) {
      if (!opening) start(plan.channels);
      return;
    }
    const set = (param,value) => param.setTargetAtTime(value,now,settings.smooth);
    plan.channels.forEach((p,i) => {
      const b = graph.buses[i];
      if (plan.reset) {
        sources[i].port.postMessage('reset');
        b.duck.gain.cancelScheduledValues(now);
        b.duck.gain.setValueAtTime(1,now);
      }
      b.high.frequency.value = p.high[0];
      set(b.gate.gain,p.gate);
      set(b.hp.frequency,p.hp);
      set(b.lp.frequency,p.lp);
      set(b.low.gain,p.low[1]);
      set(b.high.gain,p.high[1]);
      set(b.fade.gain,p.fade);
    });
    for (const {channel,duck,drum} of plan.events) {
      if (duck) for (const args of duck) graph.buses[channel].duck.gain.setTargetAtTime(...args);
      if (drum) sources[channel].port.postMessage(drum);
    }
  }

  function visibility(hidden = document.hidden) {
    if (w.mixer_blocked(+hidden)) send(settings.stop);
  }
  document.addEventListener('visibilitychange',() => {
    visibility();
    if (!ac) return;
    if (document.hidden) {
      w.effect_input(4,0,0,0);
      flush();
      ac.suspend();
    } else ac.resume();
  });
  const pads = '#audio .pad';
  for (const pad of document.querySelectorAll(pads)) {
    pad.onpointerdown = e => {
      if (e.button || !e.isPrimary) return;
      pad.setPointerCapture(e.pointerId);
      send(pad.dataset.control,settings.press);
    };
    pad.onpointermove = e => {
      if (!pad.hasPointerCapture(e.pointerId)) return;
      const next = document.elementFromPoint(e.clientX,e.clientY)?.closest(pads);
      if (next) send(next.dataset.control,settings.paint);
    };
    pad.onclick = e => {
      e.stopPropagation();
      if (!e.detail) send(pad.dataset.control,settings.press);
    };
  }
  return {sync,visibility,wake,flush,view:el => t => {
    if (sources) graph.sample();
    patch(text(w.view(+el.dataset.surface,t,el.clientWidth,el.clientHeight)),el);
  }};
}
