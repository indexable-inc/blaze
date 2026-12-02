#!/usr/bin/env bun
/**
 * Programmatic 48 kHz stereo minimalist soundtrack & tactile SFX synthesizer
 * for the Blaze v0.2 launch video. Zero external dependencies.
 */
import { readFileSync, writeFileSync } from "node:fs";

const args = process.argv.slice(2);
const outPath = args[0] || "out/soundtrack.wav";
const cfgPath = args[1] || new URL("./config.json", import.meta.url).pathname;
const cfg = JSON.parse(readFileSync(cfgPath, "utf8"));

const SR = 48000;
const DUR = cfg.durationSeconds || 48.0;
const N = Math.round(SR * DUR);
const L = new Float32Array(N);
const R = new Float32Array(N);

// Deterministic PRNG for smooth filtered noise whooshes
let seed = 13379001;
function rand() {
  seed = (seed * 1664525 + 1013904223) >>> 0;
  return (seed / 4294967296) * 2 - 1;
}

const midiToHz = (m) => 440 * Math.pow(2, (m - 69) / 12);

// Scene harmonic progression (Apple/Linear modern dark-tech voicings)
const CHORDS = [
  { start: 0.0,  end: 5.0,  notes: [38, 50, 57, 64, 65] }, // Dm9 (warm mysterious intro)
  { start: 5.0,  end: 13.5, notes: [34, 46, 53, 62, 65] }, // BbMaj9 (energetic lift)
  { start: 13.5, end: 21.5, notes: [36, 48, 55, 62, 64] }, // Cadd9 (driving forward)
  { start: 21.5, end: 28.5, notes: [41, 53, 57, 64, 67] }, // FMaj9 (clean, pure TigerStyle)
  { start: 28.5, end: 35.5, notes: [43, 55, 58, 62, 69] }, // Gm9 (focused architectural)
  { start: 35.5, end: 43.0, notes: [45, 52, 57, 62, 67] }, // A7sus4 (electric silicon lift)
  { start: 43.0, end: 48.0, notes: [38, 50, 57, 62, 66] }, // D5/Maj9 (confident bright resolution)
];

// 1. Warm evolving stereo pad + deep sub bass
for (const ch of CHORDS) {
  const i0 = Math.max(0, Math.floor((ch.start - 0.35) * SR));
  const i1 = Math.min(N, Math.ceil((ch.end + 0.55) * SR));
  const freqs = ch.notes.map(midiToHz);
  for (let i = i0; i < i1; i++) {
    const t = i / SR;
    // Smooth crossfade envelope
    const fin = Math.min(1, Math.max(0, (t - (ch.start - 0.35)) / 0.75));
    const fout = Math.min(1, Math.max(0, ((ch.end + 0.55) - t) / 0.85));
    const env = fin * fin * (3 - 2 * fin) * fout * fout * (3 - 2 * fout);
    const swell = 0.84 + 0.16 * Math.sin(t * 1.15);

    let sl = 0, sr = 0;
    for (let k = 0; k < freqs.length; k++) {
      const f = freqs[k];
      const amp = k === 0 ? 0.14 : (k === 1 ? 0.085 : 0.052);
      // Slight stereo detune for lush cinema width
      const det = k === 0 ? 0 : (k % 2 === 0 ? 0.0022 : -0.0022);
      const vL = Math.sin(2 * Math.PI * f * (1 + det) * t) + 0.18 * Math.sin(4 * Math.PI * f * (1 + det) * t);
      const vR = Math.sin(2 * Math.PI * f * (1 - det) * t + 0.4) + 0.18 * Math.sin(4 * Math.PI * f * (1 - det) * t + 0.4);
      sl += vL * amp;
      sr += vR * amp;
    }
    L[i] += sl * env * swell;
    R[i] += sr * env * swell;
  }
}

// 2. Subtle crystalline 120 BPM pulse arpeggio (scenes 2..6, keeps momentum alive!)
const ARP_NOTES = [62, 69, 72, 74, 76, 74, 72, 69]; // D4 A4 C5 D5 E5...
for (let step = 0; step < Math.floor(DUR * 4); step++) {
  const t0 = step * 0.25; // 16th-note / 8th-note modern tech grid at 120 BPM
  if (t0 < 4.75 || t0 > 43.25) continue;
  // Subtle velocity groove
  const accent = (step % 4 === 0) ? 1.0 : (step % 2 === 0 ? 0.55 : 0.30);
  const f = midiToHz(ARP_NOTES[step % ARP_NOTES.length]);
  const pan = 0.5 + 0.28 * Math.sin(step * 0.9);
  const dur = 0.22;
  const i0 = Math.floor(t0 * SR);
  const i1 = Math.min(N, Math.floor((t0 + dur) * SR));
  for (let i = i0; i < i1; i++) {
    const dt = (i - i0) / SR;
    const env = Math.min(1, dt / 0.006) * Math.exp(-dt * 16.0);
    const sig = (Math.sin(2 * Math.PI * f * dt) + 0.25 * Math.sin(4 * Math.PI * f * dt)) * env * 0.036 * accent;
    L[i] += sig * (1 - pan);
    R[i] += sig * pan;
  }
}

// 3. Helper: soft modern glass ping (for bar finish, proof lock, O(1) reset)
function addPing(t0, midi, amp = 0.09, pan = 0.5, decay = 9.0) {
  const f = midiToHz(midi);
  const i0 = Math.floor(t0 * SR);
  const i1 = Math.min(N, Math.floor((t0 + 0.7) * SR));
  for (let i = i0; i < i1; i++) {
    if (i < 0) continue;
    const dt = (i - i0) / SR;
    const env = Math.min(1, dt / 0.004) * Math.exp(-dt * decay);
    const s = (Math.sin(2 * Math.PI * f * dt) + 0.3 * Math.sin(6 * Math.PI * f * dt) * Math.exp(-dt * 24)) * env * amp;
    L[i] += s * (1 - pan * 0.5);
    R[i] += s * (0.5 + pan * 0.5);
  }
}

// 4. Helper: airy filtered whoosh + warm sub-impact on scene cuts
function addTransition(tCut, strength = 1.0) {
  // Subtle airy riser leading into cut
  const dur = 0.52;
  const i0 = Math.max(0, Math.floor((tCut - 0.30) * SR));
  const i1 = Math.min(N, Math.floor((tCut + 0.22) * SR));
  let lpL = 0, lpR = 0;
  for (let i = i0; i < i1; i++) {
    const t = i / SR;
    const u = (t - (tCut - 0.30)) / dur;
    const env = Math.sin(Math.max(0, Math.min(1, u)) * Math.PI);
    const cutoff = 0.015 + 0.14 * env;
    lpL += (rand() - lpL) * cutoff;
    lpR += (rand() - lpR) * cutoff;
    const whoosh = env * env * 0.055 * strength;
    L[i] += lpL * whoosh;
    R[i] += lpR * whoosh;
  }
  // Soft warm sub-thump right on the cut
  const s0 = Math.max(0, Math.floor(tCut * SR));
  const s1 = Math.min(N, Math.floor((tCut + 0.36) * SR));
  let phase = 0;
  for (let i = s0; i < s1; i++) {
    const dt = (i - s0) / SR;
    const freq = 96 * Math.exp(-dt * 7.5) + 42;
    phase += (2 * Math.PI * freq) / SR;
    const env = Math.min(1, dt / 0.006) * Math.exp(-dt * 9.5);
    const thump = Math.sin(phase) * env * 0.18 * strength;
    L[i] += thump;
    R[i] += thump;
  }
}

// Scene transition cues
addTransition(0.28, 0.85);  // Hero shockwave ring
addTransition(5.0,  1.0);   // Scene 2
addTransition(13.5, 1.0);   // Scene 3
addTransition(21.5, 0.95);  // Scene 4
addTransition(28.5, 0.95);  // Scene 5
addTransition(35.5, 1.0);   // Scene 6
addTransition(43.0, 0.95);  // Scene 7 Outro

// Tactile UI event pings synced to on-screen motion!
// Scene 2: 4 benchmark bars completing
addPing(6.30, 74, 0.065, 0.30, 12);
addPing(6.52, 76, 0.065, 0.70, 12);
addPing(6.74, 79, 0.065, 0.35, 12);
addPing(6.96, 81, 0.075, 0.65, 10);

// Scene 4: Spotlight shifting to pure `using {}` proof lock
addPing(24.65, 76, 0.075, 0.50, 8.5);
addPing(24.80, 81, 0.070, 0.55, 7.5);

// Scene 5: O(1) Bulk Arena Reset sweep
addPing(33.55, 74, 0.080, 0.45, 9.0);
addPing(33.68, 86, 0.070, 0.60, 7.5);

// Scene 7: Subtle terminal keystroke ticks during install command typing (43.85..45.35s)
for (let k = 0; k < 16; k++) {
  const tk = 43.88 + k * 0.09;
  addPing(tk, 86 + (k % 3) * 2, 0.018, 0.5, 45);
}

// Master gentle fade-in/out & soft limiter
for (let i = 0; i < N; i++) {
  const t = i / SR;
  let g = 1.0;
  if (t < 0.35) g *= t / 0.35;
  if (t > DUR - 1.3) g *= Math.max(0, (DUR - t) / 1.3);
  L[i] = Math.tanh(L[i] * g * 1.15) * 0.92;
  R[i] = Math.tanh(R[i] * g * 1.15) * 0.92;
}

// Write standard 16-bit stereo PCM WAV
const dataBytes = N * 4;
const buf = Buffer.alloc(44 + dataBytes);
buf.write("RIFF", 0);
buf.writeUInt32LE(36 + dataBytes, 4);
buf.write("WAVE", 8);
buf.write("fmt ", 12);
buf.writeUInt32LE(16, 16);
buf.writeUInt16LE(1, 20);      // PCM
buf.writeUInt16LE(2, 22);      // stereo
buf.writeUInt32LE(SR, 24);
buf.writeUInt32LE(SR * 4, 28); // byte rate
buf.writeUInt16LE(4, 32);      // block align
buf.writeUInt16LE(16, 34);     // bits per sample
buf.write("data", 36);
buf.writeUInt32LE(dataBytes, 40);

let off = 44;
for (let i = 0; i < N; i++) {
  const sL = Math.max(-32768, Math.min(32767, Math.round(L[i] * 32767)));
  const sR = Math.max(-32768, Math.min(32767, Math.round(R[i] * 32767)));
  buf.writeInt16LE(sL, off);
  buf.writeInt16LE(sR, off + 2);
  off += 4;
}

writeFileSync(outPath, buf);
console.log(`Synthesized ${DUR.toFixed(1)}s 48kHz stereo WAV → ${outPath} (${(buf.length / 1e6).toFixed(2)} MB)`);
