// Only a File from this page's picker or drop target can create a source.
// Keep its name out of the HTML patch stream, and its bytes in the media element.
export function decks(send) {
  const sides = [...document.querySelectorAll('#audio .deck')].map(el => {
    const find = selector => el.querySelector(selector);
    const pick = find('.pick'), title = find('.title'), disc = find('.record');
    const clock = value => send(+pick.dataset.clock, value);
    const load = value => send(+pick.dataset.load, value);
    let current, pending;

    function release(track) {
      if (!track) return;
      const {audio, url, node} = track;
      audio.onloadedmetadata = audio.onerror = audio.onended = audio.ontimeupdate = null;
      audio.pause();
      node?.disconnect();
      audio.removeAttribute('src');
      audio.load();
      URL.revokeObjectURL(url);
    }

    function select(file) {
      if (!file) return;
      release(pending);
      const audio = new Audio();
      const track = pending = {audio, url: URL.createObjectURL(file), seek: 0, playing: false};
      load(0);
      function finish(valid) {
        if (pending !== track) return;
        pending = undefined;
        audio.onloadedmetadata = audio.onerror = null;
        if (!valid) {
          release(track);
          return load(-1);
        }
        release(current);
        current = track;
        title.title = title.textContent = file.name.replace(/\.[^.]+$/, '').replaceAll('_', ' ');
        audio.ontimeupdate = () => clock(audio.currentTime);
        audio.onended = () => clock(-1);
        audio.onerror = () => clock(-2);
        load(audio.duration);
      }
      audio.preload = 'metadata';
      audio.onloadedmetadata = () => finish(Number.isFinite(audio.duration) && audio.duration > 0);
      audio.onerror = () => finish(false);
      audio.src = track.url;
    }
    find('.load').onclick = () => pick.click();
    pick.onchange = () => { select(pick.files[0]); pick.value = ''; };
    el.ondragover = e => { e.preventDefault(); e.dataTransfer.dropEffect = 'copy'; };
    el.ondrop = e => { e.preventDefault(); select(e.dataTransfer.files[0]); };
    find('.eject').onclick = () => { release(pending); pending = undefined; };

    // Pointer capture keeps a turn continuous across the edge of the platter.
    function angle(e) {
      const r = disc.getBoundingClientRect();
      return Math.atan2(e.clientY - r.top - r.height / 2, e.clientX - r.left - r.width / 2);
    }
    disc.onpointerdown = e => {
      if (!current || e.button) return;
      disc.setPointerCapture(e.pointerId);
      clock(current.audio.currentTime);
      send(+disc.dataset.turn, angle(e));
    };
    disc.onpointermove = e => {
      if (!current || !disc.hasPointerCapture(e.pointerId)) return;
      send(+disc.dataset.scrub, angle(e));
    };
    disc.onclick = e => { if (current?.moved && e.detail) e.stopPropagation(); };

    return (file, context, input) => {
      if (!current) return;
      if (!file) {
        release(current);
        current = undefined;
        return;
      }
      const track = current, {audio} = track;
      track.moved = file.moved;
      if (audio.loop !== file.loop) audio.loop = file.loop;
      if (track.rate !== file.rate) track.rate = audio.playbackRate = file.rate;
      if (track.seek !== file.seek) {
        track.seek = file.seek;
        audio.currentTime = file.time;
      }
      const play = file.play && !!context && !!input;
      if (track.playing === play) return;
      track.playing = play;
      if (!play) return audio.pause();
      function failed(error) {
        if (current === track && track.playing && error.name !== 'AbortError') clock(-2);
      }
      try {
        if (!track.node) {
          track.node = context.createMediaElementSource(audio);
          track.node.connect(input);
        }
        audio.play().catch(failed);
      } catch (error) {
        queueMicrotask(() => failed(error));
      }
    };
  });
  return (config, context, inputs) => {
    sides.forEach((apply, i) => apply(config.files[i], context, inputs?.[i]));
  };
}
