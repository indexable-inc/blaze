// Browser boundary. Blaze supplies the markup, geometry, shader programs and all changes of state.
const problem = document.querySelector('#problem');
function report(error) {
  problem.hidden = false;
  problem.textContent = error.message;
  console.error(error);
}
const clock = () => performance.now() / 1000;
const decoder = new TextDecoder('utf-8', {fatal: true});
const still = matchMedia('(prefers-reduced-motion: reduce)');

import {graphics} from './cloth.js';
import {ocean} from './ocean.js';
import {cadGraphics} from './cad.js';
import {blockGraphics} from './blocks.js';
import {cityGraphics} from './city.js';
import {mountHill} from './hill.js';
import {audio} from './audio.js';

const pick = s => document.querySelector(s);
const templates = document.createElement('template');

// Match by stable ID or by previous index when Blaze supplies an edit script.
// Read geometry before starting any animations, including on interrupted moves.
function layout(node, fragment) {
  const {layout,threshold,motion} = fragment.dataset;
  const plan = JSON.parse(motion);
  const measure = () => Array.from(node.querySelectorAll(layout),
      label => ({label,box:label.getBoundingClientRect()}));
  const old = measure();
  const ids = plan.from ? null : new Map(old.map(({label},i) => [label.dataset.id,i]));
  const base = plan.leave?.length ? node.getBoundingClientRect() : null;
  node.innerHTML = fragment.innerHTML;
  for (const [i,{label,box}] of measure().entries()) {
    const prior = old[plan.from ? plan.from[i] : ids.get(label.dataset.id)];
    if (!prior) {
      label.animate(...plan.enter);
      continue;
    }
    const x = prior.box.left-box.left, y = prior.box.top-box.top;
    if (Math.abs(x)+Math.abs(y) > +threshold) {
      label.animate([{transform:'translate('+x+'px,'+y+'px)'}, {transform:'none'}], plan.move);
    }
  }
  for (const [index,frames,timing] of plan.leave ?? []) {
    const {label,box} = old[index];
    const copy = label.cloneNode(true);
    copy.className = plan.leaveClass;
    copy.setAttribute('aria-hidden','true');
    copy.style.cssText = 'left:'+(box.left-base.left)+'px;top:'+(box.top-base.top)+'px';
    node.parentElement.append(copy);
    const animation = copy.animate(frames,timing);
    animation.onfinish = animation.oncancel = () => copy.remove();
  }
}

// Parse the drawing and the surrounding controls in their respective namespaces.
function patch(source, surface) {
  if (!source) return;
  const offset = source.indexOf('<template ');
  if (surface && offset !== 0) {
    const active = document.activeElement;
    const restore = surface.contains(active) && active.matches('[data-control][data-value]');
    surface.innerHTML = offset < 0 ? source : source.slice(0,offset);
    if (restore) {
      const {control,value} = active.dataset;
      surface.querySelector(`[data-control="${CSS.escape(control)}"][data-value="${CSS.escape(value)}"]`)?.focus({preventScroll:true});
    }
  }
  if (offset < 0) return;
  templates.innerHTML = source.slice(offset);
  for (const fragment of templates.content.children) {
    const {target,attr,attrs,remove,history:action,zoom,from} = fragment.dataset;
    if (attrs) {
      for (const row of fragment.content.textContent.split('\n')) {
        const end = row.indexOf(' ');
        if (end < 1) continue;
        const node = document.getElementById(row.slice(0,end));
        const value = row.slice(end+1);
        if (node.getAttribute(attrs) !== value) node.setAttribute(attrs,value);
      }
      continue;
    }
    for (const node of document.querySelectorAll(target)) {
      if (action === 'push') history.pushState({fromGallery:true},'',node.hash);
      else if (action === 'replace') history.replaceState(history.state,'',node.hash);
      else if (action === 'back') history.back();
      else if (action === 'clear') history.replaceState(null,'',location.pathname+location.search);
      else if (zoom) {
        const {left,top,width,height} = pick(from).getBoundingClientRect();
        const {radius,zoomMs,easing} = node.closest('[data-zoom-ms]').dataset;
        node.getAnimations().forEach(a => a.cancel());
        const frames = [
          {left:left+'px',top:top+'px',width:width+'px',height:height+'px',borderRadius:radius},
          {left:'0',top:'0',width:'100%',height:'100%',borderRadius:'0'}
        ];
        node.animate(zoom === 'reverse' ? frames.reverse() : frames, {duration:+zoomMs,easing});
      } else if (fragment.hasAttribute('data-focus')) node.focus({preventScroll:true});
      else if (remove) node.removeAttribute(remove);
      else if (attr) {
        const value = fragment.content.textContent;
        if (node.getAttribute(attr) !== value) node.setAttribute(attr,value);
        if (attr === 'value') node.value = value;
      } else if (fragment.dataset.layout && !still.matches) layout(node,fragment);
      else if (node.innerHTML !== fragment.innerHTML) node.innerHTML = fragment.innerHTML;
    }
  }
}

async function start() {
  const response = await fetch('page.wasm');
  if (!response.ok) throw Error('Cannot load Blaze (' + response.status + ').');
  const {module,instance: {exports: w}} = await WebAssembly.instantiate(await response.arrayBuffer());
  w.visit(performance.timeOrigin);
  function text(ptr, len = w.length()) {
    if (!ptr) throw Error('A Blaze view could not write its frame.');
    return decoder.decode(new Uint8Array(w.memory.buffer, ptr, len));
  }
  const views = new Map();
  const refresh = () => { for (const v of views.values()) v.dirty = true; };
  const encoder = new TextEncoder();
  function input(query) {
    w.search_byte(0, 256);
    encoder.encode(query).forEach((byte,i) => w.search_byte(i,byte));
  }
  function control(id, value, query) {
    if (query !== undefined) input(query);
    return text(w.control(id,value,clock()));
  }
  function send(id, value = 0, query) {
    if (id) patch(control(id,value,query));
    if (w.mixer_event(id)) mixer.sync();
    refresh();
  }
  const mixer = audio(w,module,text,send,control,patch);
  function gesture(kind,target) {
    const scene = target?.closest?.('section')?.querySelector('[data-surface]');
    w.effect_input(kind,+(scene?.dataset.surface ?? 0),clock(),+still.matches);
  }
  for (const name of ['pointerdown','keydown']) addEventListener(name,e => {
    mixer.wake();
    gesture(name === 'pointerdown' ? 1 : 3,e.target);
  },{capture:true,passive:true});
  for (const name of ['pointerup','pointercancel','blur'])
    addEventListener(name,() => gesture(2),{capture:name !== 'blur',passive:true});
  // Blaze positions a hint from the DOM bounds of its owner and the rendered card.
  const card = document.getElementById('card');
  let owner, dismiss, touch, pageX, pageY;
  function hideCard() {
    clearTimeout(dismiss);
    owner?.removeAttribute('aria-describedby');
    owner = null;
    card.hidden = true;
  }
  const leaveCard = () => { clearTimeout(dismiss); dismiss = setTimeout(hideCard,+card.dataset.dismissMs); };
  function showCard(node,word) {
    clearTimeout(dismiss);
    if (owner === node) return;
    hideCard();
    card.innerHTML = control(card.dataset.hint,0,word);
    if (!card.firstChild) return;
    owner = node;
    pageX = scrollX;
    pageY = scrollY;
    node.setAttribute('aria-describedby',card.id);
    card.hidden = false;
    const q = node.getBoundingClientRect(), c = card.getBoundingClientRect();
    card.style.left = w.hint_left(q.left,c.width,innerWidth)+'px';
    card.style.top = w.hint_top(q.top,q.bottom,c.height,innerHeight)+'px';
  }
  // Blaze may replace the whole code view, including its links, on each edit.
  const hintNode = target => target.closest('[data-part]') || target.closest('[data-more]');
  for (const event of ['pointerover','pointerout','focusin','focusout','click']) document.addEventListener(event,e => {
    const node = hintNode(e.target);
    if (!node) return;
    if (event === 'click') {
      if (!w.hint_on_click(+touch,+(owner === node))) return;
      if (node.href) e.preventDefault();
    } else {
      if (e.pointerType === 'touch' || node.contains(e.relatedTarget)) return;
      if (event === 'pointerout' || event === 'focusout') return leaveCard();
      if (event === 'focusin' && touch) return;
    }
    showCard(node,node.dataset.part ?? node.dataset.more);
  });
  for (const event of ['focusin','pointerenter']) card.addEventListener(event,() => clearTimeout(dismiss));
  for (const event of ['focusout','pointerleave']) card.addEventListener(event,leaveCard);
  document.addEventListener('pointerdown',e => {
    touch = e.pointerType === 'touch';
    if (!owner?.contains(e.target) && !card.contains(e.target)) hideCard();
  },true);
  document.addEventListener('keydown',e => { touch = false; if (e.key === 'Escape') hideCard(); });
  addEventListener('scroll',() => {
    if (owner && (scrollX !== pageX || scrollY !== pageY)) hideCard();
  },{passive:true});
  addEventListener('resize',hideCard);
  const watch = new IntersectionObserver(entries => {
    for (const entry of entries) {
      const view = views.get(entry.target);
      if (view.visible && !entry.isIntersecting) {
        w.leave_surface(view.id);
        if (w.mixer_event(view.id)) mixer.visibility(true);
      }
      view.visible = entry.isIntersecting;
      view.entered = entry.isIntersecting;
      view.dirty = true;
    }
  }, {rootMargin:document.body.dataset.margin});
  function hill(el,w,text,patch,invalidate) {
    let draw, last;
    mountHill(el.closest('section'),'hill.wasm',w.pouring).then(render => {
      draw = render;
      invalidate();
    }).catch(report);
    return t => {
      if (draw) draw(t-last,t);
      last = t;
    };
  }
  const adapters = {ocean,city:cityGraphics,cloth:graphics,cad:cadGraphics,blocks:blockGraphics,hill,mixer:mixer.view};
  for (const el of document.querySelectorAll('[data-surface]')) {
    const id = +el.dataset.surface;
    const {render,pointer} = el.dataset;
    const camera = el.parentElement.querySelector('canvas[data-camera]');
    let last, film, lastFilm = -Infinity;
    const view = {dirty:true,last:0,visible:false,id,fps:+el.dataset.fps,link:el.closest('a'),paint(t) {
      const source = text(w.view(id,still.matches && camera ? 0 : t,el.clientWidth,el.clientHeight,+still.matches));
      if (source !== last) patch(last = source,el);
      if (camera && camera.checkVisibility({visibilityProperty:true}) &&
          (still.matches || t-lastFilm >= 1/+camera.dataset.fps - .0005)) {
        film ??= ocean(camera,w,text,patch,() => { view.dirty = true; });
        film(t);
        lastFilm = t;
      }
    }};
    if (render) {
      view.mount = () => {
        view.paint = adapters[render](el,w,text,patch,() => { view.dirty = true; });
        view.mount = null;
      };
      view.paint = t => {
        view.mount();
        view.paint(t,view.entered);
      };
    }
    views.set(el,view);
    watch.observe(el);
    if (pointer === 'none') continue;
    const box = pointer === 'parent' ? el.parentElement : el;
    if (el.hasAttribute('data-hold')) box.addEventListener('touchstart',e => {
      if (e.touches.length !== 1) return;
      const p = e.touches[0], r = box.getBoundingClientRect();
      if (w.hold_surface(id,p.clientX-r.left,p.clientY-r.top,r.width,r.height,
          +!!e.target.closest('[data-pin]'))) e.preventDefault();
    },{passive:false});
    for (const [name,kind] of [['pointermove',0],['pointerdown',1],['pointerup',2],['pointercancel',2],['pointerleave',3]]) {
      box.addEventListener(name,e => {
        if (!e.isPrimary || kind === 3 && !el.hasAttribute('data-leave')) return;
        const pin = e.target.closest('[data-pin]');
        if (kind === 1 && (pointer !== 'pins' || pin)) box.setPointerCapture(e.pointerId);
        const r = box.getBoundingClientRect();
        w.pointer(id,kind,e.clientX,e.clientY,r.left,r.top,r.width,r.height,clock(),
          pin ? +pin.dataset.pin+1 : 0,+(e.pointerType==='touch'),+(name==='pointercancel'));
        if (pointer !== 'pins' || box.hasPointerCapture(e.pointerId)) view.dirty = true;
      });
    }
  }
  let reduced = still.matches;
  function tick(ms) {
    // A media query can change before its event arrives. Repaint every
    // visible surface once before Blaze can stop its animation.
    if (still.matches !== reduced) {
      reduced = still.matches;
      refresh();
    }
    for (const [el,v] of views) {
      if (!v.visible || el.closest('[inert]')) continue;
      const r = w.listening(v.id,ms/1000) ? el.getBoundingClientRect() : null;
      w.ambience(v.id,ms/1000,r?.top ?? 0,r?.height ?? 0,innerHeight);
      const period = 1000/v.fps;
      // RAF timestamps are rounded. Keep the cadence across refresh rates,
      // but never replay missed frames after a pause or force a dirty frame to wait.
      if (!v.dirty && (!v.fps || ms+.5 < v.last+period || !w.animated(v.id,+reduced,v.link?.matches(':hover'),ms/1000))) continue;
      try { v.paint(ms/1000,v.entered); v.entered = false; }
      catch (e) { report(e); v.visible = false; }
      v.last = v.dirty || ms-v.last >= 2*period ? ms : v.last+period;
      v.dirty = false;
    }
    mixer.flush();
    requestAnimationFrame(tick);
  }
  addEventListener('resize',refresh);
  matchMedia('(prefers-color-scheme: dark)').addEventListener('change',refresh);
  for (const id of document.body.dataset.init.split(' ')) send(+id,0,'');
  requestAnimationFrame(tick);

  // Offer small pieces of idle time to the module. Rendering never waits for this queue.
  const pending = [...views].filter(([el]) => el.hasAttribute('data-prepare'));
  function prepare(deadline) {
    const end = clock() + .005;
    while (pending.length && clock() < end && (!deadline || deadline.timeRemaining() > 2)) {
      const job = pending.shift(), [el,view] = job;
      const small = w.coarse(innerWidth,screen.width);
      if (!w.prepare(view.id,el.clientWidth,el.clientHeight,+still.matches,+small)) pending.push(job);
      else {
        // Start asynchronous pipeline creation during idle time. Only tick draws.
        view.mount?.();
        view.dirty = true;
      }
    }
    if (pending.length) idle();
  }
  function idle() {
    if ('requestIdleCallback' in window) requestIdleCallback(prepare);
    else setTimeout(prepare,16);
  }
  idle();

  // Map DOM sliders, keyboard activation and text fields to the same control events.
  const slider = '[data-min][data-max]';
  function adjust(node,start,dx,dy,key) {
    const {min,max,step,control,of} = node.dataset;
    const value = w.adjust(+min,+max,+step,+node.matches('.dial'),start,dx,dy,key);
    const label = value.toFixed(w.digits(+step));
    if (of && !node.hasAttribute('data-silent'))
      w.slider_tick(+min,+max,+node.getAttribute('aria-valuenow'),value);
    node.setAttribute('aria-valuenow', label);
    if (of) node.textContent = label;
    send(control,value);
  }
  document.querySelectorAll(slider).forEach(node => {
    let start,px,py;
    node.addEventListener('pointerdown',e => {
      if (e.button) return;
      node.setPointerCapture(e.pointerId);
      start = +node.getAttribute('aria-valuenow');
      px = e.clientX;
      py = e.clientY;
      node.classList.add('on');
    });
    node.addEventListener('pointermove',e => {
      if (node.hasPointerCapture(e.pointerId)) adjust(node,start,e.clientX-px,e.clientY-py,0);
    });
    node.addEventListener('lostpointercapture',() => node.classList.remove('on'));
    if (node.dataset.resetKey) node.addEventListener('dblclick',()=>adjust(node,0,0,0,+node.dataset.resetKey));
  });
  document.querySelectorAll('input[data-reset]').forEach(node => {
    const initial = node.defaultValue;
    node.addEventListener('dblclick',() => {
      node.value = initial;
      node.dispatchEvent(new Event('input',{bubbles:true}));
    });
  });
  const choices = [...document.querySelectorAll('[data-set]')];
  function choose(node,key) {
    if (key !== undefined) input(key);
    const options = node.dataset.set.split(' ');
    const value = w.choice(choices.indexOf(node),options.length,+(key !== undefined),+node.hasAttribute('data-bidirectional'));
    if (value < 0) return false;
    gesture(5,node);
    node.dataset.choice = value;
    node.textContent = options[value];
    send(node.dataset.control,value);
    return true;
  }
  const dialog = pick('[data-close]');
  const links = [...document.querySelectorAll('[data-route] a[data-control]')];
  const coarse = matchMedia('(pointer: coarse)');
  function navigate(control,clicked) {
    patch(text(w.navigate(control,+clicked,+(history.state?.fromGallery === true),+still.matches,+coarse.matches,clock())));
    mixer.visibility();
    refresh();
  }
  function syncLocation() {
    const link = links.find(a => a.hash === location.hash);
    navigate(link?.dataset.control ?? dialog.dataset.close,false);
  }
  // The browser can focus a fragment after popstate. Apply Blaze's focus last.
  addEventListener('popstate',() => requestAnimationFrame(syncLocation));
  addEventListener('blur',() => { w.walk_key(2,0); if (w.playing()) send(dialog.dataset.blur); });
  const deck=document.querySelector('[data-walk]');
  deck.addEventListener('focusout',e => {
    if (!deck.contains(e.relatedTarget)) w.walk_key(2,0);
  });
  deck.addEventListener('pointerdown',e => {
    const target=e.target.closest('canvas,button');
    if (target) target.focus({preventScroll:true});
  });
  syncLocation();
  document.addEventListener('click',async e => {
    const node = e.target.closest('[data-control],[data-set],[data-copy],[data-id],[data-of]');
    if (!node || node.matches('input,form,[data-min]')) return;
    if (node.dataset.copy) {
      const pre = node.parentElement.querySelector(node.dataset.copy);
      const {copied,denied,feedbackMs} = document.body.dataset;
      const label = node.dataset.label ??= node.textContent;
      try { await navigator.clipboard.writeText(pre.innerText); node.textContent=copied; }
      catch { node.textContent=denied; }
      setTimeout(()=>node.textContent=label,+feedbackMs);
      return;
    }
    if (node.dataset.id) return send(node.closest('[data-select]')?.dataset.select,+node.dataset.id);
    if (node.closest('[data-route]')) {
      if (node.href && (e.metaKey || e.ctrlKey || e.shiftKey)) return;
      e.preventDefault();
      return navigate(node.dataset.control,true);
    }
    if (node.matches('a[data-control]')) e.preventDefault();
    if (node.dataset.set) return choose(node);
    send(node.dataset.control,node.dataset.value ?? 0);
  });
  document.addEventListener('submit',e => {
    e.preventDefault();
    send(e.target.dataset.control,0,e.target.querySelector('input').value);
  });
  document.addEventListener('input',e => {
    const node=e.target;
    if (!node.dataset.control) return;
    if (node.type === 'search') return send(node.dataset.control,0,node.value);
    send(node.dataset.control,+node.value);
  });
  for (const event of ['pointerover','focusin']) document.addEventListener(event,e=>{
    const node = e.target.closest('[data-about]');
    if (node) send(node.closest('[data-preview]').dataset.preview,0,node.dataset.about);
  });
  for (const event of ['keydown','keyup']) document.addEventListener(event,e => {
    const node=e.target;
    // A modifier pressed after a movement key must never hide its release.
    if (deck.contains(node) && !w.playing() && (event==='keyup' || !e.ctrlKey && !e.metaKey && !e.altKey)) {
      input(e.key);
      if (w.walk_key(+(event==='keydown'),+still.matches)) {
        e.preventDefault();
        refresh();
        return;
      }
    }
    if (w.playing()) {
      if (e.metaKey || e.ctrlKey || e.altKey) return;
      if (e.key === 'Escape') { if (event==='keydown' && !e.repeat) navigate(dialog.dataset.close,true); return; }
      if (event==='keydown' && node.tagName==='BUTTON') return;
      input(e.key);
      const key = w.button(1,0);
      if (key>0) { e.preventDefault(); w.key(key,+(event==='keydown')); }
      return;
    }
    if (event !== 'keydown' || !node.matches) return;
    if (e.key === 'Escape') return send(document.body.dataset.escape);
    if (node.matches(slider)) {
      input(e.key);
      const key = w.button(0,+node.matches('.dial'));
      if (!key) return;
      e.preventDefault();
      adjust(node,+node.getAttribute('aria-valuenow'),0,0,key);
    } else if (node.dataset.set) {
      if (choose(node,e.key)) e.preventDefault();
    } else if (['Enter',' '].includes(e.key) && node.matches('[role=radio],[role=switch],[role=button]')) {
      e.preventDefault();
      if (node instanceof SVGElement) node.dispatchEvent(new MouseEvent('click',{bubbles:true,cancelable:true}));
      else node.click();
    }
  });
}
start().catch(report);
