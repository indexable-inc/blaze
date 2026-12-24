// The language changes and the program changes with it. What stays moves to its new place, what goes falls off.
{
const AGES = [['Rust', `pub struct Route { pub path: String, pub time: Duration }

pub fn slow(routes: &[Route], over: Duration) -> Vec<&Route> {
    routes.iter().filter(|r| r.time > over).collect()
}`], ['Blaze today', `type Route(path: String, time: Duration)

fn slow(routes: &[Route], over: Duration) -> Vec<&Route> {
    routes.iter().filter(|r| r.time > over).collect()
}`], ['Proposed Blaze syntax', `type Route(path: String, time: Duration)

fn slow(routes: [Route], over: Duration) -> [Route] {
    routes.where(.time > over)
}`]];
const pre = document.querySelector('#change pre'), tell = document.querySelector('#change output'), go = document.querySelector('[data-do="change.next"]'), split = s => s.match(/\s+|\w+|->|::|&&|[^\w\s]/g), solid = a => a.filter(x => x.trim()).length; let k = 0, shown = [];
const draw = i => { pre.textContent = ''; const all = split(AGES[i][1]).map(text => { if (!text.trim()) { pre.append(text); return null; } const e = document.createElement('span'); e.style.display = 'inline-block'; e.textContent = text; pre.append(e); return { e, text }; }).filter(Boolean); for (const o of all) Stage.ink(o.e); return all; };
const same = (a, b) => { const n = a.length, m = b.length, t = Array.from({ length: n + 1 }, () => new Uint16Array(m + 1)), out = new Map(); for (let i = n; i--;) for (let j = m; j--;) t[i][j] = a[i].text === b[j].text ? t[i + 1][j + 1] + 1 : Math.max(t[i + 1][j], t[i][j + 1]); for (let i = 0, j = 0; i < n && j < m;) if (a[i].text === b[j].text) out.set(b[j++], a[i++]); else if (t[i + 1][j] >= t[i][j + 1]) i++; else j++; return out; };
const say = () => { const n = solid(split(AGES[k][1])), first = solid(split(AGES[0][1])); tell.textContent = `${AGES[k][0]} · ${n} tokens${k ? ` (${first - n} fewer than Rust)` : ''}.`; go.textContent = k < AGES.length - 1 ? 'project.upgrade()' : 'Start over'; };
function next() { const old = shown, was = new Map(old.map(o => [o, o.e.getBoundingClientRect()])), base = pre.getBoundingClientRect(); k = (k + 1) % AGES.length; shown = draw(k); say(); Sound.play('strike', 'key', .7, 1.4); if (Stage.still.matches) return;
  const kept = same(old, shown), used = new Set(kept.values()), now = shown.map(o => o.e.getBoundingClientRect()); let gone = 0;
  shown.forEach((o, i) => { const p = kept.get(o); if (p) { const a = was.get(p), b = now[i]; if (Math.abs(a.left - b.left) + Math.abs(a.top - b.top) > .5) o.e.animate([{ transform: `translate(${a.left - b.left}px,${a.top - b.top}px)` }, { transform: 'none' }], { duration: 420, delay: 160, fill: 'backwards', easing: 'cubic-bezier(.3,.9,.3,1)' }); } else o.e.animate([{ transform: 'scale(0)' }, { transform: 'scale(1.12)', offset: .7 }, { transform: 'none' }], { duration: 260, delay: 420, fill: 'backwards' }); });
  for (const o of old) if (!used.has(o)) { const r = was.get(o), g = document.createElement('span'), side = (gone * 37 % 60) - 30; g.className = 'fallen'; g.append(...o.e.childNodes); g.style.cssText = `left:${r.left - base.left}px;top:${r.top - base.top}px`; pre.parentElement.append(g); const drop = 190 + gone * 23 % 90; g.animate([{ transform: 'none', easing: 'cubic-bezier(.5,0,.9,.6)' }, { transform: `translate(${side}px,${drop}px) rotate(${side * 2}deg)`, opacity: 1, offset: .8 }, { transform: `translate(${side * 1.2}px,${drop}px) rotate(${side * 2.2}deg)`, opacity: 0 }], { duration: 620, delay: gone * 12, fill: 'both' }).onfinish = () => g.remove(); if (gone % 3 === 0) Sound.play('strike', 'tick', .3, .8 + (gone % 5) * .15, side / 40, .5 + gone * .012); gone++; } }
Stage.acts['change.next'] = next; shown = draw(0); say(); window.Change = { get at() { return k; }, next };
}
