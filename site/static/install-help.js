// Use the site's command as the single source of truth, including whitespace.
const hints = {
  '$': ['gold', 'The shell prompt marks where you type. Copy skips it.'],
  '>': ['gold', 'The PowerShell prompt marks where you type. Copy skips it.'],
  curl: ['blue', 'Downloads the Blaze installer and writes the script to the pipe.'],
  '-fsSL': ['cream', ['-f', 'Fail on HTTP errors.'], ['-s', 'Hide progress and errors.'],
    ['-S', 'Show errors even in silent mode.'], ['-L', 'Follow redirects.']],
  'https://ix.dev/blaze': ['leaf', 'Blaze sends curl the installer script for macOS or Linux.'],
  'https://ix.dev/blaze/install.ps1': ['leaf', 'The address of the Blaze installer script for Windows.'],
  '|': ['gold', 'The pipe passes the downloaded script to the command on the right.'],
  sh: ['blue', 'The shell runs the downloaded script immediately. Only run scripts you trust.'],
  irm: ['blue', 'Short for Invoke-RestMethod. Downloads the PowerShell installer for Blaze.'],
  iex: ['blue', 'Short for Invoke-Expression. PowerShell runs the downloaded script immediately. Only run scripts you trust.']
};
let current, timer;
function closeTip() {
  clearTimeout(timer);
  if (!current) return;
  current.tip.hidden = true;
  current.el.removeAttribute('data-explaining');
  current = null;
}
function leave() {
  clearTimeout(timer);
  timer = setTimeout(closeTip, 140);
}
const tips = new Map();
for (const [key, [, ...rows]] of Object.entries(hints)) {
  const tip = document.createElement('div');
  tip.className = 'install-tip';
  tip.id = 'install-help-' + tips.size;
  tip.setAttribute('role', 'tooltip');
  tip.hidden = true;
  for (const row of rows) {
    if (typeof row === 'string') tip.textContent = row;
    else {
      const flag = document.createElement('b');
      flag.textContent = row[0];
      const pair = document.createElement('div');
      pair.append(flag, row[1]);
      tip.append(pair);
    }
  }
  tip.onpointerenter = () => clearTimeout(timer);
  tip.onpointerleave = leave;
  document.body.append(tip);
  tips.set(key, tip);
}
function token(text, el = document.createElement('span')) {
  const key = text.trim();
  const tip = tips.get(key);
  el.textContent = text;
  el.classList.add('install-token');
  el.dataset.ink = hints[key][0];
  el.removeAttribute('aria-hidden');
  el.setAttribute('role', 'button');
  el.setAttribute('aria-describedby', tip.id);
  el.tabIndex = 0;
  function show() {
    closeTip();
    current = {el, tip};
    el.setAttribute('data-explaining', '');
    tip.hidden = false;
    const r = el.getBoundingClientRect();
    const w = tip.offsetWidth, h = tip.offsetHeight;
    const x = Math.max(12, Math.min(r.left + (r.width-w)/2, document.documentElement.clientWidth-w-12));
    const box = el.closest('.install,.cmd-box').getBoundingClientRect();
    const bottom = el.closest('.cmd,.cmd-box').getBoundingClientRect().bottom;
    const y = bottom+h+18 <= innerHeight ? bottom+8 : box.top-h-8;
    tip.style.left = Math.round(x) + 'px';
    tip.style.top = Math.round(Math.max(8, Math.min(y, innerHeight-h-8))) + 'px';
  }
  el.onpointerenter = e => { if (e.pointerType !== 'touch') show(); };
  el.onpointerleave = e => { if (e.pointerType !== 'touch') leave(); };
  el.onfocus = show;
  el.onblur = closeTip;
  el.onclick = e => { e.stopPropagation(); show(); };
  el.onkeydown = e => {
    if (e.key === ' ' || e.key === 'Enter') {
      e.preventDefault();
      e.stopPropagation();
      show();
    }
  };
  return el;
}
function paint(line, command) {
  const words = command.split(/(\s+)/);
  if (!words.every(word => !word.trim() || tips.has(word))) return;
  line.replaceChildren(...words.map(word => word.trim() ? token(word) : word));
}
for (const box of document.querySelectorAll('code.cmd[data-copy]')) {
  const copy = box.querySelector('.cmd-hint');
  const prompt = box.querySelector('.cmd-prompt');
  function update() {
    closeTip();
    // Keep existing clipboard and keyboard handlers on the parent. The copy
    // control and help buttons must be siblings in the accessibility tree.
    for (const attr of ['role','tabindex','aria-label','aria-keyshortcuts']) {
      if (box.hasAttribute(attr)) {
        copy.setAttribute(attr, box.getAttribute(attr));
        box.removeAttribute(attr);
      }
    }
    copy.removeAttribute('aria-hidden');
    token(prompt.textContent, prompt);
    paint(box.querySelector('.cmd-line'), box.dataset.copy);
  }
  update();
  new MutationObserver(update).observe(box, {attributes:true, attributeFilter:['data-copy']});
}
for (const box of document.querySelectorAll('.cmd-box')) {
  const line = box.querySelector('.cmd-line');
  const copy = box.querySelector('.copy-btn[data-copy]');
  if (line && copy) paint(line, line.textContent);
}
document.addEventListener('keydown', e => { if (e.key === 'Escape') closeTip(); });
document.addEventListener('pointerdown', e => {
  if (!e.target.closest('.install-token,.install-tip')) closeTip();
});
window.addEventListener('resize', closeTip);
window.addEventListener('scroll', closeTip, {passive:true});
