// Code in two inks and one colour. Words of the language and marks step back, names stay, a package is teal.
// Orange is never used here: it means that you can change it.
{
const WORDS = new Set('step fail pub struct let mut move fn for in as if else match return type impl use const while loop break continue true false'.split(' ')), PART = /(\/\/.*)|("[^"]*"?)|([A-Za-z_]\w*)|(\d[\w.]*)|\?[a-z]\w*|([^\w\s"?]+|\?)|(\s+)/g;
const parts = (text, module) => { const out = document.createDocumentFragment(); for (const m of text.matchAll(PART)) { const after = text.slice(m.index + m[0].length), kind = m[1] || m[5] ? 'q' : m[3] ? WORDS.has(m[3]) || m[3] === 'blaze' ? 'q' : module || after.startsWith('::') || m[3] === 'packages' ? 'p' : /^(requires|ensures|using|never)$/.test(m[3]) ? 'm' : '' : ''; if (!kind) { out.append(m[0]); continue; } const x = document.createElement('span'); x.className = kind; x.textContent = m[0]; out.append(x); } return out; };
const ink = el => { const all = [], walk = document.createTreeWalker(el, NodeFilter.SHOW_TEXT); while (walk.nextNode()) if (!walk.currentNode.parentElement.closest('b,s,.q,.p')) all.push(walk.currentNode); for (const n of all) n.replaceWith(parts(n.data, !!n.parentElement.closest('[data-part]'))); Stage.more(el); };
Stage.ink = ink; for (const p of document.querySelectorAll('main pre:not(#install pre)')) ink(p);
// The prompt: the same inks behind a field whose own letters are clear
const box = document.querySelector('#ask input'), back = document.querySelector('#ask .behind'), show = () => { back.replaceChildren(parts(box.value)); back.scrollLeft = box.scrollLeft; }; for (const e of ['input', 'scroll', 'keyup', 'select', 'blur']) box.addEventListener(e, () => requestAnimationFrame(show)); Stage.prompt = show; show();
}
