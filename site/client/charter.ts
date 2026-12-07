import { mountAmbientPiano } from './lib/ambient-piano';

/**
 * Charter page interactions:
 * 1. Toggles between Prose and Formal (Lean 4) views (`?view=lean`).
 * 2. Shows inline hover/focus previews for internal cross-references (`.xref[href^="#"]`)
 *    so readers can check definitions or referenced clauses without losing their place.
 */
const buttons = [...document.querySelectorAll<HTMLButtonElement>('[data-charter-view]')];
const prose = document.getElementById('charter-prose');
const formal = document.getElementById('charter-formal');

if (buttons.length && prose && formal) {
	const setView = (view: 'prose' | 'formal', pushHash = false) => {
		const isFormal = view === 'formal';
		prose.hidden = isFormal;
		formal.hidden = !isFormal;
		for (const btn of buttons) {
			const active = btn.dataset.charterView === view;
			btn.setAttribute('aria-pressed', String(active));
			btn.classList.toggle('vt-active', active);
		}
		if (pushHash) {
			const url = new URL(location.href);
			if (isFormal) url.searchParams.set('view', 'lean');
			else url.searchParams.delete('view');
			history.replaceState(null, '', url);
		}
	};

	const init = new URL(location.href).searchParams.get('view');
	if (init === 'lean' || init === 'formal') setView('formal');

	for (const btn of buttons) {
		btn.addEventListener('click', () => {
			setView(btn.dataset.charterView === 'formal' ? 'formal' : 'prose', true);
		});
	}
}

const pop = document.getElementById('charter-tip');
if (pop) {
	let active: HTMLElement | null = null;

	const previewOf = (href: string): { head: string; body: string } | null => {
		const target = document.getElementById(href.slice(1));
		if (!target) return null;
		if (target.classList.contains('clause')) {
			const num = target.querySelector('.clause-num')?.textContent?.trim() ?? '';
			const lead = target.querySelector('strong')?.textContent?.trim() ?? '';
			const full = target.querySelector('span')?.textContent?.trim() ?? '';
			const body = lead && full.startsWith(lead) ? full.slice(lead.length).trim() : full;
			return { head: `${num} ${lead}`.trim(), body };
		}
		const title = target.querySelector('.sec-title')?.textContent?.trim() ?? '';
		const first = target.querySelector('.clause span')?.textContent?.trim() ?? '';
		return title ? { head: title, body: first } : null;
	};

	const show = (el: HTMLAnchorElement) => {
		const href = el.getAttribute('href') ?? '';
		if (!href.startsWith('#')) return;
		const info = previewOf(href);
		if (!info) return;
		active = el;
		pop.textContent = '';
		const h = document.createElement('div');
		h.className = 'ctip-head';
		h.textContent = info.head;
		const b = document.createElement('div');
		b.className = 'ctip-body';
		b.textContent = info.body;
		pop.append(h, b);
		pop.hidden = false;

		const r = el.getBoundingClientRect();
		const pr = pop.getBoundingClientRect();
		const left = Math.max(12, Math.min(r.left, innerWidth - pr.width - 12));
		const above = r.top - pr.height - 8;
		const top = above >= 12 ? above : Math.min(innerHeight - pr.height - 12, r.bottom + 8);
		pop.style.left = `${left}px`;
		pop.style.top = `${top}px`;
	};

	const hide = () => {
		active = null;
		pop.hidden = true;
	};

	for (const a of document.querySelectorAll<HTMLAnchorElement>('.xref[href^="#"]')) {
		a.addEventListener('mouseenter', () => show(a));
		a.addEventListener('mouseleave', hide);
		a.addEventListener('focus', () => show(a));
		a.addEventListener('blur', hide);
	}
	addEventListener('scroll', () => {
		if (active) hide();
	}, { passive: true });
}

const pianoButtons = [...document.querySelectorAll<HTMLButtonElement>('button.piano-toggle')];
if (pianoButtons.length) {
	mountAmbientPiano({
		buttons: pianoButtons,
		onState: (state) => {
			const label =
				state === 'playing'
					? 'Ambient felt piano · Click to mute'
					: state === 'muted'
						? 'Ambient felt piano (muted) · Click to play'
						: 'Ambient felt piano · Click to play';
			for (const b of pianoButtons) {
				b.setAttribute('aria-label', label);
				b.title = label;
			}
		},
	});
}
