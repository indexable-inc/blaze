/**
 * Lightweight progressive enhancement for the pure-HTML `/` page (gen/home.ts, styles/home.css):
 * - The install line as its own copy control (click, tap, Enter, Space or C), and its confirmation
 * - Hover/focus tooltip popovers for command segments and footnote¹
 * - The side rail's current entry, and a highlight pulse when jumping to #note-1
 * - The page's small motions: `live` on <html> where motion is allowed, then `in` on each `[data-reveal]` (a plate) the
 *   first time it scrolls into view
 * - The scoreboard: its six projects as a picker, and "Run it", a replay of one rebuild at the measured times
 * - The opening scene: the module named in `figure[data-hero]` (the hero lane's, dist/js/hero.js) is fetched and
 *   mounted when the figure is on screen, the browser has WebGPU and motion is allowed; otherwise its still stays
 * - The marquee's drift, the GitHub line's live numbers, analytics, and the film's entry
 */
import type { AmbientPiano, MountOptions } from './lib/ambient-piano';
import type { FilmOpts, FilmPreview, FilmScript } from './lib/film-player';
import { modelOff, phoneOf } from './lib/hero/modelstart';
import { startTracking, track } from './lib/track';

const pop = document.getElementById('tip-pop');

// The install line (`code.cmd[data-copy]`, in the opening and in the ending; gen/home.ts renderInstall). In the HTML
// it is text; here the whole plate becomes the button: a click or tap, or Enter, Space or C with the focus on it,
// copies the active command. A drag that selects part of it is a selection, not a press. After a copy the plate says so
// for two seconds (`data-state="copied"`), the status line says it to screen readers, and the opening's also tells
// the scene: a `hero-copy` event on the figure (client/lib/hero/mount.ts: the robot types the line and the fire
// catches). Where the clipboard is refused, the command is selected (`data-state="selected"`) to copy with the keys.
// The OS tabs above the plate switch all install blocks on the page between macOS / Linux and Windows PowerShell.
const installBoxes = [...document.querySelectorAll<HTMLElement>('.install')];
const resetCmdState = new Map<HTMLElement, () => void>();
for (const cmd of document.querySelectorAll<HTMLElement>('code.cmd[data-copy]')) {
	const said = cmd.parentElement?.querySelector<HTMLElement>('[data-cmd-said]') ?? null;
	const done = cmd.querySelector<HTMLElement>('.cmd-done');
	const scene = cmd.closest('.hero')?.querySelector<HTMLElement>('figure.print') ?? null;
	cmd.setAttribute('role', 'button');
	cmd.tabIndex = 0;
	cmd.setAttribute('aria-label', `Copy the install command: ${cmd.dataset.copy ?? ''}`);
	cmd.setAttribute('aria-keyshortcuts', 'C');
	cmd.querySelector<HTMLElement>('.cmd-hint')?.removeAttribute('hidden');
	const label = cmd.querySelector<HTMLElement>('.cmd-label');
	const labelText = label?.textContent ?? '';
	let reset: number | undefined;
	const clearState = () => {
		clearTimeout(reset);
		reset = undefined;
		delete cmd.dataset.state;
		if (said) said.textContent = '';
		if (label) label.textContent = labelText;
	};
	resetCmdState.set(cmd, clearState);
	const say = (words: string, state: 'copied' | 'selected') => {
		if (said) said.textContent = words;
		if (label && state === 'selected') label.textContent = 'Selected';
		cmd.dataset.state = state;
		clearTimeout(reset);
		reset = window.setTimeout(clearState, 2000);
	};
	const copy = async () => {
		const text = cmd.dataset.copy ?? '';
		try {
			await navigator.clipboard.writeText(text);
		} catch {
			const range = document.createRange();
			const line = cmd.querySelector('.cmd-line') ?? cmd.querySelector('.cmd-text');
			range.selectNodeContents(line?.classList.contains('cmd-line') ? line : (line?.lastChild ?? cmd));
			const sel = getSelection();
			sel?.removeAllRanges();
			sel?.addRange(range);
			say('Selected. Copy it with your keyboard.', 'selected');
			return;
		}
		say(done?.textContent ?? 'Copied.', 'copied');
		// The plate lights for a moment (styles/home.css `data-lit`; nothing where motion is reduced): restarted on each copy.
		cmd.removeAttribute('data-lit');
		void cmd.offsetWidth;
		cmd.setAttribute('data-lit', '');
		scene?.dispatchEvent(new CustomEvent('hero-copy'));
	};
	cmd.addEventListener('animationend', () => cmd.removeAttribute('data-lit'));
	cmd.addEventListener('click', () => {
		const sel = getSelection();
		if (sel && !sel.isCollapsed && cmd.contains(sel.anchorNode)) return;
		void copy();
	});
	cmd.addEventListener('keydown', (e) => {
		if (e.altKey || e.ctrlKey || e.metaKey) return;
		if (e.key !== 'Enter' && e.key !== ' ' && e.key.toLowerCase() !== 'c') return;
		e.preventDefault();
		if (e.repeat) return;
		track('click', { id: cmd.dataset.track ?? null, href: null });
		void copy();
	});
}

function selectInstallOs(os: string): void {
	for (const box of installBoxes) {
		const tabs = [...box.querySelectorAll<HTMLButtonElement>('button.os-tab[data-os-pick]')];
		const picked = tabs.find((t) => t.dataset.osPick === os);
		if (!picked) continue;
		box.dataset.os = os;
		for (const t of tabs) t.setAttribute('aria-selected', String(t === picked));
		const cmd = box.querySelector<HTMLElement>('code.cmd[data-copy]');
		if (!cmd) continue;
		const nextCmd = picked.dataset.cmd ?? '';
		const nextPrompt = picked.dataset.prompt ?? '$ ';
		const nextDone = picked.dataset.done ?? 'Copied.';
		cmd.dataset.copy = nextCmd;
		cmd.setAttribute('aria-label', `Copy the install command: ${nextCmd}`);
		const promptEl = cmd.querySelector<HTMLElement>('.cmd-prompt');
		const lineEl = cmd.querySelector<HTMLElement>('.cmd-line');
		const doneEl = cmd.querySelector<HTMLElement>('.cmd-done');
		if (promptEl) promptEl.textContent = nextPrompt;
		if (lineEl) lineEl.textContent = nextCmd;
		if (doneEl) doneEl.textContent = nextDone;
		resetCmdState.get(cmd)?.();
	}
}

for (const box of installBoxes) {
	const tabs = [...box.querySelectorAll<HTMLButtonElement>('button.os-tab[data-os-pick]')];
	for (const tab of tabs) {
		tab.addEventListener('click', () => {
			const os = tab.dataset.osPick;
			if (os) selectInstallOs(os);
		});
		tab.addEventListener('keydown', (e) => {
			if (e.key !== 'ArrowLeft' && e.key !== 'ArrowRight') return;
			if (e.altKey || e.ctrlKey || e.metaKey || e.shiftKey) return;
			e.preventDefault();
			const at = tabs.indexOf(tab);
			const next = tabs[(at + (e.key === 'ArrowRight' ? 1 : tabs.length - 1)) % tabs.length];
			if (!next) return;
			next.focus();
			if (next.dataset.osPick) selectInstallOs(next.dataset.osPick);
		});
	}
}

/** The opening scene's figure: the menu tells it of a choice and of the cursor moving, for its sound (client/lib/hero/ear.ts). */
const sceneFigure = document.querySelector<HTMLElement>('.hero figure.print');
/** Reduced motion: the glides are jumps, the reveals and loops stop. */
const calm = matchMedia('(prefers-reduced-motion: reduce)');

/**
 * A jump within the page, as a glide: the menu's choices and the rail's entries. The page eases down (or up) to the
 * section, fast at first and settling (ease-out), in 0.6 s for a short way up to 0.9 s for a long one; it lands with
 * the section's top at its `scroll-margin-top` (there is no fixed bar on this page), the address takes the hash with
 * no jump of its own, and the focus moves to the section, so Tab goes on from there. A wheel, a touch, a key or a
 * scroll by anything else stops it where it is, at once. Where motion is reduced it is the jump itself.
 * Returns how long it takes, in seconds (0 for a jump).
 */
let gliding: (() => void) | null = null;
function glideTo(el: HTMLElement): number {
	gliding?.();
	const id = el.id;
	if (id && location.hash !== `#${id}`) history.pushState(null, '', `#${id}`);
	if (!el.hasAttribute('tabindex')) el.tabIndex = -1;
	el.dataset.glided = '';
	el.focus({ preventScroll: true });
	const at = () => {
		const margin = Number.parseFloat(getComputedStyle(el).scrollMarginTop) || 0;
		const most = document.documentElement.scrollHeight - window.innerHeight;
		return Math.max(0, Math.min(most, el.getBoundingClientRect().top + window.scrollY - margin));
	};
	const from = window.scrollY;
	const way = Math.abs(at() - from);
	if (calm.matches || way < 2) {
		window.scrollTo({ top: at(), behavior: 'instant' });
		return 0;
	}
	const seconds = 0.6 + 0.3 * Math.min(1, way / (3 * window.innerHeight));
	const t0 = performance.now();
	let set = from;
	let frame = 0;
	const stop = () => {
		cancelAnimationFrame(frame);
		removeEventListener('wheel', stop);
		removeEventListener('touchstart', stop);
		removeEventListener('keydown', onKey, true);
		removeEventListener('scroll', onScroll);
		gliding = null;
	};
	const onKey = (e: KeyboardEvent) => {
		if (!e.repeat) stop();
	};
	// Something else moved the page (the scroll bar dragged, a find in the page): it is the visitor's again.
	const onScroll = () => {
		if (Math.abs(window.scrollY - set) > 3) stop();
	};
	const step = (now: number) => {
		const u = Math.min(1, (now - t0) / (seconds * 1000));
		// Ease-out (cubic). The end is read again each frame, so a picture that loads above it cannot make it miss.
		const k = 1 - (1 - u) ** 3;
		set = Math.round(from + (at() - from) * k);
		window.scrollTo({ top: set, behavior: 'instant' });
		if (u < 1) frame = requestAnimationFrame(step);
		else stop();
	};
	addEventListener('wheel', stop, { passive: true });
	addEventListener('touchstart', stop, { passive: true });
	addEventListener('keydown', onKey, true);
	addEventListener('scroll', onScroll, { passive: true });
	gliding = stop;
	frame = requestAnimationFrame(step);
	return seconds;
}
/** A plain click on an in-page link (a new tab or window keeps the browser's own behaviour): the target, or null. */
const glideTarget = (e: MouseEvent, a: HTMLAnchorElement) => {
	if (e.defaultPrevented || e.button !== 0 || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return null;
	const id = a.hash.slice(1);
	return a.pathname === location.pathname && id ? document.getElementById(decodeURIComponent(id)) : null;
};

// The title screen's menu (`nav.paths`): the cursor (`path-on`) stands at one choice. Pointing at a choice or
// focusing it moves the cursor there; with the focus in the menu, Up and Down move it (and the focus) and Enter
// follows the link, as it does on any link. Keys are read only inside the menu: the page's scrolling keys stay its own.
// Following a choice (click, tap, Enter) glides to its section (`glideTo`); the scene hears it (`hero-select`, with
// the glide's length) and the cursor moving (`hero-tick`), and plays them only when the visitor has its sound on.
for (const menu of document.querySelectorAll<HTMLElement>('nav.paths')) {
	const items = [...menu.querySelectorAll<HTMLAnchorElement>('a.path')];
	// A tap focuses the choice it is about to follow (a touch's focus comes after its pointerup, before its click):
	// that cursor move is the choice's sound, not a tick of its own. The press counts until its click, or 0.8 s.
	let downAt = Number.NEGATIVE_INFINITY;
	const put = (on: HTMLAnchorElement) => {
		const moved = !on.classList.contains('path-on');
		for (const a of items) a.classList.toggle('path-on', a === on);
		if (moved && performance.now() - downAt > 800) sceneFigure?.dispatchEvent(new CustomEvent('hero-tick'));
	};
	menu.addEventListener('pointerdown', () => {
		downAt = performance.now();
	});
	for (const a of items) {
		a.addEventListener('pointerenter', (e) => {
			if (e.pointerType !== 'touch') put(a);
		});
		a.addEventListener('focus', () => put(a));
		a.addEventListener('click', (e) => {
			const to = glideTarget(e, a);
			put(a);
			downAt = Number.NEGATIVE_INFINITY;
			if (!to) return;
			e.preventDefault();
			const glide = glideTo(to);
			sceneFigure?.dispatchEvent(new CustomEvent('hero-select', { detail: { glide } }));
		});
	}
	menu.addEventListener('keydown', (e) => {
		if (e.key !== 'ArrowDown' && e.key !== 'ArrowUp') return;
		if (e.altKey || e.ctrlKey || e.metaKey || e.shiftKey) return;
		const at = items.indexOf(document.activeElement as HTMLAnchorElement);
		if (at < 0) return;
		e.preventDefault();
		items[(at + (e.key === 'ArrowDown' ? 1 : items.length - 1)) % items.length]?.focus();
	});
}

// Tooltip popovers from <template data-tip-key="..."> (hover/focus on desktop, tap toggle on touch devices)
let activeTip: HTMLElement | null = null;

function showTip(anchor: HTMLElement) {
	if (!pop) return;
	const key = anchor.dataset.tip;
	if (!key) return;
	const tpl = document.querySelector<HTMLTemplateElement>(`template[data-tip-key="${CSS.escape(key)}"]`);
	if (!tpl) return;
	activeTip = anchor;
	pop.replaceChildren(tpl.content.cloneNode(true));
	pop.hidden = false;
	const r = anchor.getBoundingClientRect();
	const pw = pop.offsetWidth;
	const ph = pop.offsetHeight;
	const left = Math.max(12, Math.min(window.innerWidth - pw - 12, r.left + r.width / 2 - pw / 2));
	const top = r.top - ph - 10 > 12 ? r.top - ph - 10 : Math.min(window.innerHeight - ph - 12, r.bottom + 10);
	pop.style.left = `${left}px`;
	pop.style.top = `${top}px`;
}

function hideTip() {
	activeTip = null;
	if (pop) pop.hidden = true;
}

for (const el of document.querySelectorAll<HTMLElement>('[data-tip]')) {
	el.addEventListener('mouseenter', () => showTip(el));
	el.addEventListener('focus', () => showTip(el));
	el.addEventListener('mouseleave', hideTip);
	el.addEventListener('blur', hideTip);
	if (el.tagName === 'BUTTON' && !el.classList.contains('piano-toggle')) {
		el.addEventListener('click', (e) => {
			e.stopPropagation();
			if (activeTip === el && pop && !pop.hidden) hideTip();
			else showTip(el);
		});
	}
}
document.addEventListener('click', (e) => {
	if (activeTip && !(e.target instanceof Node && activeTip.contains(e.target))) hideTip();
});
document.addEventListener('keydown', (e) => {
	if (e.key === 'Escape' && activeTip) hideTip();
});
window.addEventListener(
	'scroll',
	() => {
		if (activeTip) hideTip();
	},
	{ passive: true },
);

// Ambient felt-piano background music (one-shot 2-pass piece, triggered once 10 s into the hero's first rain/storm
// or immediately on button click). Lazy-loaded as its own chunk (`piano.js`) only when needed so `home.js` stays lean
// and dry page loads never start music unprompted.
const pianoButtons = [...document.querySelectorAll<HTMLButtonElement>('button.piano-toggle')];
const pianoTipTpl = document.querySelector<HTMLTemplateElement>('template[data-tip-key="piano"]');
const pianoAttr = document.querySelector<HTMLElement>('[data-piano]')?.dataset.piano;
const pianoUrl = pianoAttr ? new URL(pianoAttr, location.href).href : null;
let pianoInst: AmbientPiano | null = null;
let pianoPaused = false;
let pianoPromise: Promise<AmbientPiano | null> | null = null;
let pianoClicked = false;
const loadPiano = (): Promise<AmbientPiano | null> => {
	if (!pianoUrl) return Promise.resolve(null);
	return (pianoPromise ??= (import(pianoUrl) as Promise<{ mountAmbientPiano(opts: MountOptions): AmbientPiano }>)
		.then(({ mountAmbientPiano }) => {
			const inst = mountAmbientPiano({
				buttons: pianoButtons,
				autoStart: false,
				onState: (state) => {
					const label =
						state === 'playing'
							? 'Ambient felt piano · Click to mute'
							: state === 'muted'
								? 'Ambient felt piano (muted) · Click to play'
								: 'Ambient felt piano · Click to play';
					for (const b of pianoButtons) b.setAttribute('aria-label', label);
					if (pianoTipTpl) {
						const div = pianoTipTpl.content.firstElementChild;
						if (div) div.textContent = label;
					}
					if (activeTip && pianoButtons.includes(activeTip as HTMLButtonElement) && pop && !pop.hidden) {
						showTip(activeTip);
					}
				},
			});
			pianoInst = inst;
			if (pianoPaused) inst.setExternalPause(true);
			return inst;
		})
		.catch((e: unknown) => {
			pianoPromise = null;
			pianoClicked = false;
			console.warn('blaze: ambient piano failed to load:', e);
			return null;
		}));
};
for (const b of pianoButtons) {
	b.addEventListener('click', () => {
		if (!pianoInst && !pianoClicked) {
			pianoClicked = true;
			void loadPiano().then((p) => p?.toggle());
		}
	});
}
sceneFigure?.addEventListener(
	'hero-first-storm',
	() => {
		if (pianoClicked) return;
		void loadPiano().then((p) => {
			if (!pianoClicked) p?.trigger();
		});
	},
	{ once: true },
);
const piano = {
	setExternalPause(paused: boolean) {
		pianoPaused = paused;
		pianoInst?.setExternalPause(paused);
	},
};

// The page's small motions. Without this class nothing waits to be seen: every rule and bar is simply there.
if (!calm.matches && 'IntersectionObserver' in window) {
	document.documentElement.classList.add('live');
	// When one comes into view, every one at or above that line is shown: a jump down the page (a contents key, the
	// rail) can pass an element between two frames, and it must not stay hidden for the visitor who scrolls back up.
	const waiting = new Set(document.querySelectorAll('[data-reveal]'));
	const seen = new IntersectionObserver(
		(entries) => {
			if (!entries.some((e) => e.isIntersecting)) return;
			const line = window.innerHeight * 0.88;
			for (const el of waiting) {
				if (el.getBoundingClientRect().top > line) continue;
				el.classList.add('in');
				waiting.delete(el);
				seen.unobserve(el);
			}
		},
		{ rootMargin: '0px 0px -12% 0px' },
	);
	for (const el of waiting) seen.observe(el);
}

/**
 * The opening picture, live. The figure names its module in `data-hero`; that module's default export is
 * `mount(figure): { stop(): void }`, which draws on the figure's `canvas.print-live` over the still and sets
 * `data-live` on the figure once its first frame is shown (styles/home.css then fades the canvas in). It is fetched
 * only when the figure is on screen and the browser has WebGPU, and it pauses itself off screen. It plays under
 * `prefers-reduced-motion` too (the owner's decision, 2026-12-05: the scene is the page's content, and its motion is
 * slow and ambient); the page's own reveals and loops still stop for that setting.
 * A failed fetch or mount leaves the still, which is the same picture.
 */
const heroFigure = document.querySelector<HTMLElement>('figure[data-hero]');
if (heroFigure?.dataset.hero && 'gpu' in navigator && 'IntersectionObserver' in window) {
	const src = new URL(heroFigure.dataset.hero, location.href).href;
	const near = new IntersectionObserver((entries) => {
		if (!entries.some((e) => e.isIntersecting)) return;
		near.disconnect();
		// The model's worker first (it runs the same script, and makes the model there): its start then waits for
		// nothing the page does, not this import nor the mount (lib/hero/modelstart.ts).
		const off = modelOff(src, phoneOf(heroFigure));
		(import(src) as Promise<{ default(figure: HTMLElement, off: ReturnType<typeof modelOff>): { stop(): void } }>)
			.then((m) => m.default(heroFigure, off))
			.catch((e: unknown) => (off.stop(), console.warn('blaze: the opening picture stays a still:', e)));
	});
	near.observe(heroFigure);
	// The scene's sound switched on or off (client/lib/hero/ear.ts): by the button, a click on the scene, or a later
	// gesture when it was left on earlier this visit.
	heroFigure.addEventListener('hero-sound', (e) => {
		if (!(e instanceof CustomEvent)) return;
		const d: unknown = e.detail;
		if (typeof d !== 'object' || d === null || !('on' in d) || !('via' in d)) return;
		track('hero_sound', { on: d.on === true, via: String(d.via) });
	});
}

// The side rail's scroll-spy (desktop)
const railLinks = [...document.querySelectorAll<HTMLAnchorElement>('.rail-link[data-rail]')];
if (railLinks.length) {
	const targets = railLinks
		.map((a) => ({ a, id: a.dataset.rail!, el: document.getElementById(a.dataset.rail!) }))
		.filter((t): t is { a: HTMLAnchorElement; id: string; el: HTMLElement } => t.el !== null);

	const updateRail = () => {
		// An entry is the current one once its top is above the middle of the window: the entries stand far apart, and
		// the one that fills the window is the one being read.
		const y = window.scrollY + Math.max(160, window.innerHeight * 0.45);
		let current = targets[0];
		for (const t of targets) {
			if (t.el.getBoundingClientRect().top + window.scrollY <= y) current = t;
		}
		if (window.innerHeight + window.scrollY >= document.documentElement.scrollHeight - 40) {
			current = targets[targets.length - 1];
		}
		for (const t of targets) {
			const here = t === current;
			t.a.classList.toggle('rail-here', here);
			if (here) t.a.setAttribute('aria-current', 'location');
			else t.a.removeAttribute('aria-current');
		}
	};
	updateRail();
	// The rail's entries glide as the menu's choices do (`glideTo`), without a sound.
	for (const t of targets) {
		t.a.addEventListener('click', (e) => {
			const to = glideTarget(e, t.a);
			if (!to) return;
			e.preventDefault();
			glideTo(to);
		});
	}
	window.addEventListener('scroll', updateRail, { passive: true });
	window.addEventListener('resize', updateRail, { passive: true });
}

// Footnote jump pulse
const flashNote = () => {
	const id = location.hash.replace(/^#/, '');
	if (!id) return;
	const el = document.getElementById(id);
	if (!el?.classList.contains('note')) return;
	el.classList.add('landed');
	requestAnimationFrame(() => requestAnimationFrame(() => el.classList.remove('landed')));
};
window.addEventListener('hashchange', flashNote);
if (location.hash) flashNote();

/**
 * "What people are saying": a real horizontal scroller that drifts on its own.
 * - Drift moves `scrollLeft`, so a two-finger trackpad pan, a swipe or a wheel moves the same row.
 * - Hovering (or focusing a card) stops the drift; it resumes a moment after the pointer leaves or the pan ends.
 * - The cards are rendered twice; crossing either end jumps by one copy's width, so it loops in both directions.
 * - The two arrow keys beside the heading (`button[data-mq]`, shown from here) step it by a few cards, and a mouse
 *   can drag it; a drag does not open the card it started on.
 */
const still = calm;
for (const row of document.querySelectorAll<HTMLElement>('.marquee-row')) {
	const group = row.querySelector<HTMLElement>('.marquee-group');
	if (!group) continue;
	const RESUME_MS = 1600;
	let copy = group.offsetWidth;
	let pos = 1;
	let hovered = false;
	let lastUser = 0;
	let last = performance.now();

	const set = (x: number) => {
		pos = x;
		row.scrollLeft = x;
	};
	const wrap = () => {
		if (copy <= 0) return;
		if (pos >= copy) set(pos - copy);
		else if (pos <= 0) set(pos + copy);
	};

	row.addEventListener('pointerenter', () => (hovered = true));
	row.addEventListener('pointerleave', () => {
		hovered = false;
		lastUser = performance.now();
	});
	row.addEventListener('focusin', () => (hovered = true));
	row.addEventListener('focusout', () => (hovered = false));
	row.addEventListener(
		'scroll',
		() => {
			// Our own drift lands within a pixel of `pos`; anything else is the user panning.
			if (Math.abs(row.scrollLeft - pos) < 1.5) return;
			lastUser = performance.now();
			pos = row.scrollLeft;
			wrap();
		},
		{ passive: true },
	);
	addEventListener('resize', () => (copy = group.offsetWidth));

	// The arrows: a step of a few cards, covered at a steady quick pace (at once under reduced motion).
	let glide = 0;
	for (const b of row.closest('section')?.querySelectorAll<HTMLButtonElement>('button[data-mq]') ?? []) {
		b.hidden = false;
		b.addEventListener('click', () => {
			const step = Math.max(260, Math.min(row.clientWidth * 0.8, 906)) * Number(b.dataset.mq);
			lastUser = performance.now();
			if (still.matches) {
				set(pos + step);
				wrap();
			} else glide += step;
		});
	}

	// A mouse drags the row (a finger and a trackpad already pan it).
	let drag: { x: number; from: number; moved: boolean } | null = null;
	row.addEventListener('pointerdown', (e) => {
		if (e.pointerType === 'mouse' && e.button === 0) drag = { x: e.clientX, from: pos, moved: false };
	});
	row.addEventListener('dragstart', (e) => e.preventDefault());
	addEventListener('pointermove', (e) => {
		if (!drag) return;
		const dx = e.clientX - drag.x;
		if (!drag.moved && Math.abs(dx) < 5) return;
		drag.moved = true;
		glide = 0;
		row.classList.add('dragging');
		lastUser = performance.now();
		const x = drag.from - dx;
		set(copy > 0 ? ((x % copy) + copy) % copy || 1 : x);
	});
	const drop = () => {
		if (!drag) return;
		const moved = drag.moved;
		drag = null;
		row.classList.remove('dragging');
		lastUser = performance.now();
		// The click that ends a drag belongs to the drag, not to the card under it.
		if (moved) row.addEventListener('click', (e) => e.preventDefault(), { capture: true, once: true });
	};
	addEventListener('pointerup', drop);
	addEventListener('pointercancel', drop);

	set(1);
	const tick = (now: number) => {
		const dt = Math.min(64, now - last);
		last = now;
		if (glide !== 0) {
			const move = Math.sign(glide) * Math.min(Math.abs(glide), (2400 * dt) / 1000);
			glide -= move;
			lastUser = now;
			set(pos + move);
			wrap();
		}
		const idle = !hovered && !drag && now - lastUser > RESUME_MS && !document.hidden;
		if (idle) {
			const speed = still.matches ? 9 : 24; // px per second
			set(pos + (speed * dt) / 1000);
			wrap();
		}
		requestAnimationFrame(tick);
	};
	requestAnimationFrame(tick);
}

/**
 * The scoreboard (gen/home.ts renderScoreboard): each project is a row and a button. Pressing a row marks it and
 * replays its rebuild inside it, at the measured durations; "Run it" under the rows replays the marked row (the
 * board's `data-first` when none is marked yet). Both bars start together and each grows at a constant rate for
 * exactly as long as that build took, to its length on the board's one scale: ripgrep's blaze bar is home in 62 ms
 * while cargo's takes its 1.18 s. The row's two numerals count the elapsed time and stop on the measured value,
 * printed with the characters the page was built with (`data-cargo`, `data-blaze`). No easing: a bar's length is
 * the elapsed time over the build's time, read from the clock each frame, so a slow frame or a hidden tab cannot
 * stretch a duration.
 *
 * The markup is the finished state with no row marked, and with reduced motion that is all there is besides the
 * mark: a row can be pressed, nothing replays, and "Run it" stays hidden. Where motion is allowed the board's first
 * row (`data-first`) replays once, on its own, the first time the rows are well on screen (`AUTO_RUN`).
 */
const AUTO_RUN = true;
const board = document.querySelector<HTMLElement>('[data-score]');
if (board) {
	type Row = {
		el: HTMLButtonElement;
		name: string;
		cargoMs: number;
		blazeMs: number;
		cargo: string;
		blaze: string;
		cargoPct: number;
		blazePct: number;
		cargoBar: SVGRectElement[];
		blazeBar: SVGRectElement[];
		cargoEl: HTMLElement | null;
		blazeEl: HTMLElement | null;
	};
	const rows: Row[] = [...board.querySelectorAll<HTMLButtonElement>('button[data-pick]')].map((el) => ({
		el,
		name: el.dataset.pick ?? '',
		cargoMs: Number(el.dataset.cargoMs),
		blazeMs: Number(el.dataset.blazeMs),
		cargo: el.dataset.cargo ?? '',
		blaze: el.dataset.blaze ?? '',
		cargoPct: Number(el.dataset.cargoPct),
		blazePct: Number(el.dataset.blazePct),
		cargoBar: [...el.querySelectorAll<SVGRectElement>('rect[data-bar="cargo"]')],
		blazeBar: [...el.querySelectorAll<SVGRectElement>('rect[data-bar="blaze"]')],
		cargoEl: el.querySelector<HTMLElement>('[data-v="cargo"]'),
		blazeEl: el.querySelector<HTMLElement>('[data-v="blaze"]'),
	}));
	const runBtn = board.querySelector<HTMLButtonElement>('button[data-run]');
	const runLabel = board.querySelector<HTMLElement>('[data-run-label]');
	const say = board.querySelector<HTMLElement>('[data-say]');
	const scaleLine = say?.textContent ?? '';
	const setBar = (bar: SVGRectElement[], pct: number | string) => {
		for (const r of bar) r.setAttribute('width', `${pct}%`);
	};
	// A running count in the form of its final value: seconds for a build of a second or more, else milliseconds.
	const count = (ms: number, final: number) => (final >= 1000 ? `${(ms / 1000).toFixed(final >= 10_000 ? 1 : 2)} s` : `${Math.round(ms)} ms`);
	const tell = (text: string) => {
		if (say) say.textContent = text;
	};

	let marked: Row | null = null;
	let running: Row | null = null;
	let raf = 0;

	const mark = (r: Row) => {
		marked = r;
		for (const q of rows) q.el.setAttribute('aria-pressed', String(q === r));
	};
	/** The finished state of the row that was running: both bars home, the measured numbers. */
	const finish = () => {
		cancelAnimationFrame(raf);
		raf = 0;
		const r = running;
		running = null;
		board.removeAttribute('data-run');
		if (runLabel) runLabel.textContent = 'Run it';
		if (!r) return;
		r.el.removeAttribute('data-running');
		// (The characters the page was built with, not the numbers read from them.)
		setBar(r.cargoBar, r.el.dataset.cargoPct ?? r.cargoPct);
		setBar(r.blazeBar, r.el.dataset.blazePct ?? r.blazePct);
		if (r.cargoEl) r.cargoEl.textContent = r.cargo;
		if (r.blazeEl) r.blazeEl.textContent = r.blaze;
	};
	const idleLine = () => (calm.matches ? scaleLine : `Press a project to replay its rebuild at the measured times. ${scaleLine}`);

	const run = (r: Row) => {
		finish();
		mark(r);
		running = r;
		const t0 = performance.now();
		let blazeHome = false;
		board.dataset.run = 'on';
		r.el.dataset.running = '';
		if (runLabel) runLabel.textContent = 'Skip';
		tell(`Replaying ${r.name} at the measured times.`);
		const frame = (now: number) => {
			const t = now - t0;
			if (t >= r.cargoMs) {
				finish();
				tell(`${r.name}: cargo took ${r.cargo}, blaze ${r.blaze}. A replay of measured times.`);
				return;
			}
			const b = Math.min(t, r.blazeMs);
			setBar(r.cargoBar, (t / r.cargoMs) * r.cargoPct);
			setBar(r.blazeBar, (b / r.blazeMs) * r.blazePct);
			if (r.cargoEl) r.cargoEl.textContent = count(t, r.cargoMs);
			if (r.blazeEl) r.blazeEl.textContent = b >= r.blazeMs ? r.blaze : count(b, r.blazeMs);
			if (b >= r.blazeMs && !blazeHome) {
				blazeHome = true;
				tell(`${r.name}: blaze is done in ${r.blaze}. cargo is still building.`);
			}
			raf = requestAnimationFrame(frame);
		};
		setBar(r.cargoBar, 0);
		setBar(r.blazeBar, 0);
		raf = requestAnimationFrame(frame);
	};
	const firstRow = () => rows.find((r) => r.name === board.dataset.first) ?? rows[0] ?? null;

	for (const r of rows) {
		r.el.addEventListener('click', () => {
			if (running === r) {
				finish();
				tell(idleLine());
			} else if (calm.matches) {
				mark(r);
				tell(`${r.name}: cargo took ${r.cargo}, blaze ${r.blaze}.`);
			} else run(r);
		});
	}
	runBtn?.addEventListener('click', () => {
		if (running) {
			finish();
			tell(idleLine());
			return;
		}
		const r = marked ?? firstRow();
		if (r) run(r);
	});
	const allow = () => {
		if (runBtn) runBtn.hidden = calm.matches;
		if (calm.matches && running) finish();
		if (!running) tell(idleLine());
	};
	say?.setAttribute('aria-live', 'polite');
	allow();
	calm.addEventListener('change', allow);

	if (AUTO_RUN && 'IntersectionObserver' in window) {
		const once = new IntersectionObserver(
			(entries) => {
				if (!entries.some((e) => e.isIntersecting)) return;
				once.disconnect();
				const r = firstRow();
				if (r && !calm.matches && !running && !marked && !document.hidden) run(r);
			},
			{ threshold: 0.6 },
		);
		const list = board.querySelector('.picks');
		if (list) once.observe(list);
	}
}

// The repository line's stars (`a.repo`, under each install line): the live count from the edge-cached
// /github.json. Offline or rate-limited, the count the site was built with stays.
const ghEndpoint = document.querySelector<HTMLElement>('a.repo[data-gh-endpoint]')?.dataset.ghEndpoint;
if (ghEndpoint) {
	fetch(ghEndpoint)
		.then((r) => (r.ok ? (r.json() as Promise<{ stars?: number }>) : null))
		.then((d) => {
			if (!d || typeof d.stars !== 'number' || d.stars <= 0) return;
			const stars = d.stars.toLocaleString('en-US');
			for (const el of document.querySelectorAll<HTMLElement>('[data-gh-stars]')) el.textContent = stars;
		})
		.catch(() => {
			// The built-in count stays.
		});
}

// First-party analytics (client/lib/track.ts): the worker's `/e`, named on <main data-events>.
// Not when a script is rendering the film off this page (`?film-render`, scripts/film-render.ts): that is no visit.
const filmRender = new URLSearchParams(location.search).has('film-render');
const eventsUrl = document.querySelector<HTMLElement>('[data-events]')?.dataset.events;
if (eventsUrl && !filmRender) startTracking({ endpoint: eventsUrl });

// The film: the player (dist/js/film.js) is fetched when the reader first hovers the poster or presses play (and, where
// a mouse can hover, once the poster is near the screen and the browser is idle). Without WebGPU the poster is removed
// and the page reads the same; `#watch` opens it straight away.
//
// The poster comes alive under the pointer or the keyboard's focus: styles/home.css grows and lights it, and where
// WebGPU starts and motion is allowed the still gives way to the film's first place drawn live (`preview`), which
// looks where the pointer is. It is drawn only while hovered or focused, on screen and in a visible tab; a minute
// after the last hover the renderer is freed. Pressing play hands the live picture to the film, which flies on from it.
const filmWrap = document.querySelector<HTMLElement>('[data-film-wrap]');
const poster = filmWrap?.querySelector<HTMLButtonElement>('button[data-film]');
const scriptEl = document.getElementById('film-script');
/**
 * The film as a video (static/film/trailer.mp4, rendered by scripts/film-render.ts), full screen: what the poster
 * plays in a browser without WebGPU, and what the film offers when it cannot start. Escape or the button closes it.
 */
function playVideo(button: HTMLButtonElement, why: 'no-webgpu' | 'failed'): void {
	const mp4 = button.dataset.video;
	if (!mp4 || document.querySelector('.film-video')) return;
	const root = document.createElement('div');
	root.className = 'film film-video';
	root.setAttribute('role', 'dialog');
	root.setAttribute('aria-modal', 'true');
	root.setAttribute('aria-label', 'blaze, the film as a video');
	const video = document.createElement('video');
	video.className = 'film-vid';
	video.controls = true;
	video.autoplay = true;
	video.playsInline = true;
	video.poster = button.querySelector<HTMLImageElement>('.fp-img')?.src ?? '';
	for (const [src, type] of [
		[button.dataset.videoWebm, 'video/webm'],
		[mp4, 'video/mp4'],
	] as const) {
		if (!src) continue;
		const source = document.createElement('source');
		source.src = src;
		source.type = type;
		video.append(source);
	}
	const top = document.createElement('div');
	top.className = 'film-top';
	const x = document.createElement('button');
	x.type = 'button';
	x.className = 'film-x';
	x.setAttribute('aria-label', 'Close the video');
	x.textContent = '✕';
	top.append(x);
	root.append(video, top);
	document.body.append(root);
	document.documentElement.classList.add('film-open');
	piano.setExternalPause(true);
	requestAnimationFrame(() => root.classList.add('film-in'));
	video.focus();
	track('film.video', { why });
	const close = () => {
		document.removeEventListener('keydown', onKey);
		track('film.video_close', { seconds: Math.round(video.currentTime), ended: video.ended });
		video.pause();
		document.documentElement.classList.remove('film-open');
		piano.setExternalPause(false);
		root.remove();
		button.focus({ preventScroll: true });
	};
	const onKey = (e: KeyboardEvent) => {
		if (e.key === 'Escape' && !document.fullscreenElement) close();
	};
	document.addEventListener('keydown', onKey);
	x.addEventListener('click', close);
}

if (filmWrap && poster && scriptEl) {
	if (!('gpu' in navigator)) {
		// No WebGPU: the poster plays the film's video where the page has one, and is removed where it has none.
		if (!poster.dataset.video) filmWrap.remove();
		else {
			const n = (JSON.parse(scriptEl.textContent ?? '') as FilmScript).chapters.length;
			poster.setAttribute('aria-label', `Play the film as a video: blaze in ${n} chapters`);
			const sub = poster.querySelector('.fp-sub');
			if (sub) sub.textContent = `${n} chapters · video · sound on`;
			poster.addEventListener('click', () => playVideo(poster, 'no-webgpu'));
		}
	} else {
		type FilmModule = { openFilm(opts: FilmOpts): Promise<void>; preview(canvas: HTMLCanvasElement, script: FilmScript): Promise<FilmPreview | string> };
		const url = new URL(poster.dataset.film ?? '', location.href).href;
		let mod: Promise<FilmModule> | undefined;
		const load = () =>
			(mod ??= (import(url) as Promise<FilmModule>).catch((e: unknown) => {
				mod = undefined;
				throw e;
			}));
		let script: FilmScript | undefined;
		const filmScript = () => (script ??= JSON.parse(scriptEl.textContent ?? '') as FilmScript);

		/** How long the live picture takes to fade back to the still (`.fp-live` in styles/home.css) and the view to centre. */
		const REST_MS = 700;
		/** The renderer is freed this long after the poster was last hovered or focused. */
		const FREE_MS = 60_000;
		/** The keyboard's focus alone, with no pointer on the poster, keeps the picture live this long. */
		const FOCUS_MS = 30_000;
		let unfocus: number | undefined;
		let live: FilmPreview | null = null;
		let liveCanvas: HTMLCanvasElement | null = null;
		let starting = false;
		let noLive = false; // the renderer could not start: the still stays
		let hover = false;
		let focus = false;
		let seen = true; // some of the poster is on screen
		let playing = false; // the film is open
		let rest: number | undefined;
		let free: number | undefined;
		let told = false;

		const wanted = () => (hover || focus) && seen && !document.hidden && !playing && !still.matches;
		const drop = () => {
			live?.destroy();
			live = null;
			liveCanvas?.remove();
			liveCanvas = null;
			poster.classList.remove('fp-on');
		};
		const start = async () => {
			starting = true;
			try {
				const m = await load();
				if (playing) return;
				const canvas = document.createElement('canvas');
				canvas.className = 'fp-live';
				canvas.setAttribute('aria-hidden', 'true');
				poster.querySelector('.fp-img')?.after(canvas);
				const made = await m.preview(canvas, filmScript());
				if (typeof made === 'string' || playing) {
					if (typeof made === 'string') noLive = true;
					else made.destroy();
					canvas.remove();
					return;
				}
				live = made;
				liveCanvas = canvas;
			} catch {
				noLive = true;
				return;
			} finally {
				starting = false;
			}
			sync();
		};
		/** Draw the live picture, or let it rest, by what is true now. */
		const sync = () => {
			clearTimeout(rest);
			if (live?.lost) {
				drop();
				noLive = true;
			}
			if (wanted()) {
				clearTimeout(free);
				if (live) live.run(true, () => poster.classList.toggle('fp-on', wanted()));
				else if (!starting && !noLive) void start();
				return;
			}
			poster.classList.remove('fp-on');
			if (!live) return;
			live.point(null);
			// Off screen or in a hidden tab nothing is drawn from now; otherwise it draws on while it fades to the still.
			if (!seen || document.hidden || playing) live.run(false);
			else rest = window.setTimeout(() => live?.run(false), REST_MS);
			clearTimeout(free);
			free = window.setTimeout(drop, FREE_MS);
		};
		const hot = (by: 'pointer' | 'focus') => {
			if (!told) {
				told = true;
				track('poster_hover', { by });
			}
			sync();
		};
		const point = (e: PointerEvent) => {
			if (!live) return;
			const r = poster.getBoundingClientRect();
			live.point({ x: (e.clientX - r.left) / r.width, y: (e.clientY - r.top) / r.height });
		};
		poster.addEventListener('pointerenter', (e) => {
			if (e.pointerType === 'touch') return;
			hover = true;
			point(e);
			hot('pointer');
		});
		poster.addEventListener('pointermove', (e) => {
			if (e.pointerType !== 'touch') point(e);
		});
		poster.addEventListener('pointerleave', () => {
			hover = false;
			sync();
		});
		poster.addEventListener('focus', () => {
			// Not the focus the closing film hands back, and not a click's.
			if (playing || !poster.matches(':focus-visible')) return;
			focus = true;
			hot('focus');
			// Focus can sit there unwatched: on its own it keeps the picture live this long, not for ever.
			clearTimeout(unfocus);
			unfocus = window.setTimeout(() => {
				focus = false;
				sync();
			}, FOCUS_MS);
		});
		poster.addEventListener('blur', () => {
			clearTimeout(unfocus);
			focus = false;
			sync();
		});
		document.addEventListener('visibilitychange', sync);
		new IntersectionObserver((es) => {
			seen = es[es.length - 1]?.isIntersecting ?? true;
			sync();
		}).observe(poster);
		// Fetch the player ahead of the first hover, where there can be one and nothing asks to save data or motion.
		const saver = (navigator as Navigator & { connection?: { saveData?: boolean } }).connection?.saveData === true;
		if (matchMedia('(hover: hover)').matches && !still.matches && !saver) {
			const near = new IntersectionObserver(
				(es) => {
					if (!es.some((e) => e.isIntersecting)) return;
					near.disconnect();
					const fetchIt = () => void load().catch(() => {});
					if ('requestIdleCallback' in window) requestIdleCallback(fetchIt, { timeout: 4000 });
					else setTimeout(fetchIt, 1500);
				},
				{ rootMargin: '200px' },
			);
			near.observe(poster);
		}

		const play = async (at = 0) => {
			if (playing) return;
			playing = true;
			piano.setExternalPause(true);
			poster.classList.add('fp-loading');
			try {
				const m = await load();
				// The live picture, if there is one, goes with the film.
				const from = live ?? undefined;
				const canvas = liveCanvas;
				live = null;
				liveCanvas = null;
				clearTimeout(rest);
				clearTimeout(free);
				const opening = m.openFilm({
					script: filmScript(),
					track,
					start: at,
					from,
					read: () => document.getElementById('views')?.scrollIntoView({ behavior: 'smooth' }),
					video: poster.dataset.video ? () => playVideo(poster, 'failed') : undefined,
					onClose: () => {
						playing = false;
						piano.setExternalPause(false);
						sync();
					},
				});
				poster.classList.remove('fp-on');
				// The film left the canvas behind (its device was lost, or a film was open already): free it.
				if (canvas && poster.contains(canvas)) {
					from?.destroy();
					canvas.remove();
				}
				await opening;
			} catch (e) {
				playing = false;
				piano.setExternalPause(false);
				throw e;
			} finally {
				poster.classList.remove('fp-loading');
			}
		};
		poster.addEventListener('click', () => void play(0));
		const m = /^#watch(?:-(\d+))?$/.exec(location.hash);
		if (m || filmRender) void play(Number(m?.[1] ?? 0));
	}
}
