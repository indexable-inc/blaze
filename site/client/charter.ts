import { mountAmbientPiano } from './lib/ambient-piano';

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
