/** Bindings from wrangler.jsonc. */
export interface Env {
	ASSETS: Fetcher;
	/** The site as deployed on 2026-12-05, the worker `ra-jit` (worker/versions.ts). Not connected under `wrangler dev`. */
	V1: Fetcher;
	/** blaze's release metadata (R2 bucket `blaze-releases`): `latest.json`, served at /latest.json. */
	RELEASES: R2Bucket;
	/** First-party analytics (R2 bucket `blaze-site-events`): one object per event batch (worker/events.ts). */
	EVENTS: R2Bucket;
	/** Secret (`wrangler secret put EVENTS_TOKEN`): the bearer token of `GET /e/export`. */
	EVENTS_TOKEN?: string;
	/** Per-client limit on `POST /e` (wrangler.jsonc `ratelimits`), keyed by the client's IP address, which is not stored. */
	EVENTS_LIMIT: RateLimit;
}
