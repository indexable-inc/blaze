//! Bridges the coordinator's simultaneous startup dispatch to the CLI's HTTP/1.1 driver.
//! Configured HTTP LAN peers serve `/v1/store-segment/<canonical BLPS digest>`, and the
//! origin serves the same segment by range.

use blaze_fetch::p2p_swarm::RaceStats;
use blaze_own::SharedAlloc;
use blaze_remote::store_bundle::BundleDirEntry;

use super::{ConfiguredSwarmPeer, HttpStreamTransport, StreamDriverError};

pub(super) use live::{RaceDriverCache, race_wire};

mod live {
    use blaze_fetch::delta_sync::DeltaSyncLimits;
    use blaze_fetch::p2p_swarm::{
        BanReason, PeerStats, RaceAction, RaceError, RaceFetchSpec, RaceTargetKind, RaceTransport,
        ReqId, SourceId, SpeculativeRaceCoordinator, StoreBundleVerificationError,
    };
    use blaze_http::driver::{FetchEvent, Fetched, Handle, PeerDriver};
    use blaze_http::{Client, Config, ConfigOpts, Method, Proxies, Range, Request, mailbox, roots};
    use blaze_own::cap::Vec as CapVec;
    use blaze_own::fixed::FixedString;
    use blaze_own::{Alloc, DropWith, LinearGuard};
    use blaze_remote::store_bundle::StoreBundleError;
    use blaze_remote::wire_segment::WireSegmentError;
    use blaze_text::Writes;

    use super::{
        BundleDirEntry, ConfiguredSwarmPeer, HttpStreamTransport, RaceStats, SharedAlloc,
        StreamDriverError,
    };
    use crate::prebuilt_run::{
        MAX_URL_BYTES, STREAM_HTTP_TIMEOUT, STREAM_HTTP_USER_AGENT, STREAM_HTTP_WAIT_SLACK,
    };

    const ORIGIN: SourceId = SourceId(u32::MAX);

    pub(crate) struct RaceDriverCache {
        http: Option<RaceDriver>,
        https: Option<RaceDriver>,
    }

    impl RaceDriverCache {
        pub(crate) const fn new() -> Self {
            Self { http: None, https: None }
        }

        fn driver(
            &mut self,
            https_only: bool,
            alloc: Alloc<'static>,
            shared: SharedAlloc<'static>,
        ) -> Result<&mut RaceDriver, StreamDriverError> {
            let slot = if https_only { &mut self.https } else { &mut self.http };
            if slot.is_none() {
                *slot = Some(make_driver(https_only, alloc, shared)?);
            }
            slot.as_mut().ok_or(StreamDriverError::TransportFailed)
        }
    }

    struct RaceDriver {
        handle: Handle,
        events: blaze_core::chan::Receiver<FetchEvent>,
        next_key: u64,
    }

    #[derive(Clone, Copy)]
    struct Flight {
        source: SourceId,
        request: ReqId,
        key: u64,
    }

    struct PendingRace<'a> {
        driver: &'a mut RaceDriver,
        flights: [Option<Flight>; 2],
    }

    impl PendingRace<'_> {
        fn start(
            &mut self,
            request: Request<'static>,
            within: core::time::Duration,
            source: SourceId,
            req_id: ReqId,
            lan: bool,
        ) -> Result<(), StreamDriverError> {
            let slot = &mut self.flights[usize::from(u8::from(lan))];
            if slot.is_some() {
                return Err(StreamDriverError::TransportFailed);
            }
            let key = self.driver.next_key;
            self.driver.next_key = key.checked_add(1).ok_or(StreamDriverError::TransportFailed)?;
            self.driver.handle.fetch_for_race(request, within, key, lan);
            *slot = Some(Flight { source, request: req_id, key });
            Ok(())
        }

        fn take(&mut self, matches: impl Fn(Flight) -> bool) -> Option<Flight> {
            let idx = self.flights.iter().position(|slot| slot.is_some_and(&matches))?;
            self.flights[idx].take()
        }

        fn cancel(&mut self, request: ReqId) {
            if let Some(flight) = self.take(|flight| flight.request == request) {
                self.driver.handle.cancel_fetch(flight.key);
            }
        }
    }

    impl Drop for PendingRace<'_> {
        fn drop(&mut self) {
            for flight in self.flights.iter().flatten() {
                self.driver.handle.cancel_fetch(flight.key);
            }
        }
    }

    fn make_driver(
        https_only: bool,
        alloc: Alloc<'static>,
        shared: SharedAlloc<'static>,
    ) -> Result<RaceDriver, StreamDriverError> {
        let empty_tls = || {
            roots::with_roots(roots::empty_roots()).map_err(|_| StreamDriverError::TransportFailed)
        };
        let tls = if https_only {
            roots::system(roots::Places { cert_file: None, cert_dir: None }, alloc)
                .map_err(|_| StreamDriverError::TransportFailed)?
        } else {
            empty_tls()?
        };
        let origin = Config::new(ConfigOpts {
            tls,
            user_agent: STREAM_HTTP_USER_AGENT,
            timeout: STREAM_HTTP_TIMEOUT,
            alloc: shared,
        });
        let mut lan = Config::new(ConfigOpts {
            tls: empty_tls()?,
            user_agent: STREAM_HTTP_USER_AGENT,
            timeout: STREAM_HTTP_TIMEOUT,
            alloc: shared,
        });
        // The configured LAN address is a literal private or loopback IP. Keep the
        // request on that LAN endpoint by refusing redirects and disabling proxies.
        lan.redirects = 0;
        lan.proxies = Proxies::none(shared);
        let (events, rx) = blaze_core::chan::unbounded();
        let handle = Handle::spawn_with_peer(
            Client::new(origin),
            2,
            PeerDriver { client: Client::new(lan), udp_bind: None, events },
        )
        .map_err(|_| StreamDriverError::TransportFailed)?;
        Ok(RaceDriver { handle, events: rx, next_key: 1 })
    }

    pub(in crate::prebuilt_run) fn race_wire(
        transport: &mut HttpStreamTransport<'_>,
        url: &str,
        peers: &[ConfiguredSwarmPeer],
        entry: BundleDirEntry,
    ) -> Result<(blaze_own::Vec<u8, SharedAlloc<'static>>, RaceStats), StreamDriverError> {
        let alloc = transport.alloc;
        let shared = transport.shared;
        let clock = transport.clock;
        let https_only = url.starts_with("https://");
        let driver = transport.range_race.driver(https_only, alloc, shared)?;
        let mut pending = PendingRace { driver, flights: [None; 2] };
        let mut race = LinearGuard::new(
            SpeculativeRaceCoordinator::new(DeltaSyncLimits::SHIPPED),
            |race: SpeculativeRaceCoordinator| race.drop_with(alloc),
        );
        let mut by_id = blaze_own::BTreeMap::new_in(shared);
        with alloc = alloc {
            race.register_source(ORIGIN, RaceTransport::CloudflareR2Http3, PeerStats::default_origin_cdn())
                .map_err(race_error)?;
            for peer in peers.iter().filter(|peer| eligible_lan_peer(peer)) {
                by_id.entry(peer.id.0).or_insert(peer);
                race.register_source(
                    SourceId(peer.id.0),
                    RaceTransport::LanIxtp01UdpFec,
                    peer.initial_stats,
                )
                .map_err(race_error)?;
            }
        }
        let started = clock.now();
        let elapsed = || clock.now().since(started).unwrap_or_default();
        let now_us = || u64::try_from(elapsed().as_micros()).unwrap_or(u64::MAX);
        let byte_len = u32::try_from(entry.wire_len).map_err(|_| StreamDriverError::TransportFailed)?;
        with alloc = alloc {
            race.race_fetch(RaceFetchSpec {
                digest: entry.digest.0,
                kind: RaceTargetKind::StoreBundleSegment,
                byte_offset: entry.wire_offset,
                byte_len,
                now_us: now_us(),
            })
            .map_err(race_error)?;
        }

        let mut last_error = StreamDriverError::TransportFailed;
        let deadline = STREAM_HTTP_TIMEOUT.saturating_add(STREAM_HTTP_WAIT_SLACK);
        loop {
            let actions = LinearGuard::new(
                race.drain_actions(),
                |actions: CapVec<RaceAction>| actions.drop_with(alloc),
            );
            for action in actions.as_slice() {
                if let RaceAction::DispatchFetch {
                    source_id, req_id, transport, digest, byte_offset, byte_len, ..
                } = *action
                {
                    let is_lan = transport == RaceTransport::LanIxtp01UdpFec;
                    let peer_url;
                    let (url, range) = if is_lan {
                        let peer = by_id.get(&source_id.0)
                            .ok_or(StreamDriverError::InvalidPeerUrl)?;
                        peer_url = segment_url(peer.endpoint.as_str(), &digest)?;
                        (peer_url.as_str(), None)
                    } else {
                        let last = byte_offset.checked_add(u64::from(byte_len).saturating_sub(1))
                            .ok_or(StreamDriverError::TransportFailed)?;
                        let range = Range { first: byte_offset, last: Some(last) };
                        (url, Some(range))
                    };
                    let request = Request {
                        method: Method::Get,
                        url: blaze_own::String::try_from_str_in(url, shared)
                            .map_err(|_| StreamDriverError::AllocFailure)?,
                        range,
                        headers: blaze_own::Vec::new_in(shared),
                        body: blaze_own::Vec::new_in(shared),
                        gzip: false,
                        most: u64::from(byte_len),
                        https_only: !is_lan && https_only,
                    };
                    let left = deadline.saturating_sub(elapsed()).min(STREAM_HTTP_TIMEOUT);
                    pending.start(request, left, source_id, req_id, is_lan)?;
                }
            }
            drop(actions);
            if pending.flights.iter().all(Option::is_none) {
                return Err(last_error);
            }

            let left = deadline.saturating_sub(elapsed());
            let Some(FetchEvent::Http { key, fetched }) =
                mailbox::answer("BZEX01 segment race", &pending.driver.events, left)
                    .map_err(|_| StreamDriverError::TransportTimedOut)?
            else {
                return Err(StreamDriverError::TransportFailed);
            };
            let Some(Flight { source, request: req, .. }) = pending.take(|flight| flight.key == key) else {
                continue;
            };
            let bytes = match response_body(fetched, source == ORIGIN, entry) {
                Ok(bytes) => bytes,
                Err(err) => {
                    last_error = err;
                    with alloc = alloc {
                        race.on_leg_failed(source, req, now_us(), true).map_err(race_error)?;
                    }
                    continue;
                }
            };
            let verified = with alloc = alloc {
                race.on_store_bundle_segment_received(
                    source,
                    req,
                    bytes.as_slice(),
                    now_us(),
                    |digest| {
                        if digest != entry.digest.0 {
                            return Err(StoreBundleVerificationError::Tampered(BanReason::ChunkDigestMismatch));
                        }
                        entry.decode_raw(bytes.as_slice(), shared).map_err(segment_verification_error)
                    },
                )
            }
            .map_err(race_error)?;
            if let Some(segment) = verified {
                cancel_losers(&mut race, &mut pending, alloc);
                return Ok((segment, race.stats()));
            }
            last_error = StreamDriverError::HeaderDigestMismatch;
        }
    }

    fn eligible_lan_peer(peer: &ConfiguredSwarmPeer) -> bool {
        peer.is_lan && peer.endpoint.as_str().starts_with("http://")
    }

    fn segment_url(endpoint: &str, digest: &[u8; 32]) -> Result<FixedString<MAX_URL_BYTES>, StreamDriverError> {
        let mut hex = [0; 64];
        let digest = blaze_hex::encode_array_str::<32, 64>(digest, &mut hex);
        let mut url = FixedString::new();
        url.str(endpoint.trim_end_matches('/')).str("/v1/store-segment/").str(digest);
        if url.is_refused() {
            return Err(StreamDriverError::InvalidPeerUrl);
        }
        Ok(url)
    }

    fn response_body(
        fetched: Fetched<'static>,
        is_origin: bool,
        entry: BundleDirEntry,
    ) -> Result<blaze_own::Vec<u8, SharedAlloc<'static>>, StreamDriverError> {
        let (status, headers, body) = match fetched {
            Fetched::Answered { status, headers, body, .. } => (status, headers, body),
            Fetched::TimedOut => return Err(StreamDriverError::TransportTimedOut),
            Fetched::Failed(_) => return Err(StreamDriverError::TransportFailed),
        };
        if status != if is_origin { 206 } else { 200 } {
            return Err(StreamDriverError::HttpStatus { status });
        }
        if is_origin {
            let mut ranges = headers.as_slice().iter().filter(|(name, _)| {
                name.as_str().eq_ignore_ascii_case("content-range")
            });
            let valid = ranges.next().is_some_and(|(_, value)| valid_range(value.as_str(), entry));
            if !valid || ranges.next().is_some() {
                return Err(StreamDriverError::TransportFailed);
            }
        }
        Ok(body)
    }

    fn valid_range(value: &str, entry: BundleDirEntry) -> bool {
        let Some((span, size)) = value.strip_prefix("bytes ").and_then(|v| v.split_once('/')) else {
            return false;
        };
        let Some((first, last)) = span.split_once('-') else {
            return false;
        };
        first.parse::<u64>().ok() == Some(entry.wire_offset)
            && last.parse::<u64>().ok() == entry.wire_end().checked_sub(1)
            && (size == "*" || size.parse::<u64>().is_ok_and(|size| size >= entry.wire_end()))
    }

    fn cancel_losers(race: &mut SpeculativeRaceCoordinator, pending: &mut PendingRace<'_>, alloc: Alloc<'_>) {
        let actions = race.drain_actions();
        for action in actions.as_slice() {
            if let RaceAction::CancelInFlight { req_id, .. } = *action {
                pending.cancel(req_id);
            }
        }
        actions.drop_with(alloc);
    }

    fn race_error(error: RaceError) -> StreamDriverError {
        match error {
            RaceError::AllocFailure => StreamDriverError::AllocFailure,
            RaceError::TamperedOriginPayload { .. } | RaceError::UntrustedPayload => {
                StreamDriverError::HeaderDigestMismatch
            }
            RaceError::SourceLimitExceeded
            | RaceError::NoHealthySource
            | RaceError::UnknownRequest { .. }
            | RaceError::InvalidNamespace
            | RaceError::SourceBanned { .. } => StreamDriverError::TransportFailed,
        }
    }

    fn segment_verification_error(error: StoreBundleError) -> StoreBundleVerificationError {
        match error {
            StoreBundleError::Alloc(_)
            | StoreBundleError::Wire { error: WireSegmentError::Alloc(_), .. } => {
                StoreBundleVerificationError::AllocFailure
            }
            StoreBundleError::Manifest(_)
            | StoreBundleError::BadName(_)
            | StoreBundleError::TooLarge { .. }
            | StoreBundleError::Malformed { .. }
            | StoreBundleError::DigestMismatch { .. }
            | StoreBundleError::Segment(_)
            | StoreBundleError::NamespaceMismatch { .. }
            | StoreBundleError::UnexpectedMeta { .. }
            | StoreBundleError::Sink(_)
            | StoreBundleError::Wire {
                error: WireSegmentError::Segment(_)
                    | WireSegmentError::NonCanonical { .. }
                    | WireSegmentError::BadMagic { .. }
                    | WireSegmentError::UnsupportedVersion { .. }
                    | WireSegmentError::TooLarge { .. }
                    | WireSegmentError::Malformed { .. }
                    | WireSegmentError::Codec { .. }
                    | WireSegmentError::DigestMismatch { .. },
                ..
            } => StoreBundleVerificationError::Tampered(BanReason::ChunkDigestMismatch),
        }
    }
}
