**ID**: `027-media-and-audio` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: media · **Builds on**: spec 014, spec 020, spec 023, spec 024, spec 065, spec 068, spec 069

# Media elements, media APIs and Web Audio

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The media and audio APIs of the web, whole, bound to spec 068's codecs and containers: media elements with their text tracks, Media Source Extensions, Encrypted Media Extensions with Clear Key, WebCodecs, MediaRecorder, Media Capabilities, media capture, WebRTC's media, picture-in-picture, remote playback, media sessions, audio output, autoplay, speech, and Web Audio with every node's processing. The state machines, algorithms, events and their order are exact; decoded frames and samples come from spec 068; the samples Web Audio renders are computed by the formulas its standard gives, with what it leaves to implementations (resampling, oversampling filters, the HRTF database, the compressor's internals, band-limiting) pinned by each browser's profile, checked by running it (spec 002 FR1). Devices, networks and timing are choices (spec 014). An `OfflineAudioContext`'s output is an exact observation, so a browser's audio can be compared sample by sample.

## Scope

Each text at the version a version set pins (spec 003 FR7, FR12), transcribed into the notation where its license allows (spec 020 FR1):

- **HTML's media elements:** `HTMLMediaElement` (error codes, `src`, `srcObject` and `currentSrc`, `crossOrigin`, network states, `preload`, `buffered`, `load()`, `canPlayType()`, ready states, `seeking`, `currentTime`, `fastSeek()`, `duration`, `getStartDate()`, `paused`, playback rates and `preservesPitch`, `played`, `seekable`, `ended`, `autoplay`, `loop`, `play()` with its promises, `pause()`, `controls`, `volume`, `muted` and `defaultMuted`), the resource selection and fetch algorithms (range requests through spec 069), the media timeline, the ready states, playing and seeking, tracks (`AudioTrack`, `VideoTrack` and their lists), timed text tracks (`TextTrack`, `TextTrackCue`, `TextTrackList`, the "time marches on" algorithm, cue events), the event summary, cross-origin media; `HTMLVideoElement` (`videoWidth`, `videoHeight`, `poster`, `playsInline`), `HTMLAudioElement` and `Audio()`, `<source>` and `<track>`.
- **WebVTT:** parsing of files, cues, settings and regions; cue text parsing and its DOM; the rendering rules with `::cue` and `::cue-region` (spec 022); `VTTCue` and `VTTRegion`.
- **Media Source Extensions** (W3C, the latest published edition with `ManagedMediaSource`): `MediaSource`, `SourceBuffer` (`appendBuffer`, `abort`, `remove`, `changeType`, `mode`, `timestampOffset`, the append window), `SourceBufferList`, `ManagedMediaSource` and `ManagedSourceBuffer`, `MediaSourceHandle` in dedicated workers, the segment parser loop, coded frame processing, removal and eviction, and the byte stream formats (spec 068 FR4).
- **Encrypted Media Extensions:** `requestMediaKeySystemAccess` with its configuration matching, `MediaKeySystemAccess`, `MediaKeys` (sessions, server certificates), `MediaKeySession` (`generateRequest`, `load`, `update`, `close`, `remove`, key statuses, expiration), the `encrypted`, `message`, `keystatuseschange` and `waitingforkey` events, the initialization data formats (`cenc`, `keyids`, `webm`), and the Clear Key system with its license formats.
- **WebCodecs** with its codec registry: `VideoDecoder`, `AudioDecoder`, `VideoEncoder`, `AudioEncoder`, `ImageDecoder`, `EncodedVideoChunk`, `EncodedAudioChunk`, `VideoFrame` (formats, planes, `copyTo`, visible and coded rectangles, color spaces, transfer and close), `AudioData`, `VideoColorSpace`, the control message queue, `isConfigSupported`, flush, reset and close, and errors.
- **Recording, capabilities and capture:** MediaStream Recording; Media Capabilities (`decodingInfo`, `encodingInfo`); Media Capture and Streams (`getUserMedia`, `MediaStream`, `MediaStreamTrack`, constraints and settings, `enumerateDevices`, `devicechange`) with its extensions; Image Capture; capture from media and canvas elements; insertable streams of tracks (`MediaStreamTrackProcessor`, the standard's `VideoTrackGenerator`, and Chromium's `MediaStreamTrackGenerator` as its profile's); Capture Handle; region capture; Screen Capture (`getDisplayMedia`); captured mouse events; content hints; HTML Media Capture (the `capture` attribute of file inputs).
- **WebRTC's media** (with spec 024 FR6's connection API and spec 069's transports): `RTCRtpSender`, `RTCRtpReceiver` and `RTCRtpTransceiver`, codec negotiation and capabilities, header extensions, simulcast, scalable video coding, encoded transforms (`RTCRtpScriptTransform`), statistics, priority, the extensions document, identity; RTP and RTCP (RFC 3550, RFC 3551, RFC 4585, RFC 5104) with the payload formats of VP8 (RFC 7741), VP9 (RFC 9628), AV1 (AOM's RTP specification), Opus (RFC 7587), G.711, RED (RFC 2198), forward error correction (RFC 5109, RFC 8627) and DTMF (RFC 4733), with RTP's use in WebRTC (RFC 8834), header extensions (RFC 8285), retransmission (RFC 4588), simulcast (RFC 8851 to RFC 8853), audio levels (RFC 6464, RFC 6465), comfort noise (RFC 3389), SFrame (RFC 9605) with `RTCRtpSFrameEncryptor` and `RTCRtpSFrameDecryptor`, and H.264's SDP parameters (RFC 6184), which the browsers' offers name even while its decoder waits for vjeux (spec 068 DEC-2).
- **Playback surfaces and policies:** Picture-in-Picture and Document Picture-in-Picture; Remote Playback; Media Session; audio output devices (`setSinkId`, `selectAudioOutput`); Audio Session; Autoplay Policy Detection; `requestVideoFrameCallback`; `getVideoPlaybackQuality`.
- **Web Speech:** `speechSynthesis` with its voices and utterance events, and `SpeechRecognition` with its results.
- **Web Audio** (W3C, the latest published version, with what each profile's engine ships beyond it): every interface of §1 (`BaseAudioContext`, `AudioContext`, `OfflineAudioContext`, `AudioBuffer`, `AudioNode` with its tail-time and lifetime, `AudioParam`, `AudioScheduledSourceNode`, `AnalyserNode`, `AudioBufferSourceNode`, `AudioDestinationNode`, `AudioListener`, `AudioProcessingEvent`, `BiquadFilterNode`, `ChannelMergerNode`, `ChannelSplitterNode`, `ConstantSourceNode`, `ConvolverNode`, `DelayNode`, `DynamicsCompressorNode`, `GainNode`, `IIRFilterNode`, `MediaElementAudioSourceNode`, `MediaStreamAudioDestinationNode`, `MediaStreamAudioSourceNode`, `MediaStreamTrackAudioSourceNode`, `OscillatorNode` and `PeriodicWave`, `PannerNode`, `ScriptProcessorNode`, `StereoPannerNode`, `WaveShaperNode`, the AudioWorklet with its global scope, node and processor, `AudioPlaybackStats`); §2's processing model (control and rendering threads, asynchronous operations, supported sample rates, render quantum sizes, rendering an audio graph, interruptions, errors from system resources, unloading); §3 dynamic lifetime; §4 channel up-mixing and down-mixing with the speaker layouts and channel order; §5 audio signal values; §6 spatialization (azimuth and elevation, the panning algorithms, distance effects, sound cones).

WebXR, which the WPT map first put here, is spec 024's: it is a device API whose rendering goes through spec 026.

## Terms

- **Media timeline**: the element's current playback position, timeline offset and duration as HTML defines them, advanced by choices for buffering and network timing.
- **Render quantum**: the block of frames Web Audio renders at once (128 by default, or the size `renderSizeHint` gives where a profile supports it).
- **Engine-defined part**: what a standard leaves to implementations (Web Audio's resampling and oversampling filters, the HRTF impulse responses, the compressor's internals, oscillators' band-limiting, a codec's concealment), given by the profile.

## Requirements

### Media elements

- **FR1 — The media element's state machine.** Every attribute and method of `HTMLMediaElement`, `HTMLVideoElement` and `HTMLAudioElement` and every algorithm of HTML's media section MUST be transcribed and executed: resource selection with `<source>` children and `srcObject`, fetching with range requests and the `suspend` and `stalled` events, network and ready states and the exact order of every event they fire, `play()` and `pause()` with their pending promises and the tasks that resolve them, seeking (with `fastSeek`), the playback rate and direction, looping, ending, `played`, `seekable` and `buffered` ranges, volume and muting, error handling with `MediaError`, and the effects of removing an element from the document. Decoding goes through spec 068, buffering and network timing are choices, and the media timeline advances with the event loop's clock (spec 014).
- **FR2 — Tracks and text tracks.** Audio and video track lists with selection and their events; `TextTrack` modes and their loading; cues of every kind; the "time marches on" algorithm with its `enter` and `exit` events and `cuechange`; `addTextTrack`; and `<track>` loading MUST follow HTML.
- **FR3 — WebVTT.** Parsing of files (the signature, headers, regions, cues with their timings and settings, comments, styles), the cue text parser and its DOM fragments, `VTTCue` and `VTTRegion`, and the rendering rules with their positioning, line and snap-to-lines processing, and `::cue` styles (spec 022) MUST follow WebVTT.
- **FR4 — Autoplay.** Each profile's autoplay policy MUST be modeled: muted autoplay, user activation (spec 014), the document's and element's policies that `navigator.getAutoplayPolicy` reports, and engine heuristics (such as a media engagement score) as choices within what the profile's browser allows.

### Media APIs

- **FR5 — Media Source Extensions.** `MediaSource` and `ManagedMediaSource` with their ready states and events, `SourceBuffer` with the segment parser loop, the initialization segment received algorithm, the coded frame processing algorithm in both modes with timestamp offsets, append windows, discontinuities and splicing, `remove` with the coded frame removal algorithm, eviction (which frames are evicted is a choice within the text's rules, and `QuotaExceededError` is a choice where the text allows), `changeType`, duration changes, `endOfStream`, and `MediaSourceHandle` across workers MUST be exact, with byte streams parsed by spec 068 FR4.
- **FR6 — Encrypted Media Extensions.** Key system access with configuration matching (robustness, distinctive identifiers, persistent state, session types, encryption schemes), sessions with their state and every event, key statuses and expiration, and decryption of `cenc`, `cbcs` and `cbcs-1-9` samples (spec 068 FR1, spec 063) and of encrypted WebM frames (AES in counter mode with a signal byte in each frame, read by spec 068 FR2, with the cryptography of spec 063 FR13), `getStatusForPolicy()`, and the reasons a session's `closed` promise gives, MUST be exact for Clear Key, with its license request and response formats. Other key systems are closed: their availability is the profile's and what their sessions return is a choice.
- **FR7 — WebCodecs.** Every interface of the Scope with its configuration validation, `isConfigSupported` answered by the profile, the control message queue with `dequeue` events and saturation, the decode and encode processing models with output callbacks in order, flush, reset and close with their promises and errors, `VideoFrame` with its pixel formats, layouts, rectangles, color spaces (spec 065) and lifetime, `AudioData` with its formats, and `ImageDecoder` (through spec 066 for images, spec 068 for animations in video containers) MUST be exact; decoding goes through spec 068, and encoding is spec 068 FR15's allowed set.
- **FR8 — Recording and capabilities.** MediaRecorder's states, its `mimeType` selection, `start` with a time slice, `dataavailable` timing as a choice within the text, `requestData`, pausing and errors, with encoders by spec 068 FR15, and Media Capabilities' answers (`supported`, `smooth`, `powerEfficient`) as the profile's for each configuration, MUST be modeled.
- **FR9 — Capture.** `getUserMedia` and `getDisplayMedia` with their permission checks (spec 029), constraint processing with the fitness distance and the `OverconstrainedError`, track states, settings and capabilities, cloning and ending, `enumerateDevices` with its privacy rules, `devicechange`, Image Capture, capture from elements and canvases (spec 023), insertable streams, Capture Handle, region capture, captured mouse events, content hints and HTML Media Capture MUST follow their texts, with devices, their media and the user's choices in permission prompts as choices (spec 024).
- **FR10 — WebRTC's media.** Transceivers with their directions and the negotiation of codecs, header extensions, simulcast and SVC modes in SDP (with spec 024 FR6's offer and answer), RTP packetization and depacketization of each payload format, RTCP reports and feedback, the jitter buffer and playout, congestion control and bandwidth estimation, and audio processing (echo cancellation, gain control, noise suppression) MUST be modeled, with what the texts leave to implementations as choices or the profile's; encoded transforms MUST give scripts the frames the text defines, and SFrame's encryptor and decryptor MUST protect them as RFC 9605 says (spec 063); and `getStats` MUST report every statistic of the statistics document from the model.
- **FR11 — Playback surfaces and policies.** Picture-in-Picture and Document Picture-in-Picture (entering, leaving, the window and its events), Remote Playback (availability and connection states as choices), Media Session (metadata, action handlers, position state, playback state), audio output selection, Audio Session types and states, `requestVideoFrameCallback` with its metadata at each rendering opportunity (spec 020 FR5), and `getVideoPlaybackQuality`'s counters MUST follow their texts.
- **FR12 — Speech.** `speechSynthesis` (voices as the profile's list, the utterance queue, `speak`, `cancel`, `pause`, `resume`, and boundary and end events with their timing as choices) and `SpeechRecognition` (its states and events, with results as choices) MUST follow Web Speech; the audio a voice produces is a choice.

### Web Audio

- **FR13 — Contexts and the processing model.** `AudioContext` and `OfflineAudioContext` (construction with sample rate, latency hint and sink; starting only when the context is allowed to start, which is the profile's autoplay rule for audio (FR4); states with `resume`, `suspend` and `close` and their promises; `startRendering` and `oncomplete`; `suspend` at a time for offline contexts), `decodeAudioData` with spec 068's decoders and resampling to the context's rate (the resampler is the profile's), the control and rendering threads with their message passing, render quanta, the rendering algorithm of §2.6 (ordering of nodes, cycles with delays, muting of cycles without one), interruptions and system errors as choices, and unloading MUST be exact.
- **FR14 — Every node's processing.** Each node of §1 MUST compute its output from its inputs and parameters by the formulas and algorithms its section gives: gain; delay with its interpolation; the biquad filters by the coefficients §1.13 gives; IIR filters with the errors the text gives (empty or too long coefficient lists, a `feedforward` of zeros, a first `feedback` coefficient of zero) and no stability check, which a browser may only warn about; oscillators with each waveform and `PeriodicWave` with its normalization; the wave shaper's curve with its interpolation and oversampling; the convolver with its normalization and channel configurations; the analyser's Blackman window, FFT, smoothing and conversions to bytes and decibels; the dynamics compressor as §1.19 describes it; constant sources; buffer sources with loop points, playback rate, detune and their resampling; channel mergers and splitters; stereo panning; spatial panning with equal-power and HRTF panning, distance models and cones (§6); the media sources and destinations; `ScriptProcessorNode` with its buffering; and the AudioWorklet (§1.32) with `process()` called on the rendering thread, parameter descriptors, its `MessagePort`, and errors ending the processor. Engine-defined parts MUST come from the profile.
- **FR15 — Automation.** `AudioParam`'s event list (`setValueAtTime`, `linearRampToValueAtTime`, `exponentialRampToValueAtTime`, `setTargetAtTime`, `setValueCurveAtTime`, `cancelScheduledValues`, `cancelAndHoldAtTime`) with its insertion and overlap rules and errors, a-rate and k-rate computation, the computed value with nominal ranges and clamping, and connections into parameters, MUST be exact.
- **FR16 — Channels.** Channel counts, count modes and interpretations, up-mixing and down-mixing for each speaker layout and the discrete rules (§4), tail-times and their effect on channel counts (§4.3), and the dynamic lifetime of nodes (§3) MUST be exact.
- **FR17 — Audio as an observation.** The samples an `OfflineAudioContext` renders MUST be an observation (spec 001 FR3) that is exact given the profile; a real-time context's output MUST be its samples with their timing, latencies (`baseLatency`, `outputLatency`) and the playback statistics as choices.

### Profiles, order, checks and proofs

- **FR18 — Profiles.** Each browser profile MUST pin, checked by running its browser: the containers and codecs `canPlayType` and `isConfigSupported` accept; its autoplay policy; its key systems; its Web Audio engine's engine-defined parts (the resampler of `decodeAudioData` and buffer sources, oversampling filters, HRTF impulse responses, the compressor's algorithm, oscillators' band-limiting, denormal handling); its supported sample rates and render quantum sizes; its FFT, and the processor's instruction set a comparison runs on (x86-64 or ARM, with or without fused multiply-adds), on which the rounding of every sample depends; its media pipeline's quirks that the texts leave open (when `loadedmetadata` fires relative to the first frame, which frames are shown after a seek); and Node's, where it has a counterpart.
- **FR19 — Order of work.** *(review)* Phase 1 (spec 006 M20): FR1, FR2, FR13 to FR17 with `OfflineAudioContext`. Phase 2: FR3, FR5, FR7, FR8. Phase 3: FR4, FR6, FR9 to FR12 and FR18's profiles in full. Until an API is on `main`, its interface MUST be absent in the profile's environment, as in a browser without it, and a page that reaches it MUST stop with `unsupported` and its section. Its phases are checkpoints of completeness, not a schedule: once this subsystem has its agent, every phase is worked on in bulk, by construct, until the subsystem is complete, and spec 004 FR25 counts each (spec 002 FR18, spec 006 DEC-8, DEC-9).
- **FR20 — Conformance.** These WPT directories MUST run under spec 004 FR2, each checked to exist at the pinned commit: `html/semantics/embedded-content/media-elements`, `webvtt`, `media-source`, `encrypted-media`, `webcodecs`, `mediacapture-record`, `media-capabilities`, `mediacapture-streams`, `mediacapture-image`, `mediacapture-fromelement`, `mediacapture-insertable-streams`, `mediacapture-extensions`, `mediacapture-handle`, `mediacapture-region`, `screen-capture`, `mst-content-hint`, `webrtc`, `webrtc-encoded-transform`, `webrtc-extensions`, `webrtc-stats`, `webrtc-svc`, `webrtc-identity`, `webrtc-priority`, `webrtc-ice`, `picture-in-picture`, `document-picture-in-picture`, `remote-playback`, `mediasession`, `audio-output`, `audio-session`, `autoplay-policy-detection`, `video-rvfc`, `media-playback-quality`, `speech-api`, `html-media-capture`, `captured-mouse-events` and `webaudio`. `cargo xtask differential <browser> --audio` MUST compare `OfflineAudioContext` renderings sample by sample with each browser's under its profile, and `cargo xtask differential <browser> --media` the media elements' event orders and states.
- **FR21 — Theorems.** These MUST be proved:
  - `offline_render_deterministic`: an `OfflineAudioContext`'s rendering of a graph without an `AudioWorkletNode` or a `ScriptProcessorNode` is a function of its graph, its inputs, its automation and the profile, with no choice; with them, it is a function of those and of the outputs their scripts return, taken as inputs;
  - `automation_reaches_targets`: for an a-rate parameter with no other event at the same time, a linear or exponential ramp's computed value equals its target at its end time, and `setValueAtTime` takes effect at the first frame at or after its time; for a k-rate parameter, whose value is taken once per render quantum (§1.6), at the first frame of the next render quantum;
  - `mixing_rules`: up-mixing then down-mixing with the speaker rules gives back the signal unchanged for 1 → 2 → 1, 1 → 5.1 → 1, 2 → 5.1 → 2 and 4 → 5.1 → 4 channels (through quad from mono or stereo it halves the signal, §4.4 and §4.5, and is not claimed);
  - `media_events_ordered`: the events of a media element follow HTML's state machine (no `playing` before `play`, `canplaythrough` only after `canplay`, `ended` only at the end of the timeline);
  - `mse_buffered_is_frames`: a `SourceBuffer`'s `buffered` ranges are the union of the presentation intervals of its coded frames, within the text's gap tolerance;
  - `clearkey_decrypts`: Clear Key decryption with the session's key gives back the frames that were encrypted.

## The shape in Lean

```lean
namespace Web.Media

structure MediaElement where
  networkState : NetworkState
  readyState : ReadyState
  timeline : MediaTimeline          -- current position, offset, duration
  pendingPlayPromises : List PromiseId
  …

/-- One step of HTML's media algorithms, with the events it queues. -/
def step : Profile → MediaElement → MediaInput → MediaElement × List Task

namespace WebAudio
  structure Graph where (nodes : Array Node) (edges : List Edge) (paramEdges : List ParamEdge)
  /-- One render quantum of §2.6: every node in order, exact given the profile. -/
  def renderQuantum : Profile → Graph → RenderState → RenderState × Block
  def computedValue : AudioParam → EventList → Time → Float   -- FR15
end WebAudio

theorem offline_render_deterministic (p : Profile) (g : Graph) (s : RenderState) :
    ∀ c₁ c₂ : Choices, offlineRender p g s c₁ = offlineRender p g s c₂
```

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO suite wpt/html/semantics/embedded-content/media-elements`; `TODO theorem Web.Media.media_events_ordered` | conformance, proof |
| FR2 | `TODO suite wpt/html/semantics/embedded-content/media-elements` (tracks) | conformance |
| FR3 | `TODO suite wpt/webvtt` | conformance |
| FR4 | `TODO suite wpt/autoplay-policy-detection` | conformance |
| FR5 | `TODO suite wpt/media-source`; `TODO theorem Web.Media.mse_buffered_is_frames` | conformance, proof |
| FR6 | `TODO suite wpt/encrypted-media`; `TODO theorem Web.Media.clearkey_decrypts` | conformance, proof |
| FR7 | `TODO suite wpt/webcodecs` | conformance |
| FR8 | `TODO suite wpt/mediacapture-record`, `TODO suite wpt/media-capabilities` | conformance |
| FR9 | `TODO suite wpt/mediacapture-streams`, `TODO suite wpt/screen-capture` | conformance |
| FR10 | `TODO suite wpt/webrtc`, `TODO suite wpt/webrtc-stats`, `TODO suite wpt/webrtc-encoded-transform` | conformance |
| FR11 | `TODO suite wpt/picture-in-picture`, `TODO suite wpt/mediasession`, `TODO suite wpt/video-rvfc` | conformance |
| FR12 | `TODO suite wpt/speech-api` | conformance |
| FR13 | `TODO suite wpt/webaudio` (the context and processing model) | conformance |
| FR14 | `TODO suite wpt/webaudio` (the nodes); `TODO xtask differential chromium --audio` | conformance, differential |
| FR15 | `TODO suite wpt/webaudio` (`the-audioparam-interface`); `TODO theorem Web.Media.automation_reaches_targets` | conformance, proof |
| FR16 | `TODO suite wpt/webaudio` (`the-audio-api/the-channelmergernode-interface`, `the-channelsplitternode-interface`, channel rules); `TODO theorem Web.Media.mixing_rules` | conformance, proof |
| FR17 | `TODO suite wpt/webaudio` (`the-offlineaudiocontext-interface`); `TODO theorem Web.Media.offline_render_deterministic` | conformance, proof |
| FR18 | `TODO xtask differential chromium --media`, `TODO xtask differential firefox --audio` | differential |
| FR19 | `review: phase order; APIs absent until on main` | review |
| FR20 | `TODO xtask conformance wpt` (FR20's directories) | conformance |
| FR21 | `TODO theorem Web.Media.offline_render_deterministic`, `TODO theorem Web.Media.automation_reaches_targets`, `TODO theorem Web.Media.mixing_rules`, `TODO theorem Web.Media.media_events_ordered`, `TODO theorem Web.Media.mse_buffered_is_frames`, `TODO theorem Web.Media.clearkey_decrypts` | proof |

## Decision log

### DEC-1 — Audio samples formalized

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Spec 023 had rendered samples as choices; Web Audio's standard gives its nodes as formulas, so the samples are computed, and what it leaves open is each engine's. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Exhaustive, by the texts' tables of contents

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." This spec now names every part of HTML's media section, WebVTT, Media Source Extensions, Encrypted Media Extensions, WebCodecs, recording, capabilities and capture, WebRTC's media with its payload formats, the playback surfaces and policies, Web Speech, and every interface and section of Web Audio, with the WPT directories each checked to exist (Dec 28 2026). WebXR moves to spec 024. Coordinator's decision, Dec 28 2026.
