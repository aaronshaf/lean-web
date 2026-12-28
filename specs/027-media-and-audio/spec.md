**ID**: `027-media-and-audio` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: media · **Builds on**: spec 014, spec 020, spec 023, spec 024, spec 068

# Media elements and Web Audio

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The media and audio APIs of the web, bound to spec 068's codecs: media elements and their text tracks, Media Source Extensions, Encrypted Media Extensions, WebCodecs, MediaRecorder, Web Audio's graph with every node's processing, and WebRTC's media. The state machines and events are exact, decoded frames and samples come from spec 068, and the samples Web Audio renders are computed by the formulas its standard gives, so a browser's audio output can be checked against its profile.

## Terms

- **Render quantum**: the block of 128 sample-frames in which Web Audio processes its graph.

## Requirements

- **FR1 — Media elements.** `HTMLMediaElement` MUST follow the HTML standard's state machine (network and ready states, the order of its events, `play()` and its promise, seeking, the autoplay policy of each profile), with decoding through spec 068 and buffering and network timing as choices; text tracks MUST follow WebVTT's parsing and rendering rules, drawn through spec 022.
- **FR2 — Media APIs.** Media Source Extensions, Encrypted Media Extensions (with the Clear Key system modeled; other content decryption modules are closed, and what they return is a choice), WebCodecs (decoding through spec 068, encoding as spec 068 FR5 says), MediaRecorder, Media Capabilities and Media Session MUST follow their standards.
- **FR3 — Web Audio's graph.** The audio graph MUST be rendered in render quanta as the Web Audio standard defines: every node's processing computed by its formulas (gain, delay, biquad, IIR, oscillator with periodic waves, wave shaper with oversampling, convolver, analyser with its windowing and FFT, stereo panner, equal-power panner, channel splitting and merging, the mixing rules), AudioParam automation exact, AudioWorklet's processors as agents (spec 024 FR1). The dynamics compressor and HRTF panning, which the standard leaves to the implementation, MUST be each profile's engine's, with its impulse responses as data.
- **FR4 — Audio as an observation.** The samples a graph renders MUST be an observation (spec 001 FR3): exactly what `OfflineAudioContext` gives, and with real-time output, the samples with their timing as choices.
- **FR5 — WebRTC media.** RTP and RTCP with the codecs' payload formats, the jitter buffer and playout as choices, codecs through spec 068 and transports through spec 069 MUST be modeled below spec 024 FR4's API.
- **FR6 — Conformance.** WPT's `html/semantics/embedded-content/media-elements`, `media-source`, `encrypted-media`, `webcodecs`, `webaudio`, `webvtt` and `mediacapture-record` MUST run under spec 004 FR2; `cargo xtask differential <browser> --audio` MUST compare `OfflineAudioContext` output with each browser's under its profile.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO suite wpt/html/semantics/embedded-content/media-elements`, `TODO suite wpt/webvtt` | conformance |
| FR2 | `TODO suite wpt/media-source`, `TODO suite wpt/encrypted-media`, `TODO suite wpt/webcodecs` | conformance |
| FR3 | `TODO suite wpt/webaudio` | conformance |
| FR4 | `TODO xtask differential chromium --audio` | differential |
| FR5 | `TODO rtp_payload_cases` | unit |
| FR6 | `TODO xtask conformance wpt` (the directories of FR6) | conformance |

## Decision log

### DEC-1 — Audio samples formalized

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Spec 023 had rendered samples as choices; Web Audio's standard gives its nodes as formulas, so the samples are computed, and what it leaves open is each engine's. Coordinator's decision on the split, Dec 28 2026.
