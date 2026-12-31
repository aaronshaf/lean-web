//! Both ends of a connection: the client here, and a server of OpenSSL in Node. What goes from one to the other goes through this program, which cuts it at any place.

use std::path::Path;
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Limits, Outcome, Program, Worker};
use serde::Deserialize;
use serde::de::DeserializeOwned;
use serde_json::{Value, json};

use crate::case::{Case, Change, NEW, OLD, Random, Step, suite};

const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(120), memory: 4_096 };

/// What an exporter is asked for at the end of each handshake.
const LABEL: &str = "EXPORTER-net-tests";

/// What happens at an end.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(tag = "is", rename_all = "camelCase", rename_all_fields = "camelCase")]
pub enum Event {
    /// A handshake is over. The client here says the number of the suite, and OpenSSL its `name`.
    Complete {
        version: u16,
        #[serde(default)]
        suite: u16,
        #[serde(default)]
        name: String,
        protocol: Option<String>,
        is_resumed: bool,
        exported: Option<String>,
    },
    /// The connection is over by an alert. OpenSSL does not say which one it has sent.
    Failed {
        is_ours: bool,
        alert: Option<u8>,
        #[serde(default)]
        why: String,
    },
    /// The other end has said that it ends.
    Ended,
    Certificate {
        chain: Vec<String>,
        status: Option<String>,
    },
    /// The OCSP response that Node's client got.
    Status {
        status: Option<String>,
    },
    /// The client can send before the server's Finished.
    Early,
    /// The transport ended behind `Ended`, or without it.
    Whole,
    Cut,
    NoOffer,
    CannotSend,
    NoRenewal,
    Endless,
    #[serde(other)]
    Other,
}

impl Event {
    pub fn is_complete(&self) -> bool {
        matches!(self, Event::Complete { .. })
    }

    pub fn is_failed(&self) -> bool {
        matches!(self, Event::Failed { .. })
    }

    /// The same without the names that one side has, without the reasons of OpenSSL, and without what is another one each time.
    pub fn plain(&self) -> Event {
        match self.clone() {
            Event::Complete { version, suite: number, name, protocol, is_resumed, .. } => {
                let name = if name.is_empty() { suite(number).to_string() } else { name };
                Event::Complete { version, suite: 0, name, protocol, is_resumed, exported: None }
            }
            Event::Failed { is_ours, alert, .. } => Event::Failed { is_ours, alert, why: String::new() },
            other => other,
        }
    }
}

/// What one side has seen, for a reader.
pub fn show(events: &[Event]) -> String {
    let one = |event: &Event| match event {
        Event::Complete { version, protocol, is_resumed, .. } => {
            let Event::Complete { name, .. } = event.plain() else { return String::new() };
            let version = if *version == NEW { "TLS 1.3" } else { "TLS 1.2" };
            let resumed = if *is_resumed { ", resumed" } else { "" };
            format!("complete ({version}, {name}, {}{resumed})", protocol.as_deref().unwrap_or("no protocol"))
        }
        Event::Failed { is_ours, alert, why } => {
            let whose = if *is_ours { "failed" } else { "failed by an alert of the other end" };
            format!("{whose} ({} {why})", alert.map_or("no number".to_string(), |alert| alert.to_string()))
        }
        Event::Certificate { status, .. } => {
            format!("a certificate{}", if status.is_some() { " with a status" } else { "" })
        }
        other => format!("{other:?}"),
    };
    events.iter().map(one).collect::<Vec<_>>().join(", ")
}

#[derive(Debug, Deserialize)]
struct Said {
    #[serde(with = "hex")]
    out: Vec<u8>,
    #[serde(with = "hex")]
    data: Vec<u8>,
    events: Vec<Event>,
}

mod hex {
    use serde::{Deserialize as _, Deserializer, de::Error as _};

    pub fn deserialize<'de, D: Deserializer<'de>>(from: D) -> Result<Vec<u8>, D::Error> {
        let text = String::deserialize(from)?;
        let pair =
            |at: usize| u8::from_str_radix(text.get(at..at + 2).unwrap_or(""), 16).map_err(D::Error::custom);
        (0..text.len()).step_by(2).map(pair).collect()
    }
}

fn show_hex(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    bytes.iter().fold(String::with_capacity(2 * bytes.len()), |mut out, byte| {
        let _ = write!(out, "{byte:02x}");
        out
    })
}

/// What a server has, as Node says it.
#[derive(Debug, Deserialize)]
struct Served {
    keys: Vec<Value>,
    own: Option<Value>,
    why: Option<String>,
}

/// A connection of Node's own client: what both ends have seen.
#[derive(Clone, Debug, Deserialize)]
pub struct Reference {
    pub ours: Vec<Event>,
    pub theirs: Vec<Event>,
}

#[derive(Debug, Deserialize)]
struct References {
    outcomes: Vec<Reference>,
    why: Option<String>,
}

/// What a connection was.
#[derive(Clone, Debug, Default)]
pub struct Connection {
    /// What the client has seen in the handshake, and what the server.
    pub ours: Vec<Event>,
    pub theirs: Vec<Event>,
    /// How many of these events there were when the first handshake was over.
    pub first: (usize, usize),
    /// What each has sent, and what the other one has got.
    pub from_client: (Vec<u8>, Vec<u8>),
    pub from_server: (Vec<u8>, Vec<u8>),
    /// The bytes of the server's records, as they were.
    raw: Vec<u8>,
    /// How many handshakes both should have ended, and whether one was refused as it should be.
    pub handshakes: usize,
    pub is_refused: bool,
    /// The client died.
    pub crash: Option<String>,
}

impl Connection {
    /// Where a byte of the server's stream is: in the version of a record, which nobody has to look at, elsewhere, or behind the end.
    pub fn is_seen(&self, at: usize) -> bool {
        let mut from = 0;
        while let Some(&[_, _, _, high, low]) = self.raw.get(from..from + 5) {
            let next = from + 5 + usize::from(u16::from_be_bytes([high, low]));
            if at < next {
                return ![1, 2].contains(&(at - from)) && at < self.raw.len();
            }
            from = next;
        }
        false
    }

    fn count(events: &[Event]) -> usize {
        events.iter().filter(|event| event.is_complete()).count()
    }

    /// Whether all has gone as it should, to the end.
    pub fn is_well(&self) -> bool {
        let is_over = |events: &[Event]| events.iter().any(Event::is_failed);
        !is_over(&self.ours)
            && !is_over(&self.theirs)
            && Self::count(&self.ours) == self.handshakes
            && Self::count(&self.theirs) == self.handshakes
            && self.from_client.0 == self.from_client.1
            && self.from_server.0 == self.from_server.1
            && self.ours.contains(&Event::Whole)
            && self.theirs.contains(&Event::Ended)
    }
}

/// How a case went: its connections, and those of Node's own client.
pub struct Ran {
    pub connections: Vec<Connection>,
    pub references: Vec<Reference>,
    /// The certificates that the server has.
    pub certificates: Vec<String>,
}

pub struct Sides {
    ours: Worker,
    theirs: Worker,
}

/// The program of Node, from the directory of its input. It is the only one of its archive.
fn node(directory: &Path) -> Result<Program> {
    let release = directory.join("release");
    let mut found = Vec::new();
    for entry in std::fs::read_dir(&release).with_context(|| format!("reading {}", release.display()))? {
        found.push(entry?.path().join("bin/node"));
    }
    let [path] = &found[..] else { bail!("{} programs in {}", found.len(), release.display()) };
    ensure!(path.is_file(), "no {}", path.display());
    Ok(Program { path: path.clone(), args: vec!["-e".into(), include_str!("node.js").into()] })
}

/// An answer, or how the program has ended.
fn answer<A: DeserializeOwned>(
    worker: &mut Worker,
    request: &Value,
) -> Result<std::result::Result<A, String>> {
    Ok(match worker.ask::<Value>(request)? {
        Outcome::Answer(said) => {
            Ok(serde_json::from_value(said.clone()).with_context(|| format!("reading {said}"))?)
        }
        Outcome::OutOfTime => Err("no answer in time".to_string()),
        Outcome::OutOfMemory(megabytes) => Err(format!("{megabytes} MiB")),
        Outcome::Broken(why) => Err(why),
    })
}

impl Sides {
    pub fn new(runner: &Path, directory: &Path) -> Result<Sides> {
        let runner = Program { path: runner.to_path_buf(), args: Vec::new() };
        Ok(Sides { ours: Worker::new(runner, LIMITS), theirs: Worker::new(node(directory)?, LIMITS) })
    }

    fn node<A: DeserializeOwned>(&mut self, request: &Value) -> Result<A> {
        answer(&mut self.theirs, request)?.map_err(|why| anyhow::anyhow!("Node: {why}, for {request}"))
    }

    /// The versions of Node and of its OpenSSL.
    pub fn versions(&mut self) -> Result<Value> {
        self.node(&json!({ "ask": "versions" }))
    }

    /// Run a case. `None` for a server that OpenSSL does not make.
    pub fn run(&mut self, case: &Case) -> Result<Option<Ran>> {
        let Served { keys, own, why } =
            self.node(&json!({ "ask": "serve", "server": case.server, "own": case.client.own }))?;
        if why.is_some() {
            return Ok(None);
        }
        let exports = json!({ "label": LABEL, "size": 32 });
        let mut client = json!(case.client);
        client["exports"] = exports.clone();
        client["keys"] = json!(keys);
        client["namesTicket"] = json!(!case.client.hides_ticket);
        if case.client.starts_always {
            client["choices"] = json!({ "early": {
                "exchanges": ["rsa", "dhe_rsa", "ec_diffie_hellman"], "leastField": 2_048, "withCertificate": true,
            } });
        }
        if let Some(own) = own {
            client["own"] = own;
        }
        let mut connections = Vec::new();
        for i in 0..case.connections {
            let connection = Talk::new(self, case, i).run(&client, &exports)?;
            // A connection that failed takes its session with it, so that the next one is another one than that of the reference.
            let is_over = connection.crash.is_some() || connection.is_refused;
            connections.push(connection);
            if is_over {
                break;
            }
        }
        // A changed byte is in this connection only, and of the others its own client says what they come to.
        let mut theirs = json!(case.client);
        theirs["exports"] = exports;
        theirs["ciphers"] = json!(case.client.suite_names());
        theirs["groupNames"] = json!(case.client.group_names());
        theirs["schemeNames"] = json!(case.client.scheme_names());
        let references = if case.change.is_some() {
            Vec::new()
        } else {
            let own: References =
                self.node(&json!({ "ask": "both", "client": theirs, "connections": case.connections }))?;
            ensure!(own.why.is_none(), "Node's own client: {:?}, for {theirs}", own.why);
            own.outcomes
        };
        let certificates =
            keys.iter().filter_map(|key| key["certificate"].as_str()).map(str::to_string).collect();
        Ok(Some(Ran { connections, references, certificates }))
    }
}

/// A connection that goes on.
struct Talk<'a> {
    sides: &'a mut Sides,
    case: &'a Case,
    /// Which of the case's connections it is.
    number: usize,
    random: Random,
    /// What is on its way.
    to_client: Vec<u8>,
    to_server: Vec<u8>,
    /// Whether the client has asked for new keys, and the server has sent nothing since.
    is_waiting: bool,
    /// How many bytes the client has got.
    read: usize,
    own: Connection,
}

impl<'a> Talk<'a> {
    fn new(sides: &'a mut Sides, case: &'a Case, number: usize) -> Talk<'a> {
        let random = Random(case.seed.wrapping_add(number as u64));
        let own = Connection { handshakes: 1, ..Connection::default() };
        Talk {
            sides,
            case,
            number,
            random,
            to_client: Vec::new(),
            to_server: Vec::new(),
            is_waiting: false,
            read: 0,
            own,
        }
    }

    /// Ask the client, and keep what it says.
    fn client(&mut self, mut request: Value) -> Result<()> {
        if self.own.crash.is_some() {
            return Ok(());
        }
        // A second from one connection to the next.
        request["now"] = json!(1_000 * (1 + self.number));
        let Said { out, data, events } = match answer(&mut self.sides.ours, &request)? {
            Ok(said) => said,
            Err(why) => {
                self.own.crash = Some(why);
                return Ok(());
            }
        };
        self.to_server.extend(out);
        self.own.from_server.1.extend(data);
        let is_early = events.contains(&Event::Early);
        self.own.ours.extend(events);
        if is_early { self.send(300) } else { Ok(()) }
    }

    fn server(&mut self, request: &Value) -> Result<()> {
        let Said { out, data, events } = self.sides.node(request)?;
        self.own.raw.extend(&out);
        self.to_client.extend(out);
        self.own.from_client.1.extend(data);
        self.own.theirs.extend(events);
        Ok(())
    }

    /// The client sends so many bytes.
    fn send(&mut self, size: usize) -> Result<()> {
        let bytes = self.random.bytes(size);
        self.client(json!({ "ask": "send", "bytes": show_hex(&bytes) }))?;
        self.own.from_client.0.extend(bytes);
        Ok(())
    }

    /// Carry the bytes until none is left.
    fn settle(&mut self) -> Result<()> {
        loop {
            if !self.to_server.is_empty() {
                let bytes = std::mem::take(&mut self.to_server);
                self.server(&json!({ "ask": "receive", "bytes": show_hex(&bytes) }))?;
            } else if !self.to_client.is_empty() && self.own.crash.is_none() {
                let all = self.to_client.len();
                let most = self.random.pick(&[5, 200, 20_000, all]).min(all);
                // The first bytes come one by one at times, and then in larger pieces.
                let size = if self.read < 500 || most > 5 { 1 + self.random.below(most) } else { all };
                let mut bytes: Vec<u8> = self.to_client.drain(..size).collect();
                if let Some(Change { byte, bit }) = self.case.change
                    && let Some(own) = byte.checked_sub(self.read).and_then(|at| bytes.get_mut(at))
                {
                    *own ^= 1 << bit;
                }
                self.read += size;
                self.client(json!({ "ask": "receive", "bytes": show_hex(&bytes) }))?;
            } else {
                return Ok(());
            }
        }
    }

    fn is_over(&self) -> bool {
        let is_over = |events: &[Event]| events.iter().any(Event::is_failed);
        self.own.crash.is_some() || is_over(&self.own.ours) || is_over(&self.own.theirs)
    }

    fn step(&mut self, step: Step, version: u16) -> Result<()> {
        match step {
            Step::Send(size) => self.send(size)?,
            Step::Answer(size) => {
                self.is_waiting = false;
                let bytes = self.random.bytes(size);
                self.own.from_server.0.extend(&bytes);
                self.server(&json!({ "ask": "send", "bytes": show_hex(&bytes) }))?;
            }
            // A server answers with new keys of its own when it sends the next time, and until then nobody may ask again.
            Step::Update if version == NEW => {
                let asks = !self.is_waiting;
                self.is_waiting = true;
                self.client(json!({ "ask": "update", "asks": asks }))?;
            }
            Step::Renew if version == OLD => {
                self.own.handshakes += 1;
                self.client(json!({ "ask": "renew" }))?;
            }
            Step::Asked if version == OLD => {
                match self.case.client.renegotiates {
                    true => self.own.handshakes += 1,
                    false => self.own.is_refused = true,
                }
                self.server(&json!({ "ask": "renegotiate" }))?;
            }
            Step::Update | Step::Renew | Step::Asked => {}
        }
        self.settle()
    }

    fn run(mut self, client: &Value, exports: &Value) -> Result<Connection> {
        self.server(&json!({ "ask": "accept", "exports": exports }))?;
        let mut hello = client.clone();
        hello["ask"] = json!("connect");
        hello["seed"] = json!(show_hex(&self.random.bytes(32)));
        hello["again"] = json!(self.number > 0);
        self.client(hello)?;
        self.settle()?;
        self.own.first = (self.own.ours.len(), self.own.theirs.len());
        let version = self.own.ours.iter().find_map(|event| match event {
            Event::Complete { version, .. } => Some(*version),
            _ => None,
        });
        if let Some(version) = version {
            for step in &self.case.steps {
                if !self.is_over() {
                    self.step(*step, version)?;
                }
            }
            if !self.is_over() {
                self.client(json!({ "ask": "close" }))?;
                self.settle()?;
                self.client(json!({ "ask": "end" }))?;
            }
        }
        Ok(self.own)
    }
}
