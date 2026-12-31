//! Connections that nobody wrote (`case`), between the client of TLS here and a server of OpenSSL. Both ends have to come to the same: the version, the suite, the
//! protocol, whether a session goes on, the value of an exporter, and all bytes that were sent. The server has to see the same of this client as of Node's own one
//! with the same settings, also the alert when it fails. And where a bit of what the server sends is changed on its way, nothing wrong may be taken as right.

use std::collections::{BTreeMap, HashSet};
use std::hash::{DefaultHasher, Hash as _, Hasher as _};
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::Compared;

use crate::case::{Case, NEW, Random};
use crate::sides::{Connection, Event, Ran, Reference, Sides, show};

/// The most differences that a search looks for.
const FINDS: usize = 20;

/// How often a case that differs is tried in a smaller form.
const TRIES: usize = 400;

struct Options {
    runner: PathBuf,
    node: PathBuf,
    found: PathBuf,
    seed: u64,
    seconds: u64,
    cases: Vec<PathBuf>,
}

fn options(mut arguments: impl Iterator<Item = String>) -> Result<Options> {
    let name = arguments.next().context("which comparison?")?;
    ensure!(name == "openssl", "no comparison `{name}`: there is `openssl`");
    let (mut runner, mut node, mut found) = (None, None, None);
    let (mut seed, mut seconds, mut cases) = (0, 30, Vec::new());
    while let Some(argument) = arguments.next() {
        let value = arguments.next().with_context(|| format!("{argument} has no value"))?;
        let number = || value.parse().with_context(|| format!("`{value}` is no number"));
        match argument.as_str() {
            "--runner" => runner = Some(value.into()),
            "--input" => node = value.strip_prefix("node=").map(PathBuf::from),
            "--found" => found = Some(value.into()),
            "--seed" => seed = number()?,
            "--seconds" => seconds = number()?,
            "--case" => cases.push(value.into()),
            _ => bail!("no option {argument}"),
        }
    }
    Ok(Options {
        runner: runner.context("no --runner <executable>")?,
        node: node.context("no --input node=<directory>")?,
        found: found.context("no --found <directory>")?,
        seed,
        seconds,
        cases,
    })
}

/// The comparison, as `cargo xtask differential` calls it: 0 when all are alike, 1 when something is not, 2 when it could not run.
pub fn main(arguments: impl Iterator<Item = String>) -> ExitCode {
    match options(arguments).and_then(|options| run(&options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}

fn run(options: &Options) -> Result<bool> {
    let mut sides = Sides::new(&options.runner, &options.node)?;
    let versions = sides.versions()?;
    println!("comparing with Node {} and its OpenSSL {}", versions["node"], versions["openssl"]);
    if options.cases.is_empty() {
        return search(options);
    }
    let mut good = true;
    for path in &options.cases {
        let shown = path.display();
        let text = std::fs::read_to_string(path).with_context(|| format!("reading {shown}"))?;
        let case = serde_json::from_str(&text).with_context(|| format!("reading {shown}"))?;
        match judged(&mut sides, &case)? {
            None => println!("{shown}: no such server"),
            Some((ran, None)) => println!("{shown}: alike\n{}", ran.shown()),
            Some((ran, Some(what))) => {
                println!("{shown}: {what}\n{}", ran.shown());
                good = false;
            }
        }
    }
    Ok(good)
}

/// What a case comes to: how it ran, and what is wrong with that. `None` for a server that there is not.
fn judged(sides: &mut Sides, case: &Case) -> Result<Option<(Ran, Option<&'static str>)>> {
    Ok(sides.run(case)?.map(|ran| {
        let wrong = ran.connections.iter().enumerate().find_map(|(i, own)| wrong(case, &ran, i, own));
        (ran, wrong)
    }))
}

/// What is not as it has to be.
fn wrong(case: &Case, ran: &Ran, i: usize, own: &Connection) -> Option<&'static str> {
    if own.crash.is_some() {
        return Some("the program of the client ended");
    }
    // With another length in a record the client waits for the rest of it, and can do nothing else meanwhile.
    let can_wait = case.change.is_some();
    let is_strange = |event: &Event| match event {
        Event::NoOffer | Event::Endless => true,
        Event::CannotSend | Event::NoRenewal => !can_wait,
        _ => false,
    };
    if own.ours.iter().any(is_strange) {
        return Some("the client did not do what it was asked for");
    }
    // What comes has to be what was sent, up to where it stops.
    if !own.from_server.0.starts_with(&own.from_server.1)
        || !own.from_client.0.starts_with(&own.from_client.1)
    {
        return Some("other bytes came than were sent");
    }
    if let Some(change) = case.change {
        let is_right = own.is_well() && own.is_seen(change.byte);
        return is_right.then_some("a changed byte was taken as right");
    }
    // Both ends of each handshake say the same of it.
    let completes =
        |events: &[Event]| events.iter().filter(|event| event.is_complete()).cloned().collect::<Vec<_>>();
    let exported = |event: &Event| match event {
        Event::Complete { exported, .. } => exported.clone(),
        _ => None,
    };
    let is_one = |(ours, theirs): (&Event, &Event)| {
        ours.plain() == theirs.plain() && exported(ours).is_some() && exported(ours) == exported(theirs)
    };
    if !completes(&own.ours).iter().zip(&completes(&own.theirs)).all(is_one) {
        return Some("the two ends agreed on different things");
    }
    // The server sees the same of this client as of Node's own, if that one has something to say: it takes suites out that nothing else in its offer goes with, and
    // can have none left.
    let Some(reference) = ran.references.get(i) else { return Some("Node's client has no such connection") };
    let is_silent =
        |event: &Event| matches!(event, Event::Failed { why, .. } if why == "ERR_SSL_NO_CIPHERS_AVAILABLE");
    if reference.ours.iter().any(is_silent) {
        return None;
    }
    let plain = |events: &[Event]| {
        let is_seen = |event: &&Event| event.is_complete() || event.is_failed();
        events.iter().filter(is_seen).map(Event::plain).collect::<Vec<_>>()
    };
    if plain(&own.theirs[..own.first.1]) != plain(&reference.theirs) {
        return Some("the server sees something else than of Node's client");
    }
    if completes(&own.ours[..own.first.0]).iter().map(Event::plain).collect::<Vec<_>>()
        != completes(&reference.ours).iter().map(Event::plain).collect::<Vec<_>>()
    {
        return Some("the client comes to something else than Node's client");
    }
    if !own.ours.iter().any(Event::is_complete) || own.ours[..own.first.0].iter().any(Event::is_failed) {
        return None;
    }
    if let Some(what) = wrong_certificate(case, ran, reference, own) {
        return Some(what);
    }
    // A client that does no other handshake says so, and OpenSSL ends the connection then.
    if own.is_refused {
        let is_so = own.theirs.iter().any(Event::is_failed) && own.ours.iter().any(Event::is_failed);
        return (!is_so).then_some("a refused handshake did not end the connection");
    }
    (!own.is_well()).then_some("the connection did not go on to its end")
}

/// The certificate is one of the server's, and the status that comes with it is the one that Node's client got too. Without a certificate, a session goes on.
fn wrong_certificate(
    case: &Case,
    ran: &Ran,
    reference: &Reference,
    own: &Connection,
) -> Option<&'static str> {
    let is_resumed = own.ours.iter().any(|event| matches!(event, Event::Complete { is_resumed: true, .. }));
    let first = own.ours[..own.first.0].iter().find_map(|event| match event {
        Event::Certificate { chain, status } => Some((chain, status)),
        _ => None,
    });
    // Node gives its server the status at the first ClientHello, and behind a HelloRetryRequest there is none any more. OpenSSL's client sends a share always.
    let is_retried = own.ours.iter().any(|event| matches!(event, Event::Complete { version: NEW, .. }))
        && case.client.shares.is_empty();
    let expected = reference.ours.iter().filter(|_| !is_retried).find_map(|event| match event {
        Event::Status { status } => status.as_ref(),
        _ => None,
    });
    match first {
        None if is_resumed => None,
        None => Some("no certificate came"),
        Some((chain, _)) if !chain.first().is_some_and(|own| ran.certificates.contains(own)) => {
            Some("the certificate is none of the server's")
        }
        Some((_, status)) if !is_resumed && status.as_ref() != expected => {
            Some("another status came than for Node's client")
        }
        Some(_) => None,
    }
}

impl Ran {
    /// What each connection came to, for a reader.
    fn shown(&self) -> String {
        let one = |(i, own): (usize, &Connection)| {
            let mut out =
                format!("  {}. here   {}\n     there  {}", i + 1, show(&own.ours), show(&own.theirs));
            let (ours, theirs) = (&own.from_client, &own.from_server);
            let sizes = [ours.0.len(), ours.1.len(), theirs.0.len(), theirs.1.len()];
            out += &format!(
                "\n     bytes: {} of {} came there, {} of {} here",
                sizes[1], sizes[0], sizes[3], sizes[2]
            );
            if let Some(why) = &own.crash {
                out += &format!("\n     {why}");
            }
            if let Some(own) = self.references.get(i) {
                out += &format!(
                    "\n     Node's client: {}\n     its server: {}",
                    show(&own.ours),
                    show(&own.theirs)
                );
            }
            out
        };
        self.connections.iter().enumerate().map(one).collect::<Vec<_>>().join("\n")
    }

    /// How it ended, in a few words: a comparison is worth what it reaches.
    fn ended(&self, case: &Case) -> String {
        let Some(own) = self.connections.last() else { return "nothing".to_string() };
        let complete = own.ours.iter().find(|event| event.is_complete());
        let version = match complete {
            Some(Event::Complete { version, is_resumed, .. }) => {
                let version = if *version == NEW { "TLS 1.3" } else { "TLS 1.2" };
                format!("{version}{}", if *is_resumed { ", resumed" } else { "" })
            }
            _ => "no handshake".to_string(),
        };
        let failed = own.ours.iter().find_map(|event| match event {
            Event::Failed { is_ours, alert, .. } => Some(format!(
                "alert {} {}",
                alert.unwrap_or(0),
                if *is_ours { "of the client" } else { "of the server" }
            )),
            _ => None,
        });
        let what = if case.change.is_some() { "a changed byte, " } else { "" };
        format!(
            "{what}{version}, {}",
            failed.unwrap_or_else(|| if own.is_well() { "whole" } else { "it waits" }.to_string())
        )
    }
}

/// Look for differences on every processor until the time is over.
fn search(options: &Options) -> Result<bool> {
    println!("seed {}, {} seconds", options.seed, options.seconds);
    let end = Instant::now() + Duration::from_secs(options.seconds);
    let counts: Mutex<BTreeMap<String, usize>> = Mutex::default();
    // And how many were not the same as another one: a count says nothing when they are.
    let seen: Mutex<HashSet<u64>> = Mutex::default();
    let finds = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..processors::share())
            .map(|thread| {
                let (counts, seen, finds) = (&counts, &seen, &finds);
                scope.spawn(move || -> Result<()> {
                    let mut sides = Sides::new(&options.runner, &options.node)?;
                    let mut random = Random(options.seed.wrapping_mul(1_000).wrapping_add(thread as u64));
                    while Instant::now() < end && finds.load(Ordering::Relaxed) < FINDS {
                        let case = Case::random(&mut random);
                        let mut hasher = DefaultHasher::new();
                        case.hash(&mut hasher);
                        let Some((ran, wrong)) = judged(&mut sides, &case)? else { continue };
                        if let Some(what) = wrong {
                            let number = finds.fetch_add(1, Ordering::Relaxed);
                            keep(options, number, &mut sides, case.clone(), what)?;
                        }
                        let lock = |poisoned: std::sync::PoisonError<_>| poisoned.into_inner();
                        *counts.lock().unwrap_or_else(lock).entry(ran.ended(&case)).or_default() += 1;
                        seen.lock().unwrap_or_else(|poisoned| poisoned.into_inner()).insert(hasher.finish());
                    }
                    Ok(())
                })
            })
            .collect();
        for worker in workers {
            worker.join().map_err(|_| anyhow::anyhow!("a thread of the search ended"))??;
        }
        Ok::<_, anyhow::Error>(())
    })?;
    let counts = counts.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    let seen = seen.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    let cases = counts.values().sum();
    println!("{cases} connections, {} of them distinct:", seen.len());
    counts.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
    let differ = finds.into_inner();
    Compared { cases, differ }.say()?;
    if differ > 0 {
        println!("{differ} differences, in {}", options.found.display());
    }
    Ok(differ == 0)
}

/// Write a case that differs as small as it can be made, and say what it is.
fn keep(
    options: &Options,
    number: usize,
    sides: &mut Sides,
    mut case: Case,
    what: &'static str,
) -> Result<()> {
    let mut tries = 0;
    while let Some(smaller) = case.smaller().into_iter().find(|smaller| {
        tries += 1;
        tries <= TRIES
            && judged(sides, smaller).is_ok_and(|own| own.is_some_and(|(_, own)| own == Some(what)))
    }) {
        case = smaller;
    }
    let path = options.found.join(format!("{number:02}.json"));
    std::fs::write(&path, serde_json::to_string(&case)?)
        .with_context(|| format!("writing {}", path.display()))?;
    if let Some((ran, Some(what))) = judged(sides, &case)? {
        println!("{}: {what}\n{}", path.display(), ran.shown());
    }
    Ok(())
}
