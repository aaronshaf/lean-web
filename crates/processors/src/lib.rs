#![forbid(unsafe_code)]
//! Processors that several programs share (spec 004 FR10). The steps of a landing run beside each other, so each keeps to a number of processors; and
//! a limit on how long a program may take counts only the time in which it could run, so that it means the same on a machine that is busy with
//! other things.

use std::collections::BTreeMap;
use std::fs;
use std::sync::mpsc::{Receiver, RecvTimeoutError};
use std::time::{Duration, Instant};

/// How many processors a program may keep busy, for one that is started beside others. What it starts itself is told the same.
pub const SHARE: &str = "LEAN_WEB_PROCESSORS";

/// As many processors as this program may keep busy at the same time: its share, or all there are when nobody has said one.
pub fn share() -> usize {
    said(std::env::var(SHARE).ok().as_deref()).unwrap_or_else(all)
}

fn said(share: Option<&str>) -> Option<usize> {
    share?.trim().parse().ok().filter(|share| *share > 0)
}

/// All the processors that there are.
pub fn all() -> usize {
    std::thread::available_parallelism().map_or(1, usize::from)
}

/// How long a process could run: the time by the clock, without what it has waited for a processor. One that sleeps, waits for something else or hangs
/// could run all the time.
pub struct Had {
    process: u32,
    started: Instant,
    looked: Instant,
    threads: BTreeMap<u32, Thread>,
    waited: Duration,
}

impl Had {
    /// From now on.
    pub fn of(process: u32) -> Had {
        let threads =
            threads(process).into_iter().map(|(id, now)| (id, Thread { now, counted: Duration::ZERO }));
        let now = Instant::now();
        Had { process, started: now, looked: now, threads: threads.collect(), waited: Duration::ZERO }
    }

    /// How long that is up to now. The more often somebody asks, the better it is known: what a thread has waited is told when it runs again, and
    /// never of one that has ended.
    pub fn until_now(&mut self) -> Duration {
        let (now, threads) = (Instant::now(), threads(self.process));
        self.waited += waited(now - self.looked, &mut self.threads, threads);
        self.looked = now;
        (now - self.started).saturating_sub(self.waited)
    }
}

/// What the system says of a thread: whether it runs or waits for a processor, and how long it has done each since it is there.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Says {
    wants_to_run: bool,
    ran: Duration,
    waited: Duration,
}

#[derive(Clone, Copy, Debug, Default)]
struct Thread {
    now: Says,
    /// What was counted of a wait that is not over. The system says how long one was when it is over.
    counted: Duration,
}

/// How long a process has waited for a processor since the last look, which was so long ago: what the thread has that has waited most, for the others
/// may wait for that one. A wait that is over now can have begun before the last look; then this is more than the time since.
fn waited(time: Duration, threads: &mut BTreeMap<u32, Thread>, now: BTreeMap<u32, Says>) -> Duration {
    let mut most = Duration::ZERO;
    let mut next = BTreeMap::new();
    for (id, now) in now {
        let old = threads.get(&id).copied().unwrap_or_default();
        // It wants to run, and has not run at all since the last look.
        let (waited, counted) = match now.wants_to_run && now == old.now {
            true => (time, old.counted + time),
            false => (now.waited.saturating_sub(old.now.waited + old.counted), Duration::ZERO),
        };
        most = most.max(waited);
        next.insert(id, Thread { now, counted });
    }
    *threads = next;
    most
}

/// What the system says of each thread of a process; of none where it says nothing. Not every kernel says which processes another one has started, and
/// what we give a limit to does its work itself.
fn threads(process: u32) -> BTreeMap<u32, Says> {
    let mut found = BTreeMap::new();
    for thread in fs::read_dir(format!("/proc/{process}/task")).into_iter().flatten().flatten() {
        let read = |file: &str| fs::read_to_string(thread.path().join(file)).unwrap_or_default();
        let id = thread.file_name().to_str().and_then(|id| id.parse().ok());
        // How long it has run and how long it has waited for that, in nanoseconds, and how often it ran.
        let times = read("schedstat");
        let mut times = times.split(' ').map(|time| time.trim().parse().ok().map(Duration::from_nanos));
        // Its state is behind its name, which can have anything in it.
        let wants_to_run = read("stat").rsplit_once(") ").is_some_and(|(_, after)| after.starts_with('R'));
        if let (Some(id), Some(Some(ran)), Some(Some(waited))) = (id, times.next(), times.next()) {
            found.insert(id, Says { wants_to_run, ran, waited });
        }
    }
    found
}

/// Wait for what a process sends, for as long as it has had this time; nothing when that is over, or when nobody sends any more. `look` is asked
/// again and again while it lasts, and ends the waiting with what it finds.
pub fn receive<T, E>(
    from: &Receiver<T>,
    process: u32,
    most: Duration,
    mut look: impl FnMut() -> Result<(), E>,
) -> Result<Received<T>, E> {
    let mut had = Had::of(process);
    loop {
        let left = most.saturating_sub(had.until_now());
        if left.is_zero() {
            return Ok(Received::TooLate);
        }
        match from.recv_timeout(left.min(LOOK)) {
            Ok(it) => return Ok(Received::It(it)),
            Err(RecvTimeoutError::Disconnected) => return Ok(Received::Nobody),
            Err(RecvTimeoutError::Timeout) => look()?,
        }
    }
}

/// How often somebody looks what a program has had.
const LOOK: Duration = Duration::from_millis(100);

/// What came of waiting for a program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Received<T> {
    It(T),
    /// The program has had its time.
    TooLate,
    /// It has closed what it sends through.
    Nobody,
}

#[cfg(test)]
mod tests {
    use std::process::{Child, Command};

    use super::*;

    /// spec 004 FR10: a program keeps to the number of processors that it was told, and takes all when nobody has said one.
    #[test]
    fn a_share_is_what_was_said() {
        assert_eq!((said(Some("12")), said(Some(" 3\n"))), (Some(12), Some(3)));
        for nothing in [None, Some(""), Some("0"), Some("-1"), Some("many")] {
            assert_eq!(said(nothing), None);
        }
        assert!(all() >= 1);
    }

    /// spec 004 FR4, FR10: between two looks a program has waited for a processor as long as the thread that has waited most. The system says how long a
    /// wait was when it is over, so a thread that wants to run and has not run since the last look has waited all that time, and that does not count
    /// again when the wait is over.
    #[test]
    fn waiting_for_a_processor_does_not_count() {
        let millis = Duration::from_millis;
        let says = |state: char, ran, waited| Says {
            wants_to_run: state == 'R',
            ran: millis(ran),
            waited: millis(waited),
        };
        // For each look, 100 ms after the one before: what each thread says then, and how long the program has waited.
        let check = |first: &[(u32, Says)], looks: &[(&[(u32, Says)], u64)]| {
            let first = first.iter().map(|(id, now)| (*id, Thread { now: *now, counted: Duration::ZERO }));
            let mut threads: BTreeMap<u32, Thread> = first.collect();
            for (i, (now, has_waited)) in looks.iter().enumerate() {
                let now = now.iter().copied().collect();
                assert_eq!(waited(millis(100), &mut threads, now), millis(*has_waited), "look {i}");
            }
        };
        // One that sleeps, and one that runs all the time.
        check(&[(1, says('S', 5, 7))], &[(&[(1, says('S', 5, 7))], 0), (&[(1, says('S', 5, 7))], 0)]);
        check(&[(1, says('R', 5, 7))], &[(&[(1, says('R', 105, 7))], 0), (&[(1, says('R', 203, 9))], 2)]);
        // Of two threads the one that has waited longer; one that is new, and one that has ended.
        let two = [(1, says('S', 5, 500)), (2, says('S', 5, 0))];
        check(
            &two,
            &[(&[(1, says('S', 5, 530)), (2, says('S', 5, 60))], 60), (&[(3, says('S', 1, 25))], 25)],
        );
        // A wait of 350 ms, which begins 10 ms after the first look: three more looks see it, and at its end the rest of it counts.
        let waits = says('R', 40, 10);
        let looks: &[(&[(u32, Says)], u64)] = &[
            (&[(1, waits)], 0),
            (&[(1, waits)], 100),
            (&[(1, waits)], 100),
            (&[(1, waits)], 100),
            (&[(1, says('R', 80, 360))], 50),
            (&[(1, says('R', 180, 360))], 0),
        ];
        check(&[(1, says('R', 30, 10))], looks);
        // One that slept at the last look, and has woken up and waits since then.
        let woken = says('R', 5, 7);
        let looks: &[(&[(u32, Says)], u64)] =
            &[(&[(1, woken)], 0), (&[(1, woken)], 100), (&[(1, says('S', 6, 180))], 73)];
        check(&[(1, says('S', 5, 7))], looks);
        check(&[], &[(&[], 0)]);
    }

    /// The processes of a test, which end with it.
    struct Crowd(Vec<Child>);

    impl Crowd {
        /// They get out of the way of everything else that runs here.
        fn of(count: usize, script: &str) -> Crowd {
            let start = |_| Command::new("nice").args(["-n", "19", "sh", "-c", script]).spawn().unwrap();
            Crowd((0..count).map(start).collect())
        }
    }

    impl Drop for Crowd {
        fn drop(&mut self) {
            self.0.iter_mut().for_each(|one| drop(one.kill()));
            self.0.iter_mut().for_each(|one| drop(one.wait()));
        }
    }

    /// spec 004 FR4, FR10: beside two busy programs for each processor, a busy program that is given a time has about as much on a processor, however long
    /// that takes by the clock; and one that sleeps is stopped too.
    #[test]
    fn a_limit_means_the_same_in_a_crowd() {
        // How long it takes by the clock until a program has had its time, and how long it ran of that.
        let until = |script: &str, limit: Duration| {
            let one = Crowd::of(1, script);
            let process = one.0[0].id();
            // Nobody sends anything.
            let (_send, receive_nothing) = std::sync::mpsc::channel::<()>();
            let started = Instant::now();
            let ended = receive(&receive_nothing, process, limit, || Ok::<_, ()>(()));
            assert_eq!(ended, Ok(Received::TooLate));
            (started.elapsed(), threads(process).values().map(|says| says.ran).max())
        };
        let limit = Duration::from_millis(500);
        let _crowd = Crowd::of(2 * all(), "while :; do :; done");
        let (time, ran) = until("while :; do :; done", limit);
        // Where the system says nothing, a limit is one of the clock.
        let Some(ran) = ran else { return };
        assert!(ran >= limit * 6 / 10, "it ran for {ran:?} of {time:?}");
        let (time, ran) = until("exec sleep 60", limit / 3);
        assert!(ran < Some(limit / 6), "it ran for {ran:?} of {time:?}");
    }

    /// spec 004 FR4: what a program sends in its time is taken, a program that has gone is known at once, and whoever waits can end that.
    #[test]
    fn what_comes_in_time_is_taken() {
        let long = Duration::from_secs(60);
        let one = Crowd::of(1, "exec sleep 60");
        let process = one.0[0].id();
        let (send, from) = std::sync::mpsc::channel();
        send.send(3).unwrap();
        assert_eq!(receive(&from, process, long, || Ok::<_, ()>(())), Ok(Received::It(3)));
        assert_eq!(receive(&from, process, long, || Err("too large")), Err("too large"));
        drop(send);
        assert_eq!(receive(&from, process, long, || Ok::<_, ()>(())), Ok(Received::Nobody));
    }
}
