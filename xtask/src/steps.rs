//! Checks made of other checks: each step runs even when one before it failed, and the end says how
//! long each took, how much memory its largest process had, and what failed.

use std::path::Path;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result};

use crate::cli::Verdict;
use crate::lake;
use crate::processes::{self, Largest, Took};

pub struct Steps {
    started: Instant,
    done: Vec<Step>,
    left_out: Vec<String>,
}

struct Step {
    name: String,
    time: Duration,
    largest: Option<Largest>,
    /// What all of its processes had together at the most, in MiB, and what it says that it takes.
    together: u64,
    says: Option<u64>,
    ended: Ended,
}

/// How a step ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ended {
    Passed,
    /// It found something wrong.
    Failed,
    CouldNotRun,
}

/// A step that a process of its own runs, beside others: a command that somebody can also run by hand.
pub struct Job {
    pub name: String,
    pub command: Command,
    /// The steps that have to pass before it starts, for it needs what they make. One that is not in the same run is not waited for.
    pub after: Vec<&'static str>,
    /// One that has to be over before it starts, however it ends: it keeps something that this one would have to make again.
    pub behind: Option<&'static str>,
    /// How many processors it can keep busy: more of them do not make it quicker.
    pub processors: usize,
    pub memory: Memory,
}

/// The memory of a step with all processes that it starts, in MiB.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Memory {
    /// It takes no more than this, by what was measured.
    Takes(u64),
    /// It starts as much as fits in what it is told, and is not quicker with more than this.
    Fills(u64),
}

impl Job {
    pub fn new(
        name: &str,
        command: Command,
        after: &[&'static str],
        processors: usize,
        memory: Memory,
    ) -> Job {
        Job { name: name.to_string(), command, after: after.to_vec(), behind: None, processors, memory }
    }

    /// The same behind another step.
    pub fn behind(self, step: &'static str) -> Job {
        Job { behind: Some(step), ..self }
    }
}

/// A job that is running.
struct Running {
    job: Job,
    has: Share,
    child: Child,
    started: Instant,
    largest: Option<Largest>,
    together: u64,
}

/// How many processors a step has, and how much memory is kept free for it.
#[derive(Clone, Copy, Debug, Default)]
pub struct Share {
    pub processors: usize,
    pub megabytes: u64,
}

impl Share {
    /// What a step begins with that finds so much free of all that there is; none when it has to wait for more.
    fn of(job: &Job, all: Share, free: Share) -> Option<Share> {
        let processors = job.processors.clamp(1, all.processors.max(1));
        let (most, least) = match job.memory {
            // One that takes more than there is runs alone.
            Memory::Takes(megabytes) => (megabytes.min(all.megabytes), megabytes.min(all.megabytes)),
            Memory::Fills(megabytes) => {
                let most = megabytes.min(all.megabytes);
                (most, most.div_ceil(ENOUGH as u64))
            }
        };
        let has_enough = free.processors >= processors.div_ceil(ENOUGH) && free.megabytes >= least;
        has_enough.then(|| Share {
            processors: processors.min(free.processors),
            megabytes: most.min(free.megabytes),
        })
    }
}

/// The least that a step begins with when it asks for more, as a part of what it asks for: with less it would take too long, and what is free is
/// kept until there is so much.
const ENOUGH: usize = 2;

/// What a step says that begins with this is something that it goes without.
const WITHOUT: &str = "without ";

/// How often somebody looks whether a job is over, and how often how much memory the running ones have.
const LOOK: Duration = Duration::from_millis(20);
const LOOK_AT_MEMORY: Duration = Duration::from_millis(200);

impl Steps {
    pub fn start() -> Steps {
        Steps { started: Instant::now(), done: Vec::new(), left_out: Vec::new() }
    }

    /// Run one step. One that cannot run fails the whole as well.
    pub fn step(&mut self, name: &str, run: impl FnOnce() -> Result<Verdict>) -> Ended {
        println!("== {name}");
        let started = Instant::now();
        let (result, largest) = processes::watch(run);
        let ended = match result {
            Ok(Verdict::Pass) => Ended::Passed,
            Ok(Verdict::Fail) => Ended::Failed,
            Err(why) => {
                println!("{name}: could not run: {why:#}");
                Ended::CouldNotRun
            }
        };
        let time = started.elapsed();
        self.done.push(Step { name: name.to_string(), time, largest, together: 0, says: None, ended });
        ended
    }

    /// Run jobs side by side on so many processors and in so much memory: each as soon as what it comes after has passed, and as there are both for it. It is told how
    /// many processors it has, and together they never have more than there are, so that each is about as quick as alone, and a limit on its time means what
    /// it says. One that fills its memory is told how much that is. What one writes is shown when it is over, in one piece, so that nobody has to take lines apart; while
    /// it runs, that is in a file of `logs`. One that cannot run, for whatever reason, is a step that could not, and the others go on.
    pub fn at_once(&mut self, jobs: Vec<Job>, all: Share, logs: &Path) -> Result<()> {
        std::fs::create_dir_all(logs).with_context(|| format!("creating {}", logs.display()))?;
        let names: Vec<String> = jobs.iter().map(|job| job.name.clone()).collect();
        let before = self.done.len();
        let mut waiting = jobs;
        for job in &mut waiting {
            job.after.retain(|name| names.iter().any(|own| own == name));
            job.behind = job.behind.filter(|name| names.iter().any(|own| own == name));
        }
        let mut running: Vec<Running> = Vec::new();
        let mut looked_at = Instant::now();
        while !waiting.is_empty() || !running.is_empty() {
            let over = self.done.len();
            let mut left = Vec::new();
            // Whoever waits for more than is free keeps what is free from those behind it.
            let mut free = Share {
                processors: all
                    .processors
                    .max(1)
                    .saturating_sub(running.iter().map(|one| one.has.processors).sum()),
                megabytes: all.megabytes.saturating_sub(running.iter().map(|one| one.has.megabytes).sum()),
            };
            for job in std::mem::take(&mut waiting) {
                let ended = |name: &&str| {
                    self.done[before..].iter().find(|step| step.name == *name).map(|step| step.ended)
                };
                let is_wrong = |need: &&&str| ended(need).is_some_and(|ended| ended != Ended::Passed);
                if let Some(need) = job.after.iter().find(is_wrong) {
                    let why = format!("it needs what `{need}` makes");
                    self.could_not_run(job.name, &why);
                    continue;
                }
                if job.after.iter().chain(&job.behind).any(|need| ended(need).is_none()) {
                    left.push(job);
                    continue;
                }
                let Some(has) = Share::of(&job, all, free) else {
                    free = Share::default();
                    left.push(job);
                    continue;
                };
                let name = job.name.clone();
                match started(job, has, logs) {
                    Ok(one) => running.push(one),
                    Err(why) => self.could_not_run(name, &format!("{why:#}")),
                }
                free.processors -= has.processors;
                free.megabytes -= has.megabytes;
            }
            waiting = left;
            if running.is_empty() && !waiting.is_empty() && self.done.len() == over {
                let all = names_of(&waiting);
                for job in std::mem::take(&mut waiting) {
                    self.could_not_run(job.name, &format!("these wait for each other: {all}"));
                }
            }
            std::thread::sleep(LOOK);
            if looked_at.elapsed() >= LOOK_AT_MEMORY {
                let pids: Vec<u32> = running.iter().map(|one| one.child.id()).collect();
                for (one, Took { largest, together }) in running.iter_mut().zip(processes::taken_below(&pids))
                {
                    let both = [one.largest.take(), largest].into_iter().flatten();
                    one.largest = both.max_by_key(|own| own.megabytes);
                    one.together = one.together.max(together);
                }
                looked_at = Instant::now();
            }
            for mut one in std::mem::take(&mut running) {
                match one.child.try_wait() {
                    Ok(None) => running.push(one),
                    Ok(Some(status)) => self.is_over(one, status, logs),
                    Err(why) => {
                        self.could_not_run(one.job.name, &format!("nobody knows how it ended: {why}"))
                    }
                }
            }
        }
        // As they were asked for, so that two runs can be compared line by line.
        self.done[before..].sort_by_key(|step| names.iter().position(|name| *name == step.name));
        Ok(())
    }

    fn could_not_run(&mut self, name: String, why: &str) {
        println!("== {name}\n{name}: could not run: {why}");
        self.done.push(Step {
            name,
            time: Duration::ZERO,
            largest: None,
            together: 0,
            says: None,
            ended: Ended::CouldNotRun,
        });
    }

    /// Show what a job wrote, and how it ended: 0 for all is well, 1 for something wrong, and anything else for one that could not run.
    fn is_over(&mut self, one: Running, status: ExitStatus, logs: &Path) {
        let Running { job, has, started, largest, together, .. } = one;
        println!("== {}", job.name);
        let said = std::fs::read(log(logs, &job.name)).unwrap_or_default();
        let said = String::from_utf8_lossy(&said);
        print!("{said}");
        let ended = match status.code() {
            Some(0) => Ended::Passed,
            Some(1) => Ended::Failed,
            _ => {
                println!("{}: could not run: {}", job.name, processes::ended(status));
                Ended::CouldNotRun
            }
        };
        self.left_out.extend(said.lines().filter(|line| line.starts_with(WITHOUT)).map(str::to_string));
        let says = Some(has.megabytes);
        self.done.push(Step { name: job.name, time: started.elapsed(), largest, together, says, ended });
    }

    /// Go without a step, and say why, now and at the end: it is no failure, and nobody should take it for a pass.
    pub fn go_without(&mut self, why: String) {
        println!("== {why}");
        self.left_out.push(why);
    }

    /// Say how it went: whether every step passed, and whether that took longer than it may. One that is only slow is no reason to hold back what
    /// it checked; whoever owns the check makes it faster (spec 002 FR10, spec 007 DEC-7).
    pub fn finish(self, what: &str, limit: Option<Duration>) -> Verdict {
        let total = self.started.elapsed();
        println!("== {what}");
        for step in &self.done {
            let largest = step.largest.as_ref().map_or(String::new(), Largest::to_string);
            let verdict = if step.ended == Ended::Passed { "ok    " } else { "FAILED" };
            let together = if step.together == 0 { String::new() } else { format!("{} MB", step.together) };
            println!(
                "{verdict} {:>6.1} s  {:<32} {together:>10}  {largest}",
                step.time.as_secs_f64(),
                step.name
            );
        }
        for step in self.done.iter().filter(|step| step.says.is_some_and(|says| step.together > says)) {
            println!(
                "{} took {} MB, and {} MB were kept free for it: what a step takes is said in xtask/src/gates.rs",
                step.name,
                step.together,
                step.says.unwrap_or_default()
            );
        }
        for why in &self.left_out {
            println!("{why}");
        }
        let in_time = limit.is_none_or(|limit| total <= limit);
        let good = self.done.iter().all(|s| s.ended == Ended::Passed);
        println!(
            "{what}: {} in {:.1} s{}",
            if good { "passed" } else { "FAILED" },
            total.as_secs_f64(),
            match limit {
                Some(limit) if !in_time =>
                    format!(", PAST THE LIMIT of {} s, which is to be repaired first", limit.as_secs()),
                Some(limit) => format!(" (limit {} s)", limit.as_secs()),
                None => String::new(),
            }
        );
        Verdict::pass_if(good)
    }
}

fn names_of(jobs: &[Job]) -> String {
    jobs.iter().map(|job| job.name.as_str()).collect::<Vec<_>>().join(", ")
}

/// Where a job writes while it runs.
fn log(logs: &Path, name: &str) -> std::path::PathBuf {
    logs.join(format!("{}.txt", name.replace(|c: char| !c.is_ascii_alphanumeric(), "-")))
}

fn started(mut job: Job, has: Share, logs: &Path) -> Result<Running> {
    let output = std::fs::File::create(log(logs, &job.name))
        .with_context(|| format!("writing in {}", logs.display()))?;
    job.command.stdin(Stdio::null()).stdout(output.try_clone()?).stderr(output);
    // Whoever starts threads or programs goes by one of these: our own tools and what they start, cargo with its compilers, and Lean.
    for name in [processors::SHARE, "CARGO_BUILD_JOBS", "RUST_TEST_THREADS", lake::THREADS] {
        job.command.env(name, has.processors.to_string());
    }
    if let Memory::Fills(_) = job.memory {
        job.command.env(processes::MEMORY, has.megabytes.to_string());
    }
    let child = job.command.spawn().with_context(|| format!("starting {}", job.name))?;
    Ok(Running { job, has, child, started: Instant::now(), largest: None, together: 0 })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 007 FR1, spec 002 FR10, spec 003 FR6: a check with a step that failed or could not run fails, whatever its time, and the steps after it still run; one
    /// whose steps have all passed passes, also past its limit.
    #[test]
    fn steps_fail_late_and_together() {
        let run = |verdicts: Vec<Result<Verdict>>, limit: Option<Duration>| {
            let mut steps = Steps::start();
            let count = verdicts.len();
            for verdict in verdicts {
                steps.step("step", || verdict);
            }
            assert_eq!(steps.done.len(), count);
            steps.finish("check", limit)
        };
        let minute = Some(Duration::from_secs(60));
        assert_eq!(run(vec![Ok(Verdict::Pass), Ok(Verdict::Pass)], minute), Verdict::Pass);
        assert_eq!(run(vec![Ok(Verdict::Fail), Ok(Verdict::Pass)], minute), Verdict::Fail);
        assert_eq!(run(vec![Err(anyhow::anyhow!("no")), Ok(Verdict::Pass)], minute), Verdict::Fail);
        assert_eq!(run(vec![Ok(Verdict::Pass)], Some(Duration::ZERO)), Verdict::Pass);
        assert_eq!(run(vec![Ok(Verdict::Fail)], Some(Duration::ZERO)), Verdict::Fail);
        assert_eq!(run(vec![Ok(Verdict::Pass)], None), Verdict::Pass);
    }

    /// spec 004 FR10, spec 002 FR10, FR13: steps that are processes run side by side, but for one that needs what another one makes; each says how it ended, and
    /// one whose need has failed is not run and no pass. What a step goes without stands at the end again.
    #[test]
    fn steps_run_side_by_side() {
        let place = std::env::temp_dir().join(format!("lean-web-steps-{}", std::process::id()));
        std::fs::create_dir_all(&place).unwrap();
        // Each writes when it starts and when it ends.
        let job = |name: &str, script: &str, after: &[&'static str]| {
            let mut command = Command::new("sh");
            let script = format!("echo +{name} >> order; ({script}); e=$?; echo -{name} >> order; exit $e");
            command.args(["-c", &script]).current_dir(&place);
            Job::new(name, command, after, 1, Memory::Takes(1))
        };
        // Two that wait for each other's word end only when both run.
        let meet = |own: &str, other: &str| {
            format!(
                "touch {own}; n=0; while [ ! -e {other} ]; do sleep 0.01; n=$((n+1)); [ $n -lt 9000 ] || exit 7; done"
            )
        };
        let run = |jobs: Vec<Job>, processors: usize| {
            let _ = std::fs::remove_file(place.join("order"));
            let mut steps = Steps::start();
            let done = steps.at_once(jobs, Share { processors, megabytes: 1000 }, &place.join("logs"));
            let ended: Vec<(String, Ended)> =
                steps.done.iter().map(|step| (step.name.clone(), step.ended)).collect();
            let order = std::fs::read_to_string(place.join("order")).unwrap_or_default();
            (done, ended, order.lines().map(str::to_string).collect::<Vec<_>>(), steps.left_out)
        };
        let (done, ended, order, left_out) = run(
            vec![
                job("d", "exit 2", &["a"]),
                job("a", &meet("x", "y"), &[]),
                job("b", &meet("y", "x"), &["never asked for"]),
                job("c", "echo well; echo without a text; exit 1", &["a", "b"]),
                job("e", "true", &["b", "c"]),
            ],
            9,
        );
        assert!(done.is_ok());
        let of = |name: &str, ended: Ended| (name.to_string(), ended);
        let expected = [
            of("d", Ended::CouldNotRun),
            of("a", Ended::Passed),
            of("b", Ended::Passed),
            of("c", Ended::Failed),
            of("e", Ended::CouldNotRun),
        ];
        assert_eq!(ended, expected);
        assert_eq!(left_out, ["without a text"]);
        let at = |line: &str| order.iter().position(|own| own == line);
        assert!(at("+c") > at("-a") && at("+c") > at("-b") && at("+d") > at("-a"), "{order:?}");
        assert_eq!(at("+e"), None);
        // With one processor one at a time, in the order that they have.
        let (_, _, order, _) = run(vec![job("a", "sleep 0.05", &[]), job("b", "true", &[])], 1);
        assert_eq!(order, ["+a", "-a", "+b", "-b"]);
        // Whatever keeps one from running is said, and none of the others waits for it: a need that was not run itself, a program that is not
        // there, and two that wait for each other.
        let nobody = Job::new("d", Command::new(place.join("nobody")), &[], 1, Memory::Takes(1));
        let all = vec![
            job("a", "true", &["b"]),
            job("b", "true", &["c"]),
            job("c", "exit 1", &[]),
            nobody,
            job("e", "true", &[]),
        ];
        let (_, ended, ..) = run(all, 9);
        let not = Ended::CouldNotRun;
        let expected =
            [of("a", not), of("b", not), of("c", Ended::Failed), of("d", not), of("e", Ended::Passed)];
        assert_eq!(ended, expected);
        let (_, ended, ..) =
            run(vec![job("a", "true", &["b"]), job("b", "true", &["a"]), job("c", "true", &[])], 9);
        assert_eq!(ended, [of("a", not), of("b", not), of("c", Ended::Passed)]);
        // What only has to be over before another starts may fail, and is not waited for where it is not asked for.
        let (_, ended, order, _) = run(
            vec![
                job("a", "true", &[]).behind("b"),
                job("b", "sleep 0.05; exit 1", &[]),
                job("c", "true", &[]).behind("z"),
            ],
            9,
        );
        assert_eq!(ended, [of("a", Ended::Passed), of("b", Ended::Failed), of("c", Ended::Passed)]);
        let at = |line: &str| order.iter().position(|own| own == line);
        assert!(at("+a") > at("-b") && at("+c") < at("-b"), "{order:?}");
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// spec 004 FR10: together the steps that run never have more processors than there are, each is told how many it has, and no more than it can
    /// use; one that begins with less has at least half of that; and one that waits for many is not kept waiting by small ones behind it.
    #[test]
    fn steps_share_the_processors() {
        let place = std::env::temp_dir().join(format!("lean-web-shares-{}", std::process::id()));
        std::fs::create_dir_all(&place).unwrap();
        let job = |name: &str, time: &str, processors: usize| {
            let mut command = Command::new("sh");
            let own = "$LEAN_WEB_PROCESSORS $CARGO_BUILD_JOBS $RUST_TEST_THREADS $LEAN_NUM_THREADS";
            let script =
                format!("echo \"+ {name} {own}\" >> order; sleep {time}; echo \"- {name} {own}\" >> order");
            command.args(["-c", &script]).current_dir(&place);
            Job::new(name, command, &[], processors, Memory::Takes(1))
        };
        let mut jobs = vec![job("first", "0.3", 5), job("most", "0.1", 9), job("all", "0.1", usize::MAX)];
        jobs.extend((0..9).map(|i| job(&format!("small{i}"), "0.05", 1 + i % 4)));
        let wants: Vec<(String, usize)> =
            jobs.iter().map(|job| (job.name.clone(), job.processors.min(10))).collect();
        let mut steps = Steps::start();
        steps.at_once(jobs, Share { processors: 10, megabytes: 1000 }, &place.join("logs")).unwrap();
        assert!(steps.done.iter().all(|step| step.ended == Ended::Passed) && steps.done.len() == 12);
        let order = std::fs::read_to_string(place.join("order")).unwrap();
        std::fs::remove_dir_all(&place).unwrap();
        let mut running = 0;
        let mut started = Vec::new();
        for line in order.lines() {
            let [what, name, has @ ..] = &line.split(' ').collect::<Vec<_>>()[..] else { panic!("{line}") };
            let count: usize = has[0].parse().unwrap();
            assert!(has.iter().all(|other| other == &has[0]) && has.len() == 4, "{line}");
            let wants = wants.iter().find(|(own, _)| own == name).unwrap().1;
            assert!((wants.div_ceil(2)..=wants).contains(&count), "{line}, of {wants}");
            match *what {
                "+" => (running += count, started.push(name.to_string())).0,
                _ => running -= count,
            }
            assert!(running <= 10, "{running} at `{line}`:\n{order}");
        }
        // The three large ones do not wait for the small ones that stand behind them.
        assert!(started[..3].iter().all(|name| !name.starts_with("small")), "{order}");
    }

    /// spec 003 FR6, spec 004 FR10: together the steps that run never have more memory than there is. One that fills what it gets is told how much that is, and begins with
    /// half of what it asks for at the least; one that takes more than there is runs alone.
    #[test]
    fn steps_share_the_memory() {
        let place = std::env::temp_dir().join(format!("lean-web-memory-{}", std::process::id()));
        std::fs::create_dir_all(&place).unwrap();
        let job = |name: &str, memory: Memory| {
            let mut command = Command::new("sh");
            let own = match memory {
                Memory::Takes(megabytes) => megabytes.to_string(),
                Memory::Fills(_) => "$LEAN_WEB_MEMORY".to_string(),
            };
            let script =
                format!("echo \"+ {name} {own}\" >> order; sleep 0.1; echo \"- {name} {own}\" >> order");
            command.args(["-c", &script]).current_dir(&place);
            Job::new(name, command, &[], 1, memory)
        };
        let jobs = vec![
            job("a", Memory::Takes(300)),
            job("fills", Memory::Fills(900)),
            job("b", Memory::Takes(400)),
            job("more", Memory::Takes(5000)),
            job("c", Memory::Takes(600)),
        ];
        let mut steps = Steps::start();
        steps.at_once(jobs, Share { processors: 9, megabytes: 1000 }, &place.join("logs")).unwrap();
        assert!(steps.done.iter().all(|step| step.ended == Ended::Passed) && steps.done.len() == 5);
        let order = std::fs::read_to_string(place.join("order")).unwrap();
        std::fs::remove_dir_all(&place).unwrap();
        let mut running: Vec<(&str, u64)> = Vec::new();
        for line in order.lines() {
            let [what, name, has] = line.split(' ').collect::<Vec<_>>()[..] else { panic!("{line}") };
            if what == "+" {
                running.push((name, has.parse().unwrap()))
            } else {
                running.retain(|own| own.0 != name)
            }
            let taken: u64 = running.iter().map(|own| own.1).sum();
            assert!(taken <= 1000 || running.len() == 1, "{running:?}\n{order}");
        }
        // It had what the first one left.
        assert!(order.contains("+ fills 700\n"), "{order}");
        let of = |memory, free| {
            let all = Share { processors: 9, megabytes: 1000 };
            Share::of(&job("x", memory), all, Share { megabytes: free, ..all }).map(|own| own.megabytes)
        };
        assert_eq!([449, 450, 950].map(|free| of(Memory::Fills(900), free)), [None, Some(450), Some(900)]);
        assert_eq!([299, 300].map(|free| of(Memory::Takes(300), free)), [None, Some(300)]);
        assert_eq!([999, 1000].map(|free| of(Memory::Takes(5000), free)), [None, Some(1000)]);
    }

    /// spec 003 FR7, spec 002 FR13: what a check goes without does not fail it, and is not one of its steps.
    #[test]
    fn what_is_left_out_is_no_step() {
        let mut steps = Steps::start();
        steps.go_without("without a/b: x 1 is not fetched".to_string());
        assert_eq!((steps.done.len(), steps.left_out.len()), (0, 1));
        assert_eq!(steps.finish("check", None), Verdict::Pass);
    }
}
