//! The programs this one starts, as the system sees them: how much memory they take, and how they end.
//! Memory is read from `/proc`; where there is none, nothing is said about it.

use std::collections::{BTreeMap, VecDeque};
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, ensure};
use processors::Had;

/// How a program ended, in words. When memory runs out, the system stops a program with signal 9.
pub fn ended(status: ExitStatus) -> String {
    // A program that waits for another says its signal as 128 and the signal.
    let signal = std::os::unix::process::ExitStatusExt::signal(&status);
    match signal.or(status.code().filter(|code| *code > 128).map(|code| code - 128)) {
        Some(9) => "killed by signal 9 (out of memory?)".to_string(),
        Some(signal) => format!("killed by signal {signal}"),
        None => status.to_string(),
    }
}

/// Give a program its input, and return what it prints.
pub fn answer(program: &mut Command, input: &str) -> Result<String> {
    let mut child = program.stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().context("starting it")?;
    child.stdin.take().context("no standard input")?.write_all(input.as_bytes())?;
    let out = child.wait_with_output()?;
    ensure!(out.status.success(), "{}", ended(out.status));
    String::from_utf8(out.stdout).context("what it prints is not UTF-8")
}

/// What a program wrote, and how it ended when that was no success.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Said {
    pub said: String,
    pub how: Result<(), String>,
}

/// Run a program that gets no input, for no longer than this, without what it waits for a processor. What it writes goes to a file.
pub fn within(program: &mut Command, log: &Path, most: Duration) -> Result<Said> {
    let output = fs::File::create(log).with_context(|| format!("creating {}", log.display()))?;
    program.stdin(Stdio::null()).stdout(output.try_clone()?).stderr(output);
    let mut child = program.spawn().context("starting it")?;
    let mut had = Had::of(child.id());
    let how = loop {
        if let Some(status) = child.try_wait()? {
            break if status.success() { Ok(()) } else { Err(ended(status)) };
        }
        if had.until_now() > most {
            child.kill()?;
            child.wait()?;
            break Err(format!("stopped after {} seconds", most.as_secs()));
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    let said = fs::read(log).with_context(|| format!("reading {}", log.display()))?;
    Ok(Said { said: String::from_utf8_lossy(&said).into_owned(), how })
}

/// A process and the most resident memory it has had, in MiB.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Largest {
    /// The program, and the module or crate it works on when its command line names one.
    pub name: String,
    pub megabytes: u64,
}

impl std::fmt::Display for Largest {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} MB in {}", self.megabytes, self.name)
    }
}

/// A running process as it is now.
fn largest(pid: u32) -> Option<Largest> {
    let status = fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let program = status.lines().find_map(|line| line.strip_prefix("Name:"))?.trim();
    let arguments = fs::read(format!("/proc/{pid}/cmdline")).unwrap_or_default();
    let name = match subject(&String::from_utf8_lossy(&arguments)) {
        Some(subject) => format!("{program} ({subject})"),
        None => program.to_string(),
    };
    Some(Largest { name, megabytes: peak(&status)? })
}

/// The memory that new programs may take, in MiB, for a machine that does not say it itself.
const MEMORY_VARIABLE: &str = "LEAN_WEB_MEMORY";

/// The memory that new programs can have, in MiB: what the machine has free, but in a container no more than this
/// may still take, and no more than `LEAN_WEB_MEMORY` says.
pub fn free_memory() -> Option<u64> {
    let free = || -> Option<u64> {
        let memory = fs::read_to_string("/proc/meminfo").ok()?;
        let line = memory.lines().find_map(|line| line.strip_prefix("MemAvailable:"))?;
        Some(line.trim().strip_suffix(" kB")?.trim().parse::<u64>().ok()? / 1024)
    };
    let said = || std::env::var(MEMORY_VARIABLE).ok()?.trim().parse().ok();
    [free(), left_in_groups(Path::new("/sys/fs/cgroup")), said()].into_iter().flatten().min()
}

/// As many programs that take this much memory, in MiB, as there are processors and memory for.
pub fn jobs(megabytes: u64) -> u64 {
    let processors = processors::share() as u64;
    fitting(processors, free_memory(), megabytes)
}

fn fitting(processors: u64, free: Option<u64>, megabytes: u64) -> u64 {
    free.map_or(processors, |free| processors.min(free / megabytes)).max(1)
}

/// What the control group of this process and those around it leave, in MiB; nothing when none has a limit.
fn left_in_groups(root: &Path) -> Option<u64> {
    let groups = fs::read_to_string("/proc/self/cgroup").ok()?;
    let own = groups.lines().find_map(|line| line.strip_prefix("0::/"))?;
    let read = |group: &Path, file: &str| fs::read_to_string(root.join(group).join(file)).ok();
    let left = |group: &Path| {
        left_in_group(
            &read(group, "memory.max")?,
            &read(group, "memory.current")?,
            &read(group, "memory.stat")?,
        )
    };
    Path::new(own).ancestors().filter_map(left).min()
}

/// What a control group with this limit leaves, in MiB. Files that nothing uses any more make room.
fn left_in_group(limit: &str, used: &str, statistics: &str) -> Option<u64> {
    let limit: u64 = limit.trim().parse().ok()?;
    let used: u64 = used.trim().parse().ok()?;
    let files = statistics.lines().find_map(|line| line.strip_prefix("inactive_file ")?.parse().ok());
    Some(limit.saturating_sub(used.saturating_sub(files.unwrap_or(0))) >> 20)
}

/// The peak of the resident memory in a `/proc/<pid>/status`, in MiB.
fn peak(status: &str) -> Option<u64> {
    let line = status.lines().find_map(|line| line.strip_prefix("VmHWM:"))?;
    Some(line.trim().strip_suffix(" kB")?.trim().parse::<u64>().ok()? / 1024)
}

/// The module that `lean` or `leanchecker` works on, or the crate that `rustc` does, by the arguments of
/// the process, each with a zero byte after it.
fn subject(arguments: &str) -> Option<String> {
    let arguments: Vec<&str> = arguments.split_terminator('\0').collect();
    let (program, rest) = arguments.split_first()?;
    match program.rsplit('/').next()? {
        "lean" => {
            let file = rest.iter().find_map(|argument| argument.strip_suffix(".lean"))?;
            let inside = file.rsplit_once("/lean/").map_or(file, |(_, inside)| inside);
            Some(inside.strip_prefix("lean/").unwrap_or(inside).replace('/', "."))
        }
        "leanchecker" => rest.iter().find(|argument| !argument.starts_with('-')).map(|m| m.to_string()),
        "rustc" => {
            let at = rest.iter().position(|argument| *argument == "--crate-name")?;
            rest.get(at + 1).map(|name| name.to_string())
        }
        _ => None,
    }
}

/// The processes below one.
fn below(pid: u32) -> Vec<u32> {
    below_in(&who_started_which(), pid)
}

/// The processes that each one has started: not every kernel lists a process's children.
fn who_started_which() -> BTreeMap<u32, Vec<u32>> {
    let mut started: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for entry in fs::read_dir("/proc").into_iter().flatten().flatten() {
        let Some(pid) = entry.file_name().to_str().and_then(|name| name.parse().ok()) else { continue };
        // `<pid> (<name>) <state> <parent> …`: the name can have spaces and parentheses.
        let stat = fs::read_to_string(entry.path().join("stat")).unwrap_or_default();
        let after = stat.rsplit_once(") ").map_or("", |(_, after)| after);
        if let Some(parent) = after.split(' ').nth(1).and_then(|parent| parent.parse().ok()) {
            started.entry(parent).or_default().push(pid);
        }
    }
    started
}

fn below_in(started: &BTreeMap<u32, Vec<u32>>, pid: u32) -> Vec<u32> {
    let mut found = Vec::new();
    let mut open = vec![pid];
    while let Some(pid) = open.pop() {
        let children = started.get(&pid).into_iter().flatten();
        open.extend(children.clone());
        found.extend(children);
    }
    found
}

/// The largest process below each of these now, themselves included.
pub fn largest_below(pids: &[u32]) -> Vec<Option<Largest>> {
    let started = who_started_which();
    let of = |pid: &u32| {
        let all = below_in(&started, *pid).into_iter().chain([*pid]);
        all.filter_map(largest).max_by_key(|own| own.megabytes)
    };
    pids.iter().map(of).collect()
}

/// Do something, and find the largest process it starts, however far below this one.
pub fn watch<T>(work: impl FnOnce() -> T) -> (T, Option<Largest>) {
    /// Says that the work is over, also when it panics.
    struct Over<'a>(&'a AtomicBool);
    impl Drop for Over<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Relaxed);
        }
    }
    let over = AtomicBool::new(false);
    std::thread::scope(|scope| {
        let watcher = scope.spawn(|| {
            // A process that was just started is a copy of this one until its program is loaded.
            let this = largest(std::process::id()).map(|this| this.name);
            let mut most: Option<Largest> = None;
            while !over.load(Ordering::Relaxed) {
                for found in below(std::process::id()).into_iter().filter_map(largest) {
                    let is_larger = most.as_ref().is_none_or(|most| most.megabytes < found.megabytes);
                    if is_larger && this.as_ref() != Some(&found.name) {
                        most = Some(found);
                    }
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            most
        });
        let done = {
            let _over = Over(&over);
            work()
        };
        (done, watcher.join().expect("the watcher only reads"))
    })
}

/// How the process of one job ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ended {
    pub job: String,
    /// What it wrote, or how it failed.
    pub result: Result<String, String>,
    /// The peak of its resident memory.
    pub megabytes: Option<u64>,
}

struct Running {
    job: String,
    child: Child,
    log: PathBuf,
    megabytes: Option<u64>,
    started: Instant,
}

/// How long each job took the last time, in milliseconds, beside what they wrote.
const TIMES: &str = "times.json";

/// The jobs in the order in which they are done soonest: the one that took longest the last time comes first, or it would go on alone at the end. One
/// that nobody knows comes before those. What is remembered is only for this, so whatever it says, every job runs.
fn longest_first(jobs: Vec<String>, times: &BTreeMap<String, u64>) -> VecDeque<String> {
    let mut jobs = jobs;
    jobs.sort_by_key(|job| std::cmp::Reverse(times.get(job).copied().unwrap_or(u64::MAX)));
    jobs.into()
}

/// Run a process for each job, `most` at once. Each runs once: one that is killed has failed. What a
/// process writes goes to a file in `logs`.
pub fn each(
    jobs: Vec<String>,
    most: usize,
    logs: &Path,
    command: impl Fn(&str) -> Command,
) -> Result<Vec<Ended>> {
    fs::create_dir_all(logs).with_context(|| format!("creating {}", logs.display()))?;
    let times = logs.join(TIMES);
    let known = fs::read_to_string(&times).ok();
    let mut known: BTreeMap<String, u64> =
        known.and_then(|text| serde_json::from_str(&text).ok()).unwrap_or_default();
    let mut waiting = longest_first(jobs, &known);
    let mut running: Vec<Running> = Vec::new();
    let mut done = Vec::new();
    loop {
        while running.len() < most.max(1)
            && let Some(job) = waiting.pop_front()
        {
            let log = logs.join(format!("{job}.txt"));
            let output = fs::File::create(&log).with_context(|| format!("creating {}", log.display()))?;
            let mut command = command(&job);
            command.stdin(Stdio::null()).stdout(output.try_clone()?).stderr(output);
            let child = command.spawn().with_context(|| format!("starting a process for {job}"))?;
            running.push(Running { job, child, log, megabytes: None, started: Instant::now() });
        }
        if running.is_empty() {
            // Nobody needs it, so it is no failure when it cannot be written.
            let _ = serde_json::to_string(&known).map(|text| fs::write(&times, text));
            return Ok(done);
        }
        std::thread::sleep(Duration::from_millis(5));
        for mut one in std::mem::take(&mut running) {
            let Some(status) = one.child.try_wait()? else {
                one.megabytes = largest(one.child.id()).map(|l| l.megabytes).max(one.megabytes);
                running.push(one);
                continue;
            };
            let text = fs::read(&one.log).with_context(|| format!("reading {}", one.log.display()))?;
            let text = String::from_utf8_lossy(&text).into_owned();
            let result = match status.success() {
                true => Ok(text),
                false => Err(format!("{}\n{}", ended(status), text.trim()).trim().to_string()),
            };
            known.insert(one.job.clone(), one.started.elapsed().as_millis().try_into().unwrap_or(u64::MAX));
            done.push(Ended { job: one.job, result, megabytes: one.megabytes });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR6, spec 004 FR10: in a container, the memory is what its limit leaves, and not what the whole machine has.
    #[test]
    fn a_container_has_its_own_memory() {
        let mib = |n: u64| format!("{}\n", n << 20);
        let files = format!("anon 5\ninactive_file {}\nactive_file 9\n", 1 << 30);
        assert_eq!(left_in_group(&mib(4096), &mib(3072), ""), Some(1024));
        assert_eq!(left_in_group(&mib(4096), &mib(3072), &files), Some(2048));
        assert_eq!(left_in_group(&mib(4096), &mib(5000), ""), Some(0));
        assert_eq!(left_in_group("max\n", &mib(5000), ""), None);
        assert_eq!(fitting(160, Some(100 << 10), 2048), 50);
        assert_eq!([Some(6 << 10), Some(0), None].map(|free| fitting(4, free, 1024)), [4, 1, 4]);
    }

    /// spec 002 FR10: the jobs that took longest the last time come first, and before them those that nobody knows; every job runs once, whatever is
    /// remembered.
    #[test]
    fn the_longest_jobs_go_first() {
        let names = |names: &[&str]| names.iter().map(ToString::to_string).collect::<Vec<_>>();
        let times = [("a", 5), ("b", 90), ("gone", 70), ("c", 30)];
        let times: BTreeMap<String, u64> = times.map(|(name, time)| (name.to_string(), time)).into();
        assert_eq!(longest_first(names(&["a", "b", "new", "c"]), &times), names(&["new", "b", "c", "a"]));
        let logs = std::env::temp_dir().join(format!("lean-web-times-{}", std::process::id()));
        let run = || {
            let command = |job: &str| {
                let mut command = Command::new("sh");
                command.args(["-c", if job == "slow" { "sleep 0.2" } else { "true" }]);
                command
            };
            let done = each(names(&["quick", "slow", "other"]), 1, &logs, command).unwrap();
            done.into_iter().map(|own| own.job).collect::<Vec<_>>()
        };
        assert_eq!(run(), ["quick", "slow", "other"]);
        assert_eq!(run()[0], "slow");
        // What cannot be read says nothing.
        fs::write(logs.join(TIMES), "{\"slow\":").unwrap();
        assert_eq!(run(), ["quick", "slow", "other"]);
        fs::remove_dir_all(&logs).unwrap();
    }

    /// spec 005 FR3, spec 002 FR13: each job has an end of its own: what it wrote, how it failed, or that
    /// it was killed; no job runs twice, and no more at once than asked.
    #[test]
    fn each_job_has_its_own_end() {
        let logs = std::env::temp_dir().join(format!("lean-web-processes-{}", std::process::id()));
        // A directory per running job: with two at once there is never a third.
        let script = "echo $1 >> runs; mkdir one 2>/dev/null && mine=one || { mkdir two && mine=two; }; \
            sleep 0.05; rmdir $mine; \
            case $1 in bad) echo no; exit 3;; dead) echo half; kill -9 $$;; esac; echo yes";
        let command = |job: &str| {
            let mut command = Command::new("sh");
            command.args(["-c", script, "sh", job]).current_dir(&logs);
            command
        };
        let jobs = ["bad", "dead", "good", "last"].map(str::to_string).to_vec();
        let mut done = each(jobs, 2, &logs, command).unwrap();
        let runs = fs::read_to_string(logs.join("runs")).unwrap();
        fs::remove_dir_all(&logs).unwrap();
        done.sort_by(|a, b| a.job.cmp(&b.job));
        let ends: Vec<Result<&str, &str>> =
            done.iter().map(|end| end.result.as_deref().map_err(String::as_str)).collect();
        let killed = "killed by signal 9 (out of memory?)\nhalf";
        assert_eq!(ends, [Err("exit status: 3\nno"), Err(killed), Ok("yes\n"), Ok("yes\n")]);
        assert_eq!(runs.lines().count(), 4, "{runs}");
    }

    /// spec 002 FR10: the processes below one are found, however far below.
    #[test]
    fn processes_below_are_found() {
        if !Path::new("/proc/self/stat").exists() {
            return;
        }
        let mut child = Command::new("sh").args(["-c", "sh -c 'sleep 30; :' ; :"]).spawn().unwrap();
        let mut names = Vec::new();
        // A minute is enough also when everything else is busy.
        for _ in 0..3000 {
            let found = below(child.id());
            names = found.iter().filter_map(|pid| largest(*pid)).map(|l| l.name).collect();
            if names.iter().any(|name| name == "sleep") {
                for pid in found {
                    let _ = Command::new("kill").arg(pid.to_string()).status();
                }
                break;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        let _ = child.kill();
        child.wait().unwrap();
        assert_eq!(names, ["sh", "sleep"]);
        assert_eq!(watch(|| 1).0, 1);
    }

    /// spec 002 FR10: the line about a process says how much it took, and which module or crate it was on.
    #[test]
    fn the_module_of_a_process_is_named() {
        for (arguments, expected) in [
            ("/t/bin/lean\0/w/lean/Ecma/Machine/Step.lean\0-o\0/w/x.olean\0", Some("Ecma.Machine.Step")),
            ("lean\0lean/Ecma/Laws.lean\0", Some("Ecma.Laws")),
            ("/t/bin/leanchecker\0--verbose\0Ecma.Laws\0", Some("Ecma.Laws")),
            ("rustc\0--crate-name\0xtask\0src/main.rs\0", Some("xtask")),
            ("lake\0build\0", None),
            ("", None),
        ] {
            assert_eq!(subject(arguments).as_deref(), expected, "{arguments:?}");
        }
        assert_eq!(peak("Name:\tlean\nVmHWM:\t  2097152 kB\nVmRSS:\t 1024 kB\n"), Some(2048));
        assert_eq!(peak("Name:\tkthreadd\n"), None);
    }

    /// spec 002 FR13: a kill is called one, also when it is told by the program that started the killed one.
    #[test]
    fn a_kill_is_called_one() {
        let end = |script: &str| ended(Command::new("sh").args(["-c", script]).status().unwrap());
        assert_eq!(end("kill -9 $$"), "killed by signal 9 (out of memory?)");
        assert_eq!(end("sh -c 'kill -9 $$'; exit $?"), "killed by signal 9 (out of memory?)");
        assert_eq!(end("kill -15 $$"), "killed by signal 15");
        assert_eq!(end("exit 2"), "exit status: 2");
    }
}
