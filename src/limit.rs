//! The OS limits apply before the child reads source, decodes bytecode,
//! or initializes the VM. The parent never runs the guest.
use std::ffi::OsString;
use std::process::ExitCode;

#[cold]
pub fn supervise(spec: &str, args: &[OsString]) -> Result<ExitCode, String> {
    let invalid = "expected --limits=MiB,milliseconds with positive integer limits";
    let (memory, wall) = spec.split_once(',').ok_or(invalid)?;
    let bytes = memory
        .parse::<u64>()
        .ok()
        .and_then(|n| n.checked_mul(1 << 20))
        .filter(|n| *n != 0)
        .ok_or(invalid)?;
    let millis = wall
        .parse::<u32>()
        .ok()
        .filter(|n| *n != 0)
        .ok_or(invalid)?;
    if args
        .first()
        .is_some_and(|s| s.as_encoded_bytes().starts_with(b"--limits"))
    {
        return Err("duplicate --limits".into());
    }
    launch(bytes, millis, args)
}

#[cfg(not(target_os = "linux"))]
fn launch(_: u64, _: u32, _: &[OsString]) -> Result<ExitCode, String> {
    Err("process limits require Linux and util-linux prlimit".into())
}

#[cfg(target_os = "linux")]
fn launch(bytes: u64, millis: u32, args: &[OsString]) -> Result<ExitCode, String> {
    use std::os::unix::process::ExitStatusExt;
    use std::process::Command;
    use std::time::{Duration, Instant};
    let exe = std::env::current_exe().map_err(|_| "cannot locate interpreter")?;
    let wall = Duration::from_millis(u64::from(millis));
    let cpu = millis.div_ceil(1000).saturating_add(1);
    let start = Instant::now();
    let mut child = Command::new("/usr/bin/prlimit")
        .arg(format!("--as={bytes}:{bytes}"))
        .arg(format!("--cpu={cpu}:{cpu}"))
        .args(["--core=0:0", "--"])
        .arg(exe)
        .args(args)
        .spawn()
        .map_err(|_| "cannot start limited worker (requires util-linux prlimit)")?;
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                if let Some(code) = status.code() {
                    return Ok(ExitCode::from(code as u8));
                }
                let signal = status.signal().unwrap_or(0);
                eprintln!("lunox: limited worker stopped by signal {signal}");
                return Ok(ExitCode::from((128 + signal) as u8));
            }
            Ok(None) if start.elapsed() < wall => {
                let left = wall.saturating_sub(start.elapsed());
                std::thread::sleep(left.min(Duration::from_millis(5)));
            }
            result => {
                // Reap even if the process exited between the poll and kill.
                let _ = child.kill();
                child.wait().map_err(|_| "failed to reap limited worker")?;
                if result.is_err() {
                    return Err("cannot monitor limited worker".into());
                }
                eprintln!("lunox: wall-clock limit exceeded");
                return Ok(ExitCode::from(124));
            }
        }
    }
}
