use std::process::{Command, Output};

fn run(limits: &str, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_lunox"))
        .arg(format!("--limits={limits}"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn malformed_limits_never_run_a_script() {
    for spec in [
        "",
        "0,100",
        "64,0",
        "64",
        "123,4,5",
        "18446744073709551615,5",
        "1,4294967296",
    ] {
        let result = run(spec, &["-e", "print(1)"]);
        assert!(!result.status.success());
        assert!(result.stdout.is_empty());
    }
    assert!(
        !run("128,5000", &["--limits=128,5000", "-e", "print(1)"])
            .status
            .success()
    );
}

#[cfg(not(target_os = "linux"))]
#[test]
fn unsupported_hosts_refuse_limits() {
    let result = run("128,5000", &["-e", "print(1)"]);
    assert!(!result.status.success());
    assert!(result.stdout.is_empty());
}

#[cfg(target_os = "linux")]
#[test]
fn enforce_limits_and_preserve_guest_status() {
    let result = run("128,10000", &["-e", "print(arg[1])", "-", "ok"]);
    assert!(result.status.success(), "{:?}", result.stderr);
    assert_eq!(result.stdout, b"ok\n");
    assert_eq!(
        run("128,10000", &["-e", "os.exit(42)"]).status.code(),
        Some(42)
    );
    let result = run("128,200", &["-e", "while true do end"]);
    assert_eq!(result.status.code(), Some(124));
    assert!(String::from_utf8_lossy(&result.stderr).contains("wall-clock"));
    let allocate = "local x=string.rep('a',48*1024*1024) print(#x)";
    let result = run("32,20000", &["-e", allocate]);
    assert!(!result.status.success());
    assert_ne!(result.status.code(), Some(124));
    assert!(result.stdout.is_empty());
    let result = run("512,20000", &["-e", allocate]);
    assert!(result.status.success(), "{:?}", result.stderr);
    assert_eq!(result.stdout, b"50331648\n");
}
