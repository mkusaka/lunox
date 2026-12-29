use std::io::{self, Write};
use std::process::{Command, Output, Stdio};

fn invoke(args: &[&str], stdin: &[u8]) -> io::Result<Output> {
    let mut proc = Command::new(env!("CARGO_BIN_EXE_lunox"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut pipe) = proc.stdin.take() {
        pipe.write_all(stdin)?;
    }
    proc.wait_with_output()
}

#[test]
fn eval_chunks_share_globals() -> io::Result<()> {
    let output = invoke(&["-e", "x = 41", "-eprint(x + 1)"], b"")?;
    assert!(output.status.success());
    assert_eq!(output.stdout, b"42\n");
    Ok(())
}

#[test]
fn stdin_skips_bom_and_interpreter_line() -> io::Result<()> {
    let output = invoke(&[], b"\xef\xbb\xbf#!/usr/bin/env lunox\nprint('hi')")?;
    assert!(output.status.success());
    assert_eq!(output.stdout, b"hi\n");
    Ok(())
}

#[test]
fn script_arguments_and_negative_indices() -> io::Result<()> {
    let output = invoke(
        &["-e", "x = arg[-2]", "-", "abc", "-v"],
        b"print(x,arg[0],arg[1],...)",
    )?;
    assert!(output.status.success());
    assert_eq!(output.stdout, b"-e\t-\tabc\tabc\t-v\n");
    Ok(())
}

#[test]
fn shows_version_without_running_stdin() -> io::Result<()> {
    let output = invoke(&["-v"], b"")?;
    assert!(output.status.success());
    assert!(output.stdout.starts_with(b"Lunox "));
    Ok(())
}

#[test]
fn repl_evaluates_expressions_and_recovers_after_errors() -> io::Result<()> {
    let output = invoke(&["-i"], b"function add(a,b)\nreturn a+b\nend\nerror('oops')\nadd(20,22)\n")?;
    assert!(output.status.success());
    assert!(output.stdout.ends_with(b"42\n"));
    assert!(String::from_utf8_lossy(&output.stderr).contains("oops"));
    Ok(())
}

#[test]
fn errors_go_to_stderr_with_failure_status() -> io::Result<()> {
    for args in [
        &["--invalid"][..],
        &["-e"],
        &["-e", "return +"],
        &["-e", "error('oops')"],
    ] {
        let output = invoke(args, b"")?;
        assert!(!output.status.success());
        assert!(!output.stderr.is_empty());
    }
    Ok(())
}

#[test]
fn executes_a_file_after_option_terminator() -> io::Result<()> {
    let file = std::env::temp_dir().join(format!("lunox-cli-{}.lua", std::process::id()));
    std::fs::File::create_new(&file)?.write_all(b"print(arg[1])")?;
    let result = Command::new(env!("CARGO_BIN_EXE_lunox"))
        .arg("--")
        .arg(&file)
        .arg("-v")
        .output();
    std::fs::remove_file(file)?;
    let output = result?;
    assert!(output.status.success());
    assert_eq!(output.stdout, b"-v\n");
    Ok(())
}

#[test]
fn compiler_stdout_runs_like_source_with_captured_values() -> io::Result<()> {
    let source = br#"
        local function count(start)
            return function(delta)
                start = start + delta
                return start
            end
        end
        local counter = count(10)
        print(counter(32), counter(-2))
    "#;
    let mut compiler = Command::new(env!("CARGO_BIN_EXE_lunoxc"))
        .args(["-s", "-o", "-", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut pipe) = compiler.stdin.take() {
        pipe.write_all(source)?;
    }
    let result = compiler.wait_with_output()?;
    assert!(result.status.success());
    assert!(result.stdout.starts_with(b"\x1bLua\x55"));
    let direct = invoke(&["-"], source)?;
    let via_vm = invoke(&["-"], &result.stdout)?;
    assert!(direct.status.success() && via_vm.status.success());
    assert_eq!(direct.stdout, b"42\t40\n");
    assert_eq!(via_vm.stdout, direct.stdout);
    Ok(())
}
