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
fn eval_requires_a_separate_non_option_or_attached_code() -> io::Result<()> {
    for token in ["-W", "--", "-", "--comment"] {
        let output = invoke(&["-e", "print(1)", "-e", token], b"")?;
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
        assert!(String::from_utf8_lossy(&output.stderr).contains("missing argument for -e"));
    }
    let output = invoke(&["-e--comment", "-e", "", "-eprint(2)"], b"")?;
    assert!(output.status.success());
    assert_eq!(output.stdout, b"2\n");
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
    let output = invoke(
        &["-i"],
        b"function add(a,b)\nreturn a+b\nend\nerror('oops')\nadd(20,22)\n",
    )?;
    assert!(output.status.success());
    assert!(output.stdout.ends_with(b"\n> >> >> > > 42\n> \n"));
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

fn compile_stdin(source: &[u8], strip: bool) -> io::Result<Output> {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_lunoxc"));
    if strip {
        cmd.arg("-s");
    }
    let mut child = cmd
        .args(["-o", "-", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    child.stdin.take().unwrap().write_all(source)?;
    child.wait_with_output()
}

#[test]
fn compiler_preserves_source_lines_and_strips_debug_records()
-> Result<(), Box<dyn std::error::Error>> {
    let mut source =
        b"\xef\xbb\xbf#!/usr/bin/env lunox\nlocal x=5\nlocal function f()\nreturn x\nend\n"
            .to_vec();
    source.extend_from_slice(&[b'\n'; 160]);
    source.extend_from_slice(b"print(f())");
    let result = compile_stdin(&source, false)?;
    assert!(result.status.success());
    let proto = lunox::chunk::load(&result.stdout)?;
    assert_eq!(proto.source.as_deref(), Some(b"=stdin".as_slice()));
    assert_eq!(proto.debug.line_deltas.len(), proto.code.len());
    assert!(
        proto
            .debug
            .absolute_lines
            .iter()
            .any(|&(_, line)| line == 166)
    );
    let child = &proto.protos[0];
    assert_eq!(child.source, proto.source);
    assert_eq!(child.line_defined, 3);
    assert!(child.debug.upvalue_names.contains(&Some(b"x".to_vec())));
    let mut binary = b"#!lunox\n".to_vec();
    binary.extend_from_slice(&result.stdout);
    assert_eq!(invoke(&["-"], &binary)?.stdout, b"5\n");
    let stripped = compile_stdin(&binary, true)?;
    assert!(stripped.status.success());
    let stripped = lunox::chunk::load(&stripped.stdout)?;
    for p in [&stripped, &stripped.protos[0]] {
        assert!(p.source.is_none());
        assert_eq!(p.debug, lunox::chunk::DebugInfo::default());
    }
    Ok(())
}

#[test]
fn shutdown_finalizers_flush_on_success_and_error() -> io::Result<()> {
    for (tail, success) in [("", true), ("error('stop')", false)] {
        let code =
            format!("obj = setmetatable({{}}, {{__gc=function() print('closing') end}}) {tail}");
        let result = invoke(&["-e", &code], b"")?;
        assert_eq!(result.status.success(), success);
        assert_eq!(result.stdout, b"closing\n");
    }
    Ok(())
}

#[test]
fn temp_files_do_not_read_or_modify_the_host() -> io::Result<()> {
    let dir = std::env::temp_dir().join(format!("lunox-virtual-{}", std::process::id()));
    std::fs::create_dir(&dir)?;
    std::fs::write(dir.join("sample"), b"host")?;
    let result = Command::new(env!("CARGO_BIN_EXE_lunox"))
        .current_dir(&dir)
        .args([
            "--temp-files",
            "-e",
            r#"
            assert(os.getenv("PATH") == "" and os.getenv("HOME") == nil)
            assert(not io.open("sample"))
            assert(io.open("sample","w")):write("return 42"):close()
            assert(io.open("virtual","w")):close()
            print(dofile("sample"))
        "#,
        ])
        .output();
    let contents = std::fs::read(dir.join("sample"))?;
    let leaked = dir.join("virtual").exists();
    std::fs::remove_dir_all(dir)?;
    let output = result?;
    assert!(output.status.success());
    assert_eq!(output.stdout, b"42\n");
    assert_eq!(contents, b"host");
    assert!(!leaked);
    Ok(())
}

#[test]
fn chunk_labels_exclude_host_directories() -> io::Result<()> {
    let file = std::env::temp_dir().join(format!("lunox-label-{}.lua", std::process::id()));
    std::fs::File::create_new(&file)?.write_all(
        b"local function f() end print(debug.getinfo(1).short_src,debug.getinfo(f).source)",
    )?;
    let result = Command::new(env!("CARGO_BIN_EXE_lunox"))
        .arg(&file)
        .output();
    std::fs::remove_file(&file)?;
    let output = result?;
    let basename = file.file_name().unwrap().to_string_lossy();
    assert!(output.status.success());
    assert_eq!(
        output.stdout,
        format!("{basename}\t@{basename}\n").as_bytes()
    );
    let source = "print(debug.getinfo(1).source)";
    assert_eq!(invoke(&["-e", source], &[])?.stdout, b"=(command line)\n");
    assert_eq!(invoke(&["-"], source.as_bytes())?.stdout, b"=stdin\n");
    Ok(())
}

#[test]
fn cli_requires_and_warnings_follow_argument_order() -> io::Result<()> {
    let out = invoke(
        &[
            "-E",
            "-e",
            "warn('silent'); package.preload['a-v2']=function() return 42 end",
            "-la-v2",
            "-W",
            "-l",
            "m=math",
            "-e",
            "warn('a',a);warn('@off');warn(3);print(m.floor(a))",
        ],
        b"",
    )?;
    assert!(out.status.success());
    assert_eq!(out.stdout, b"42\n");
    assert_eq!(out.stderr, b"Lua warning: a42\n");
    let out = invoke(&["-lstring"], b"print(string.upper('ok'))")?;
    assert_eq!(out.stdout, b"OK\n");
    assert!(!invoke(&["-l"], b"")?.status.success());
    Ok(())
}

#[test]
fn virtual_overlay_shadows_host_entries_without_changing_them() -> io::Result<()> {
    let dir = std::env::temp_dir().join(format!("lunox-overlay-{}", std::process::id()));
    std::fs::create_dir(&dir)?;
    let original = b"return 7";
    let collision = "lunox-0000000000000001.tmp";
    std::fs::write(dir.join("sample.lua"), original)?;
    std::fs::write(dir.join(collision), b"keep")?;
    let result = Command::new(env!("CARGO_BIN_EXE_lunox"))
        .current_dir(&dir)
        .args([
            "--allow-files",
            "--temp-files",
            "-e",
            r#"
            assert(dofile("sample.lua")==7)
            assert(not io.open("/dev/null","r"))
            assert(not os.remove("sample.lua") and not os.rename("sample.lua","other"))
            assert(io.open("sample.lua","a")):write("+1"):close()
            assert(dofile("sample.lua")==8)
            assert(require("sample")==8)
            assert(os.rename("sample.lua","other"))
            assert(dofile("sample.lua")==7 and dofile("other")==8)
            assert(io.open("sample.lua","w")):write("return 2"):close()
            assert(dofile("sample.lua")==2)
            assert(os.remove("sample.lua"))
            assert(dofile("sample.lua")==7)
            assert(not io.open("../other","w"))
            local path = os.tmpname()
            assert(path ~= "lunox-0000000000000001.tmp")
            assert(io.open(path):read("a")=="")
            print("ok")
        "#,
        ])
        .output();
    let contents = std::fs::read(dir.join("sample.lua"))?;
    let reserved = std::fs::read(dir.join(collision))?;
    let count = std::fs::read_dir(&dir)?.count();
    std::fs::remove_dir_all(dir)?;
    let output = result?;
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"ok\n");
    assert_eq!(contents, original);
    assert_eq!(reserved, b"keep");
    assert_eq!(count, 2);
    Ok(())
}

#[test]
fn cli_warning_controls_stderr_and_shutdown() -> io::Result<()> {
    let out = invoke(
        &[
            "-E",
            "-e",
            r#"
        io.stderr:write("err\0",42,"\n"):flush()
        io.output(io.stderr)
        io.write("routed\n")
        io.output(io.stdout)
        print("out")
        warn("@on")
        warn("@off","-literal")
        warn("@off")
        warn("hidden")
        local ok,why=pcall(warn,"part",{})
        assert(not ok and why:find("got table"))
        warn("@on")
        setmetatable({}, {__gc=function() error("cleanup",0) end})
        collectgarbage()
        keep=setmetatable({}, {__gc=function() error({}) end})
    "#,
        ],
        b"",
    )?;
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"out\n");
    assert_eq!(out.stderr,b"err\x0042\nrouted\nLua warning: @off-literal\nLua warning: error in __gc (cleanup)\nLua warning: error in __gc (error object is not a string)\n");
    Ok(())
}

#[test]
fn exit_requests_have_cli_status_and_optional_cleanup() -> io::Result<()> {
    for (argument, status, cleanup) in [
        ("false", 1, false),
        ("true", 0, false),
        ("nil,true", 0, true),
        ("23,true", 23, true),
    ] {
        let source = format!(
            r#"
            keep=setmetatable({{}},{{__gc=function() print("gc") end}})
            print("before")
            pcall(os.exit,{argument})
            print("after")
        "#
        );
        let output = invoke(&["-E", "-e", &source], b"")?;
        assert_eq!(output.status.code(), Some(status));
        assert!(output.stderr.is_empty());
        assert_eq!(
            output.stdout,
            if cleanup {
                &b"before\ngc\n"[..]
            } else {
                b"before\n"
            }
        );
    }
    Ok(())
}

#[test]
fn environment_and_clock_are_independent_of_host_settings() -> io::Result<()> {
    let out = Command::new(env!("CARGO_BIN_EXE_lunox"))
        .env("LUA_INIT", "error('unexpected init')")
        .env("LUA_INIT_5_5", "error('unexpected versioned init')")
        .env("LUA_PATH", "ignored")
        .env("LUA_PATH_5_5", "ignored")
        .env("TZ", "UTC+11")
        .env("LC_ALL", "C")
        .env("LUNOX_TEST_SENTINEL", "from host")
        .args([
            "-E",
            "--temp-files",
            "-e",
            r#"
            assert(os.getenv("LUNOX_TEST_SENTINEL")==nil)
            assert(package.path~="ignored" and os.setlocale(nil,"time")=="C")
            print(os.date("%F %T %Z %z",0))
            print(os.date("!%A %B %Z",0))
        "#,
        ])
        .output()?;
    assert!(out.status.success());
    assert!(out.stderr.is_empty());
    assert_eq!(
        out.stdout,
        b"1970-01-01 00:00:00 UTC +0000\nThursday January GMT\n"
    );
    Ok(())
}

#[test]
fn compiler_labels_omit_parent_directories() -> Result<(), Box<dyn std::error::Error>> {
    let filename = format!("lunox portable {}.lua", std::process::id());
    let path = std::env::temp_dir().join(&filename);
    std::fs::File::create_new(&path)?.write_all(b"return function() return 42 end")?;
    let result = Command::new(env!("CARGO_BIN_EXE_lunoxc"))
        .args(["-o", "-", "--"])
        .arg(&path)
        .output();
    std::fs::remove_file(&path)?;
    let out = result?;
    assert!(out.status.success());
    let proto = lunox::chunk::load(&out.stdout)?;
    let expected = format!("@{filename}");
    assert!(proto.source.as_deref() == Some(expected.as_bytes()));
    assert!(proto.protos[0].source == proto.source);
    Ok(())
}

#[test]
fn module_paths_follow_the_native_directory_separator() -> Result<(), String> {
    let mut vm = lunox::Lua::new();
    let target = format!("alpha{}beta.lua", std::path::MAIN_SEPARATOR);
    vm.set_file_loader(move |name| {
        if name == Some(target.as_bytes()) {
            Ok(b"return 42".to_vec())
        } else {
            Err("no module".into())
        }
    });
    vm.run(
        br#"
        local sep = package.config:sub(1,1)
        package.path = "?.lua"
        local path = package.searchpath("alpha.beta", package.path)
        assert(path=="alpha"..sep.."beta.lua")
        local value, origin = require("alpha.beta")
        assert(value==42 and origin==path)
    "#,
    )?;
    Ok(())
}

#[test]
fn debug_console_returns_input_to_repl() -> io::Result<()> {
    let output = invoke(
        &["-i", "--allow-files"],
        b"debug.debug()\ncont\nprint(42)\n",
    )?;
    assert!(output.status.success());
    assert!(output.stdout.ends_with(b"> 42\n> \n"));
    Ok(())
}
