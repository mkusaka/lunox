#![forbid(unsafe_code)]
mod limit;
use lunox::{Lua, compiler::compile};
use std::ffi::OsString;
use std::io::{self, BufRead, IsTerminal, Write};
use std::ops::ControlFlow;
use std::process::ExitCode;
use std::rc::Rc;

const VERSION: &str = concat!(
    "Lunox ",
    env!("CARGO_PKG_VERSION"),
    " (Lua 5.5.1) | Lua by PUC-Rio"
);
const USAGE: &str = "Usage: lunox [options] [script [args...]]
  --limits=MiB,ms  Linux process memory and wall time limits (first option)
  --pattern-work=N  per-operation Lua pattern work limit (default 8000000)
  --allow-env  read Lua startup commands and paths from the environment
  -E        ignore environment configuration (default)
  -W        enable warnings
  -l [name=]module  require a module and set a global
  -e code   execute a chunk before the script
  --allow-files  permit unrestricted file reads for trusted scripts
  --allow-writes permit trusted writes in the working directory (requires --allow-files)
  --native-host=PATH  run native modules via an absolute Lua host path (requires --allow-files)
  --temp-files   write only to a temporary in-memory filesystem
                 combine with --allow-files to read host files too
  -i        enter interactive mode after executing the script
  -v        print the version
  --        stop option processing
  -         read the script from stdin";

// io::stdout and io::stderr are zero-sized function items. Box the
// factory for the shared process stream so installing a sink needs
// neither a heap allocation nor an eager handle initialization.
struct StandardStream<F>(F);

impl<F, W> Write for StandardStream<F>
where
    F: Fn() -> W,
    W: Write,
{
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        (self.0)().write(data)
    }

    fn write_all(&mut self, data: &[u8]) -> io::Result<()> {
        (self.0)().write_all(data)
    }

    fn flush(&mut self) -> io::Result<()> {
        (self.0)().flush()
    }
}

fn execute(
    lua: &mut Lua,
    text: &[u8],
    script: bool,
    echo: bool,
    name: &[u8],
) -> Result<(), String> {
    let result = if script {
        lua.run_command_script(text, name).map(|_| ())
    } else if echo {
        lua.run_interactive_chunk(text)
    } else {
        lua.run_script_named(text, &[], name).map(|_| ())
    };
    let mut out = io::stdout().lock();
    out.write_all(&lua.take_output()).map_err(io_error)?;
    result?;
    out.flush().map_err(io_error)
}

#[cold]
fn repl(lua: &mut Lua) -> io::Result<()> {
    // Explicit -i also requests prompts when standard input is piped.
    let input = io::stdin();
    let mut chunk = Vec::new();
    loop {
        {
            let mut stdout = io::stdout().lock();
            let prompt = lua
                .repl_prompt(!chunk.is_empty())
                .map_err(io::Error::other)?;
            stdout.write_all(&lua.take_output())?;
            stdout.write_all(&prompt)?;
            stdout.flush()?;
        }
        let first_line = chunk.is_empty();
        if input.lock().read_until(b'\n', &mut chunk)? == 0 {
            if !first_line {
                eprintln!("lunox: incomplete input near <eof>");
                chunk.clear();
                continue;
            }
            io::stdout().write_all(b"\n")?;
            return Ok(());
        }
        let mut expression = b"return ".to_vec();
        expression.extend_from_slice(&chunk);
        let code = if compile(&expression).is_ok() {
            &expression
        } else {
            if first_line
                && chunk
                    .trim_ascii_start()
                    .strip_prefix(b"local")
                    .is_some_and(|tail| {
                        matches!(tail.first(), None | Some(b' ' | b'\t' | b'\n' | b'\r'))
                    })
            {
                eprintln!("warning: locals do not survive across lines in interactive mode");
            }
            if let Err(error) = compile(&chunk)
                && (error.ends_with("<eof>") || error.contains("unfinished long"))
            {
                continue;
            }
            &chunk
        };
        if let Err(error) = execute(lua, code, false, true, b"=stdin") {
            if lua.exit_request().is_some() {
                return Ok(());
            }
            eprintln!("lunox: {error}");
        }
        lua.clear_exported_values();
        chunk.clear();
    }
}

#[cold]
fn startup(lua: &mut Lua, files: bool) -> Result<(), String> {
    let variable = |key: &str| {
        let versioned = format!("{key}_5_5");
        std::env::var_os(&versioned)
            .map(|v| (versioned, v))
            .or_else(|| std::env::var_os(key).map(|v| (key.to_owned(), v)))
    };
    let path = variable("LUA_PATH");
    let cpath = variable("LUA_CPATH");
    lua.configure_search_paths(
        path.as_ref().map(|(_, v)| v.as_encoded_bytes()),
        cpath.as_ref().map(|(_, v)| v.as_encoded_bytes()),
    );
    if let Some((name, init)) = variable("LUA_INIT") {
        if init.as_encoded_bytes().starts_with(b"@") {
            if !files {
                return Err("startup files require --allow-files".into());
            }
            let text = init.to_str().ok_or("invalid startup filename")?;
            let source = std::fs::read(&text[1..]).map_err(|_| "cannot read startup file")?;
            execute(
                lua,
                lunox::compiler::script_body(&source),
                false,
                false,
                b"=startup",
            )?;
        } else {
            execute(
                lua,
                init.as_encoded_bytes(),
                false,
                false,
                format!("={name}").as_bytes(),
            )?;
        }
    }
    Ok(())
}

#[cold]
#[inline(never)]
fn configure_files(
    lua: &mut Lua,
    files: bool,
    temp_files: bool,
    writes: bool,
    native_host: Option<&std::path::Path>,
) -> Result<(), String> {
    match (files, temp_files) {
        (true, true) if native_host.is_some() => lua.enable_cli_tree_overlay(),
        (true, true) => lua.enable_cli_overlay(),
        (true, false) => lua.enable_cli_files(),
        (false, true) => lua.enable_temp_files(),
        (false, false) => {}
    }
    if writes {
        lua.enable_cli_writes();
    }
    if let Some(host) = native_host {
        // Report a lost host as a Lua error. A C main leaves the default
        // action of SIGPIPE in place, while Rust's own entry ignores it.
        #[cfg(all(unix, feature = "signals"))]
        {
            static BROKEN_PIPE: std::sync::atomic::AtomicBool =
                std::sync::atomic::AtomicBool::new(false);
            signal_hook::flag::register(signal_hook::consts::SIGPIPE, &BROKEN_PIPE)
                .map_err(io_error)?;
        }
        lua.enable_native_host(host)?;
    }
    Ok(())
}

// File and stdin scripts never need the same scratch space. Keep the
// full byte label, including non-UTF-8 file names, for diagnostics.
fn script_label<'a>(basename: &[u8], scratch: &'a mut [u8]) -> std::borrow::Cow<'a, [u8]> {
    if basename.len() < scratch.len() {
        let label = &mut scratch[..=basename.len()];
        label[0] = b'@';
        label[1..].copy_from_slice(basename);
        std::borrow::Cow::Borrowed(label)
    } else {
        std::borrow::Cow::Owned([b"@", basename].concat())
    }
}

// A pipe can split even a short script over several writes. Keep the
// prefix on the stack until we see EOF or genuinely need more storage.
fn stdin_script(
    mut input: impl BufRead,
    prefix: &mut [u8],
) -> io::Result<std::borrow::Cow<'_, [u8]>> {
    use std::borrow::Cow;
    let mut used = 0;
    loop {
        let bytes = match input.fill_buf() {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            result => result?,
        };
        if bytes.is_empty() {
            return Ok(Cow::Borrowed(&prefix[..used]));
        }
        if bytes.len() > prefix.len() - used {
            let mut all = Vec::with_capacity(used + bytes.len());
            all.extend_from_slice(&prefix[..used]);
            input.read_to_end(&mut all)?;
            return Ok(Cow::Owned(all));
        }
        let len = bytes.len();
        prefix[used..used + len].copy_from_slice(bytes);
        used += len;
        input.consume(len);
    }
}

// Store the original argv index and payload offset. Host flags
// disappear from guest arg, and a startup chunk can replace arg.
enum Command {
    Eval(usize, usize),
    Module(usize, usize),
    Warnings,
}

#[derive(Default)]
struct Options<'a> {
    index: usize,
    commands: Vec<Command>,
    interactive: bool,
    version: bool,
    literal: bool,
    allow_env: bool,
    ignore_env: bool,
    files: bool,
    temp_files: bool,
    writes: bool,
    native_host: Option<&'a std::path::Path>,
    pattern_work: Option<usize>,
    host_flags: Vec<usize>,
}

// A filename or a lone dash terminates option processing immediately.
// Keep flag parsing, validation and early exits off that launch path.
#[inline(never)]
fn parse_options(argv: &[OsString]) -> Result<ControlFlow<u8, Options<'_>>, String> {
    if let Some(spec) = argv
        .get(1)
        .and_then(|arg| arg.to_str())
        .and_then(|s| s.strip_prefix("--limits="))
    {
        return limit::supervise(spec, &argv[2..]).map(ControlFlow::Break);
    }
    let mut index = 1;
    let mut commands = Vec::new();
    let mut interactive = false;
    let mut version = false;
    let mut literal = false;
    let mut allow_env = false;
    let mut ignore_env = false;
    let mut files = false;
    let mut temp_files = false;
    let mut writes = false;
    let mut native_host = None;
    let mut pattern_work = None;
    let mut host_flags = Vec::new();
    while let Some(option) = argv.get(index) {
        let option = option.as_encoded_bytes();
        match option {
            b"--" => {
                literal = true;
                index += 1;
                break;
            }
            b"-" => break,
            b"--allow-files" | b"--temp-files" | b"--allow-env" | b"--allow-writes" => {
                host_flags.push(index);
                match option {
                    b"--allow-files" => files = true,
                    b"--temp-files" => temp_files = true,
                    b"--allow-env" => allow_env = true,
                    _ => writes = true,
                }
            }
            flag if flag.starts_with(b"--pattern-work=") => {
                let work = std::str::from_utf8(&flag[b"--pattern-work=".len()..])
                    .ok()
                    .and_then(|n| n.parse::<usize>().ok())
                    .filter(|n| *n > 0)
                    .ok_or("--pattern-work needs a positive integer")?;
                if pattern_work.replace(work).is_some() {
                    return Err("duplicate --pattern-work".into());
                }
                host_flags.push(index);
            }
            flag if flag.starts_with(b"--native-host=") => {
                let path = argv[index]
                    .to_str()
                    .and_then(|s| s.strip_prefix("--native-host="))
                    .map(std::path::Path::new)
                    .filter(|p| p.is_absolute())
                    .ok_or("--native-host needs an absolute path")?;
                if native_host.replace(path).is_some() {
                    return Err("duplicate --native-host".into());
                }
                host_flags.push(index);
            }
            b"-i" => interactive = true,
            b"-v" => version = true,
            b"--help" => {
                println!("{USAGE}");
                return Ok(ControlFlow::Break(0));
            }
            b"-E" => ignore_env = true,
            b"-W" => commands.push(Command::Warnings),
            b"-l" => {
                index += 1;
                argv.get(index)
                    .map(|arg| arg.as_encoded_bytes())
                    .filter(|arg| !arg.starts_with(b"-"))
                    .ok_or("missing argument for -l ('-l' needs argument)")?;
                commands.push(Command::Module(index, 0));
            }
            [b'-', b'l', ..] => commands.push(Command::Module(index, 2)),
            b"-e" => {
                index += 1;
                argv.get(index)
                    .map(|arg| arg.as_encoded_bytes())
                    .filter(|arg| !arg.starts_with(b"-"))
                    .ok_or("missing argument for -e ('-e' needs argument)")?;
                commands.push(Command::Eval(index, 0));
            }
            [b'-', b'e', ..] => commands.push(Command::Eval(index, 2)),
            [b'-', ..] => {
                let label = if option
                    .iter()
                    .all(|b| b.is_ascii_alphanumeric() || *b == b'-')
                {
                    format!(" '{}'", String::from_utf8_lossy(option))
                } else {
                    String::new()
                };
                return Err(format!("unrecognized option{label}\n{USAGE}"));
            }
            _ => break,
        }
        index += 1;
    }
    if writes && (!files || temp_files) {
        return Err("--allow-writes requires --allow-files without --temp-files".into());
    }
    if native_host.is_some() && !files {
        return Err("--native-host requires --allow-files".into());
    }
    Ok(ControlFlow::Continue(Options {
        index,
        commands,
        interactive,
        version,
        literal,
        allow_env,
        ignore_env,
        files,
        temp_files,
        writes,
        native_host,
        pattern_work,
        host_flags,
    }))
}

// Both index lists follow the original argv order. Only -e and -l
// need a second owner after startup code can replace the global arg.
struct CommandInputs<'a> {
    hidden: &'a [usize],
    commands: &'a [Command],
    payloads: Vec<Rc<Vec<u8>>>,
}

impl CommandInputs<'_> {
    #[inline(never)]
    fn option(&mut self, i: usize, arg: OsString) -> Option<Rc<Vec<u8>>> {
        if self.hidden.first() == Some(&i) {
            self.hidden = &self.hidden[1..];
            return None;
        }
        let bytes = Rc::new(arg.into_encoded_bytes());
        while let Some((command, rest)) = self.commands.split_first() {
            match command {
                Command::Warnings => self.commands = rest,
                Command::Eval(at, _) | Command::Module(at, _) => {
                    if *at == i {
                        self.payloads.push(bytes.clone());
                        self.commands = rest;
                    }
                    break;
                }
            }
        }
        Some(bytes)
    }
}

#[inline(never)]
fn run_commands(
    lua: &mut Lua,
    commands: Vec<Command>,
    inputs: &[Rc<Vec<u8>>],
    final_command: bool,
) -> Result<(), String> {
    let count = commands.len();
    let mut payloads = inputs.iter();
    for (i, cmd) in commands.into_iter().enumerate() {
        match cmd {
            Command::Eval(_, offset) => {
                let code = &payloads.next().ok_or("missing command input")?[offset..];
                if i + 1 == count && final_command {
                    lua.mark_final_script();
                }
                execute(lua, code, false, false, b"=(command line)")?;
            }
            Command::Warnings => lua.enable_warnings(true),
            Command::Module(_, offset) => {
                let spec = &payloads.next().ok_or("missing command input")?[offset..];
                let (global, module) = if let Some(pos) = spec.iter().position(|b| *b == b'=') {
                    (&spec[..pos], &spec[pos + 1..])
                } else {
                    (spec.split(|b| *b == b'-').next().unwrap_or_default(), spec)
                };
                let result = lua.require_as(module, global);
                io::stdout()
                    .write_all(&lua.take_output())
                    .map_err(io_error)?;
                result?;
            }
        }
    }
    Ok(())
}

fn run() -> Result<u8, String> {
    // Only option processing needs random access to argv. A script
    // or lone dash can consume the OS iterator directly, without a
    // second vector of handles for the rest of the command line.
    let mut raw = std::env::args_os().peekable();
    let argc = raw.len();
    let mut program = raw.next();
    let mut argv = Vec::new();
    let Options {
        index,
        commands,
        mut interactive,
        version,
        literal,
        allow_env,
        ignore_env,
        files,
        temp_files,
        writes,
        native_host,
        pattern_work,
        host_flags,
    } = if raw
        .peek()
        .is_some_and(|arg| matches!(arg.as_encoded_bytes(), [b'-', _, ..]))
    {
        argv.reserve_exact(argc);
        argv.extend(program.take());
        argv.extend(raw.by_ref());
        match parse_options(&argv)? {
            ControlFlow::Break(status) => return Ok(status),
            ControlFlow::Continue(options) => options,
        }
    } else {
        Options {
            index: 1,
            ..Options::default()
        }
    };
    let has_eval = commands.iter().any(|cmd| matches!(cmd, Command::Eval(..)));
    if index == argc && !has_eval && !version && io::stdin().is_terminal() {
        interactive = true;
    }
    if version || interactive {
        println!("{VERSION}");
    }
    lunox::install_interrupt_handler()?;
    let use_env = allow_env && !ignore_env;
    // After parsing and validation a banner-only command has no guest
    // work. A warning toggle cannot produce output by itself. Preserve
    // startup scripts, file configuration and explicit stdin requests.
    if version
        && !interactive
        && index == argc
        && !use_env
        && !files
        && !temp_files
        && commands.iter().all(|cmd| matches!(cmd, Command::Warnings))
    {
        io::stdout().flush().map_err(io_error)?;
        return Ok(0);
    }
    let mut lua = Lua::new_command();
    if let Some(work) = pattern_work {
        lua.set_pattern_work(work);
    }
    if files {
        lua.set_debug_console(io::BufReader::with_capacity(1, io::stdin()), io::stderr());
    }
    lua.set_print_sink(StandardStream(io::stdout));
    lua.set_stderr(StandardStream(io::stderr));
    lua.set_warning_handler(|message| {
        let mut err = io::stderr().lock();
        let _ = err
            .write_all(b"Lua warning: ")
            .and_then(|_| err.write_all(message))
            .and_then(|_| err.write_all(b"\n"));
    });
    if files || temp_files {
        configure_files(&mut lua, files, temp_files, writes, native_host)?;
    }
    // Keep host-only settings (including executable paths) out of guest argv.
    let script_index = if index < argc {
        index - host_flags.len()
    } else {
        0
    };
    // Keep only the script path in native form. Move all original byte
    // buffers into shared strings so command data and arg can reuse them.
    let path = argv
        .get(index)
        .or_else(|| raw.peek())
        .filter(|p| literal || p.as_os_str() != std::ffi::OsStr::new("-"))
        .cloned();
    let mut inputs = CommandInputs {
        hidden: &host_flags,
        commands: &commands,
        payloads: Vec::new(),
    };
    let arguments = program.into_iter().chain(argv).chain(raw);
    let visible = arguments.enumerate().filter_map(|(i, arg)| {
        if i != 0 && i < index {
            inputs.option(i, arg)
        } else {
            Some(Rc::new(arg.into_encoded_bytes()))
        }
    });
    lua.set_arg_strings(visible, script_index);
    let payloads = inputs.payloads;
    let status = (|| -> Result<(), String> {
        let implicit_stdin = !has_eval && !version && !interactive;
        if use_env {
            startup(&mut lua, files)?;
        }
        if !commands.is_empty() {
            run_commands(&mut lua, commands, &payloads, index == argc && !interactive)?;
        }
        if index < argc || implicit_stdin {
            let filename;
            let mut prefix = [0u8; 512];
            let (bytes, name) = if let Some(path) = &path {
                let basename = std::path::Path::new(path).file_name().unwrap_or_default();
                filename = script_label(basename.as_encoded_bytes(), &mut prefix);
                let bytes = std::fs::read(path).map_err(|e| {
                    format!("cannot read script {}: {e}", basename.to_string_lossy())
                })?;
                (std::borrow::Cow::Owned(bytes), filename.as_ref())
            } else {
                let bytes = stdin_script(io::stdin().lock(), &mut prefix).map_err(io_error)?;
                (bytes, b"=stdin".as_slice())
            };
            if !interactive {
                lua.mark_final_script();
            }
            execute(
                &mut lua,
                lunox::compiler::script_body(&bytes),
                true,
                false,
                name,
            )?;
        }
        if interactive {
            if use_env && let Some(lib) = std::env::var_os("LUA_READLINELIB") {
                let name = std::path::Path::new(&lib).file_name().unwrap_or_default();
                lua.warn_readline_unavailable(name.as_encoded_bytes())?;
            }
            repl(&mut lua).map_err(io_error)?;
        }
        Ok(())
    })();
    // Run finalizers on both success and script errors, preserving the first
    // error if the final output stream also fails.
    let exit = lua.take_exit_request();
    let (trailing, final_exit) = if exit.is_some_and(|e| !e.close) {
        (lua.take_output(), None)
    } else {
        lua.close_with_exit()
    };
    let mut stdout = io::stdout().lock();
    let flush = stdout.write_all(&trailing).and_then(|()| stdout.flush());
    if let Some(request) = final_exit.or(exit) {
        return Ok(request.status as u8);
    }
    status.and(flush.map_err(io_error))?;
    Ok(0)
}

#[cold]
#[inline(never)]
fn io_error(error: io::Error) -> String {
    error.to_string()
}

#[cold]
fn report_error(message: &str) -> u8 {
    let executable = std::env::args_os().next().unwrap_or_default();
    let program = std::path::Path::new(&executable);
    let program = if program.parent() == Some(std::path::Path::new(".")) {
        program.to_string_lossy()
    } else {
        "lunox".into()
    };
    eprintln!("{program}: {message}");
    1
}

// examples/cli_entry.rs calls this from a C main.
pub fn status() -> u8 {
    match run() {
        Ok(status) => status,
        Err(message) => report_error(&message),
    }
}

pub fn main() -> ExitCode {
    ExitCode::from(status())
}

#[cfg(test)]
mod tests {
    #[test]
    fn retain_only_command_payloads() {
        use super::{Command, CommandInputs, Rc};
        let mut inputs = CommandInputs {
            hidden: &[1, 4],
            commands: &[
                Command::Warnings,
                Command::Module(3, 2),
                Command::Eval(6, 0),
            ],
            payloads: Vec::new(),
        };
        let visible: Vec<_> = [
            "--allow-env",
            "-W",
            "-lm=math",
            "--temp-files",
            "-e",
            "print(m)",
        ]
        .into_iter()
        .enumerate()
        .filter_map(|(i, arg)| inputs.option(i + 1, arg.into()))
        .collect();
        assert_eq!(visible.len(), 4);
        assert_eq!(inputs.payloads.len(), 2);
        assert!(Rc::ptr_eq(&inputs.payloads[0], &visible[1]));
        assert!(Rc::ptr_eq(&inputs.payloads[1], &visible[3]));
        assert_eq!(Rc::strong_count(&visible[0]), 1);
        assert_eq!(Rc::strong_count(&visible[2]), 1);
    }

    #[test]
    fn standard_stream_sinks_need_no_box_storage() {
        use super::{StandardStream, io};
        assert_eq!(std::mem::size_of_val(&StandardStream(io::stdout)), 0);
        assert_eq!(std::mem::size_of_val(&StandardStream(io::stderr)), 0);
    }

    #[test]
    fn file_label_borrows_script_scratch_without_truncation() {
        use std::borrow::Cow;
        for len in [0, 1, 511, 512, 513] {
            let name = vec![0xff; len];
            let mut prefix = [0; 512];
            let label = super::script_label(&name, &mut prefix);
            assert_eq!(matches!(label, Cow::Borrowed(_)), len < 512);
            assert_eq!(label[0], b'@');
            assert_eq!(label[1..], name);
        }
    }

    #[test]
    fn stdin_keeps_exact_prefix_and_spills_once() -> std::io::Result<()> {
        use std::borrow::Cow;
        use std::io::BufReader;
        for len in [0usize, 1, 511, 512, 513, 8192, 8193] {
            let data: Vec<_> = (0..len).map(|i| i as u8).collect();
            for block in [1, 7, 512, 8192] {
                let mut prefix = [0; 512];
                let reader = BufReader::with_capacity(block, data.as_slice());
                let bytes = super::stdin_script(reader, &mut prefix)?;
                assert_eq!(matches!(bytes, Cow::Borrowed(_)), len <= 512);
                assert_eq!(bytes.as_ref(), data);
            }
        }
        Ok(())
    }
}
