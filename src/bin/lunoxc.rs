//! Compile or list one Lua chunk.
#![forbid(unsafe_code)]
use lunox::{chunk, codegen, compiler, opcode::Instruction};
use std::io::{self, Read, Write};
use std::path::PathBuf;
use std::process::ExitCode;

fn run() -> Result<(), String> {
    let mut args = std::env::args_os().skip(1).peekable();
    let mut output = PathBuf::from("luac.out");
    let mut input = None;
    let mut parse_only = false;
    let mut list = false;
    let mut literal = false;
    let mut strip = false;
    while let Some(arg) = args.next() {
        match arg.to_str().filter(|_| !literal) {
            Some("-o") => output = args.next().ok_or("missing output file")?.into(),
            Some("-p") => parse_only = true,
            Some("-s") => strip = true,
            Some("-l") => list = true,
            Some("--") => literal = true,
            Some("-v") => {
                println!("Lunox compiler {} (Lua 5.5)", env!("CARGO_PKG_VERSION"));
                if args.peek().is_none() && input.is_none() {
                    return Ok(());
                }
            }
            Some("-h" | "--help") => {
                println!("Usage: lunoxc [-l] [-p] [-s] [-v] [-o FILE] [--] SCRIPT");
                return Ok(());
            }
            Some(s) if s.starts_with('-') && s != "-" => return Err("invalid option".into()),
            _ => {
                if input.replace(PathBuf::from(arg)).is_some() {
                    return Err("expected one input".into());
                }
            }
        }
    }
    let input = input.ok_or("missing input")?;
    let mut data = Vec::new();
    if input == std::path::Path::new("-") {
        io::stdin()
            .read_to_end(&mut data)
            .map_err(|e| e.to_string())?;
    } else {
        data = std::fs::read(&input).map_err(|e| e.to_string())?;
    }
    let data = compiler::script_body(&data);
    let proto = if data.starts_with(b"\x1bLua") {
        chunk::load(data)?
    } else {
        if parse_only && !list {
            compiler::compile(data)?;
            return Ok(());
        }
        if strip {
            codegen::generate(&compiler::compile(data)?)?
        } else {
            let mut name = b"=stdin".to_vec();
            if input != std::path::Path::new("-") {
                // Never embed the build machine's directory hierarchy.
                name = vec![b'@'];
                name.extend_from_slice(input.file_name().unwrap_or_default().as_encoded_bytes());
            }
            codegen::compile_chunk(data, &name)?
        }
    };
    lunox::validate::validate(&proto)?;
    if list {
        for (pc, &word) in proto.code.iter().enumerate() {
            let op = Instruction(word);
            eprintln!(
                "{}\t{}\t{} {} {}\t{word:08x}",
                pc + 1,
                op.name()?,
                op.a(),
                op.b(),
                op.c()
            );
        }
    }
    if !parse_only {
        let data = chunk::dump(&proto, strip)?;
        if output == std::path::Path::new("-") {
            io::stdout().write_all(&data).map_err(|e| e.to_string())?;
        } else {
            std::fs::write(output, data).map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("lunoxc: {error}");
            ExitCode::FAILURE
        }
    }
}
