//! Compile or list one Lua chunk.
#![forbid(unsafe_code)]
use lunox::{chunk, codegen, compiler, opcode::Instruction};
use std::io::{self, Read, Write};
use std::path::PathBuf;
use std::process::ExitCode;

fn listing(code: &[u32], sink: impl Write) -> Result<(), String> {
    // A complete instruction spans several formatting writes. Buffer the
    // listing and report a failed flush before creating any output chunk.
    let mut out = io::BufWriter::new(sink);
    for (pc, &word) in code.iter().enumerate() {
        let op = Instruction(word);
        writeln!(
            out,
            "{}\t{}\t{} {} {}\t{word:08x}",
            pc + 1,
            op.name()?,
            op.a(),
            op.b(),
            op.c()
        )
        .map_err(|e| e.to_string())?;
    }
    out.flush().map_err(|e| e.to_string())
}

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
            .lock()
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
            let mut name;
            let label = if input == std::path::Path::new("-") {
                b"=stdin".as_slice()
            } else {
                // Never embed the build machine's directory hierarchy.
                let basename = input.file_name().unwrap_or_default().as_encoded_bytes();
                name = Vec::with_capacity(basename.len() + 1);
                name.push(b'@');
                name.extend_from_slice(basename);
                name.as_slice()
            };
            codegen::compile_chunk(data, label)?
        }
    };
    lunox::validate::validate(&proto)?;
    if list {
        listing(&proto.code, io::stderr().lock())?;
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

#[test]
fn listing_preserves_columns_and_checks_the_final_write() {
    let mut output = Vec::new();
    let code = [0, 0x0302_0081];
    listing(&code, &mut output).unwrap();
    let expected = b"1\tMOVE\t0 0 0\t00000000\n2\tLOADI\t1 2 3\t03020081\n";
    assert_eq!(output, expected);
    let mut short = [0u8; 8];
    assert!(listing(&code, short.as_mut_slice()).is_err());
}
