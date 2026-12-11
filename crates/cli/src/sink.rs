//! Where the command's output and files go (N119, N121, N122; 11 December 2026). From the terminal (`main.rs`) every
//! line goes to standard output or error and every file to the disk, exactly as before; called as a library
//! (`run_captured`: the Python package, the browser page) the lines are collected and the files are read from, and
//! written to, a map held for the call. The crate's `println!` and `eprintln!` are these macros, so that no line of the
//! commands had to change.

use std::cell::RefCell;
use std::collections::BTreeMap;

#[derive(Default)]
pub(crate) struct Captured {
    pub out: String,
    pub err: String,
    pub files: BTreeMap<String, Vec<u8>>,
    pub written: Vec<String>,
}

thread_local! {
    static CAPTURE: RefCell<Option<Captured>> = const { RefCell::new(None) };
}

pub(crate) fn begin(files: BTreeMap<String, Vec<u8>>) {
    CAPTURE.with(|c| *c.borrow_mut() = Some(Captured { files, ..Default::default() }));
}

pub(crate) fn end() -> Captured {
    CAPTURE.with(|c| c.borrow_mut().take()).unwrap_or_default()
}

pub(crate) fn out_line(s: String) {
    let rest = CAPTURE.with(|c| match c.borrow_mut().as_mut() {
        Some(cap) => {
            cap.out.push_str(&s);
            cap.out.push('\n');
            None
        }
        None => Some(s),
    });
    if let Some(s) = rest {
        std::println!("{s}");
    }
}

pub(crate) fn err_line(s: String) {
    let rest = CAPTURE.with(|c| match c.borrow_mut().as_mut() {
        Some(cap) => {
            cap.err.push_str(&s);
            cap.err.push('\n');
            None
        }
        None => Some(s),
    });
    if let Some(s) = rest {
        std::eprintln!("{s}");
    }
}

fn held(path: &str) -> Option<Option<Vec<u8>>> {
    CAPTURE.with(|c| c.borrow().as_ref().map(|cap| cap.files.get(path).cloned()))
}

/// A file's bytes: from the call's map when captured (a file not given is not found), else from the disk.
pub(crate) fn read(path: impl AsRef<std::path::Path>) -> std::io::Result<Vec<u8>> {
    let p = path.as_ref().to_string_lossy().into_owned();
    match held(&p) {
        Some(Some(b)) => Ok(b),
        Some(None) => Err(std::io::Error::new(std::io::ErrorKind::NotFound, format!("{p}: not given to the call"))),
        None => std::fs::read(path),
    }
}

pub(crate) fn read_to_string(path: impl AsRef<std::path::Path>) -> std::io::Result<String> {
    let b = read(path)?;
    String::from_utf8(b).map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
}

/// A file written: into the call's map (and named in its output) when captured, else onto the disk.
pub(crate) fn write(path: impl AsRef<std::path::Path>, data: impl AsRef<[u8]>) -> std::io::Result<()> {
    let p = path.as_ref().to_string_lossy().into_owned();
    let captured = CAPTURE.with(|c| match c.borrow_mut().as_mut() {
        Some(cap) => {
            cap.files.insert(p.clone(), data.as_ref().to_vec());
            cap.written.push(p.clone());
            true
        }
        None => false,
    });
    if captured {
        Ok(())
    } else {
        std::fs::write(path, data)
    }
}

/// A file made by the command for its own reading (a CIF written from PSEUDO's text): kept in the call's map when
/// captured, else written to the system's temporary folder; returns the path to read it by.
pub(crate) fn scratch(name: &str, text: &str) -> std::io::Result<String> {
    let captured = CAPTURE.with(|c| match c.borrow_mut().as_mut() {
        Some(cap) => {
            cap.files.insert(name.to_string(), text.as_bytes().to_vec());
            true
        }
        None => false,
    });
    if captured {
        return Ok(name.to_string());
    }
    let base = std::path::Path::new(name).file_name().map(|f| f.to_string_lossy().into_owned()).unwrap_or_else(|| "input.cif".into());
    let p = std::env::temp_dir().join(format!("antza-{}-{base}", std::process::id()));
    std::fs::write(&p, text)?;
    Ok(p.to_string_lossy().into_owned())
}

macro_rules! println {
    () => { $crate::sink::out_line(String::new()) };
    ($($arg:tt)*) => { $crate::sink::out_line(format!($($arg)*)) };
}

macro_rules! eprintln {
    () => { $crate::sink::err_line(String::new()) };
    ($($arg:tt)*) => { $crate::sink::err_line(format!($($arg)*)) };
}
