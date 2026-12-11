//! N57: files diff-ref-struct's reader refuses that are structures all the same, read by the engine and said so on the
//! card: an ICSD file in Latin-1 (galena, Fm-3m) and COD files whose listed operators are none of the 530 settings
//! (cod-9001751, C2/c; cod-1010928, R-3c), the atoms expanded by those operators themselves. A file that reads plainly
//! carries no reading note, so every earlier card is unchanged.
mod common;

use std::path::PathBuf;
use std::process::Command;

fn fullprof() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../../20261001/20261009_diff-ref-str/manuals/fullprof")
}

fn chain(file: PathBuf) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(["chain", "0.02", "1.0", file.to_str().unwrap(), "1"]).output().expect("antza runs");
    assert!(out.status.success(), "{}: {}", file.display(), String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn latin1_and_unlisted_settings_are_read_and_said_so() {
    if !common::drs() {
        return;
    }
    let f = fullprof();
    for (rel, hm, note) in [
        ("5-Quantitative_Phase_Analysis/EgyptianMakeup/ICSD/galena.cif", "F m -3 m", "read as Latin-1"),
        ("10-FullProfAPP_Examples/EgyptMakeup/Downloads/cod-9001751.cif", "C 2/c", "none of the 530 settings"),
        ("10-FullProfAPP_Examples/EgyptMakeup/Downloads/cod-1010928.cif", "R -3 c", "none of the 530 settings"),
    ] {
        let card = chain(f.join(rel));
        assert!(card.contains(&format!("\"hm\":\"{hm}\"")), "{rel}: {card}");
        assert!(card.contains("\"reading\":") && card.contains(note), "{rel}: no reading note in {card}");
    }
    let plain = chain(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../../20261001/20261009_diff-ref-str/manuals/bcs/isodistort/input_caseA_distorted_P21n.cif"));
    assert!(!plain.contains("\"reading\":"), "a plain file carries a reading note: {plain}");
}
