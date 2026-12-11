//! N82, the reading gate's card (`antza read FILE`) on COD entries (CC0, the COD's terms: S32). COD 2018578: declared
//! P6₅22 and read so (rule 1, L099). COD 2243276, TbAl₃(BO₃)₄ declared R32: its card must carry the witness of images
//! left unmerged (two atoms of one species 10⁻³ Å apart), whatever the group read; whether it is then read as R32 is
//! the test of rule 2 (`relation_rounding`).

use std::path::PathBuf;
use std::process::Command;

fn card(id: &str) -> String {
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("../../data/examples/cod/cod-{id}.cif"));
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(["read", file.to_str().unwrap()]).output().expect("antza runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The number after `"key":` in the block that follows `"block":{` (or in the whole card when block is empty).
fn field(card: &str, block: &str, key: &str) -> String {
    let s = if block.is_empty() { card } else { &card[card.find(&format!("\"{block}\":{{")).expect("block")..] };
    let v = &s[s.find(&format!("\"{key}\":")).expect("key") + key.len() + 3..];
    v[..v.find([',', '}']).unwrap()].to_string()
}

#[test]
fn declared_and_found_agree_after_rule_one() {
    let c = card("2018578");
    assert_eq!(field(&c, "declared", "number"), "179", "{c}");
    assert_eq!(field(&c, "found", "number"), "179", "{c}");
}

#[test]
fn the_card_reports_its_facts() {
    let c = card("2243276");
    assert_eq!(field(&c, "declared", "number"), "155", "{c}");
    assert_eq!(field(&c, "declared", "ops"), "18", "{c}");
    assert_eq!(field(&c, "", "rows"), "7", "{c}");
    let close: f64 = field(&c, "", "closest_any").parse().unwrap();
    assert!(close > 0.0, "{c}");
}
