//! N72, `antza evidence FILE` on 30 COD entries (CC0, the COD's terms: S32), chosen to cover what the card reads: powder
//! data, files without any s.u., with all of them and with some, hydrogens and riding hydrogens, shared and partly
//! occupied sites, disorder groups, no displacement parameters, large asymmetric units, no temperature, no R factor,
//! embedded reflections (tests/data/evidence/categories.json; drawn with seed 20261201 from the sample and the whole
//! COD). Each card was checked: against ecosystem/tools/evidence.py (the script it replaces) on the fifteen fields they
//! share, agreeing on 24 files, and by hand on the other six (three dummy atoms the engine leaves out; three free
//! coordinates printed at a multiple of 1/24 without an s.u., which the script took for fixed and the site symmetry
//! leaves free: 1008599 in I4/mmm, 1527985 in P4/mbm, 1532123 in P-1), and on the raw files of 4133984 (R factor,
//! parameters, reflections, temperature, embedded hkl), 7721137 (disorder group −1, four half-occupied atoms) and
//! 1000452 (its «dum» hydrogen) (L137).

use std::path::PathBuf;
use std::process::Command;

fn card(id: &str) -> String {
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("tests/data/evidence/cod-{id}.cif"));
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(["evidence", file.to_str().unwrap()]).output().expect("antza runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The value after the first `"key":` of the card (before the atoms).
fn field(card: &str, key: &str) -> String {
    let head = &card[..card.find("\"atoms\":").unwrap_or(card.len())];
    let v = &head[head.find(&format!("\"{key}\":")).unwrap_or_else(|| panic!("{key} in {card}")) + key.len() + 3..];
    v[..v.find([',', '}']).unwrap()].trim_matches('"').to_string()
}

const KEYS: [&str; 9] = ["sites", "coords", "free_coords", "free_with_su", "adp_sites", "partial_sites", "shared_sites", "disorder_sites", "hydrogens"];

#[rustfmt::skip]
const EXPECTED: [(&str, [usize; 9], bool, bool); 30] = [
    ("1000452", [5, 15, 6, 5, 0, 0, 0, 0, 0], false, false), // partial_su
    ("1001798", [10, 30, 8, 5, 0, 7, 2, 0, 0], false, false), // shared
    ("1001859", [9, 27, 18, 18, 0, 2, 0, 0, 0], false, false), // no_adp
    ("1006153", [6, 18, 3, 3, 0, 2, 1, 0, 0], false, false), // full_su
    ("1006189", [7, 21, 11, 11, 0, 5, 1, 0, 0], false, false), // full_su
    ("1008599", [8, 24, 8, 7, 0, 2, 0, 0, 2], false, false), // hydrogens
    ("1008617", [3, 9, 3, 3, 0, 2, 0, 0, 1], false, false), // no_adp
    ("1010099", [6, 18, 15, 0, 0, 5, 0, 0, 0], false, false), // random
    ("1010484", [2, 6, 1, 0, 0, 0, 0, 0, 0], false, false), // hydrogens
    ("1502675", [8, 24, 24, 15, 8, 0, 0, 0, 3], false, false), // partial_su
    ("1505695", [30, 90, 85, 85, 30, 25, 1, 0, 12], true, true), // powder
    ("1509534", [3, 9, 0, 0, 3, 2, 1, 0, 0], false, false), // partial_occ
    ("1510337", [5, 15, 2, 0, 5, 3, 2, 0, 0], false, false), // no_su
    ("1511335", [10, 30, 21, 0, 10, 4, 0, 0, 0], false, false), // mineral_like_no_R
    ("1521144", [6, 18, 12, 0, 6, 0, 0, 0, 0], false, false), // no_su
    ("1522566", [3, 9, 0, 0, 3, 2, 1, 0, 0], false, false), // random
    ("1524711", [2, 6, 0, 0, 2, 2, 1, 0, 0], false, false), // shared
    ("1525720", [9, 27, 17, 0, 9, 5, 4, 0, 0], false, false), // partial_occ
    ("1525801", [69, 207, 207, 0, 69, 0, 0, 0, 0], false, false), // big
    ("1526519", [14, 42, 42, 0, 14, 0, 0, 0, 0], false, false), // random
    ("1527985", [5, 15, 7, 0, 5, 4, 0, 0, 0], false, false), // no_T
    ("1528475", [7, 21, 9, 0, 7, 2, 0, 0, 2], false, false), // random
    ("1528549", [4, 12, 4, 0, 4, 2, 1, 0, 0], false, false), // random
    ("1529500", [11, 33, 22, 22, 11, 6, 6, 0, 0], true, false), // powder
    ("1529734", [4, 12, 4, 0, 4, 3, 1, 0, 0], false, false), // random
    ("1529834", [6, 18, 13, 0, 6, 0, 0, 0, 0], false, false), // no_T
    ("1532123", [120, 360, 324, 0, 120, 40, 4, 0, 48], false, false), // big
    ("1533771", [6, 18, 8, 0, 6, 0, 0, 0, 0], false, false), // mineral_like_no_R
    ("4133984", [13, 39, 29, 29, 13, 0, 0, 0, 0], false, true), // hkl_embedded
    ("7721137", [27, 81, 81, 81, 27, 4, 0, 4, 0], false, false), // disorder
];

#[test]
fn thirty_cards_as_checked() {
    for (id, counts, powder, hkl) in EXPECTED {
        let c = card(id);
        for (k, v) in KEYS.iter().zip(counts) {
            assert_eq!(field(&c, k), v.to_string(), "{id} {k}: {c}");
        }
        assert_eq!(field(&c, "method") == "powder", powder, "{id} method");
        assert_eq!(field(&c, "hkl_embedded"), hkl.to_string(), "{id} hkl_embedded");
    }
}

#[test]
fn a_free_coordinate_printed_at_a_special_value_is_free() {
    // D2 at (0.781, 0.75, 0) in I4/mmm is on 16l (x, y, 0): y free, printed without an s.u. (the authors held it)
    let c = card("1008599");
    assert_eq!(field(&c, "free_coords"), "8", "{c}");
    assert_eq!(field(&c, "free_without_su"), "1", "{c}");
    // Fe3 at (0.3231, 0.8231, 0.25) in P4/mbm is on 8k (x, x+1/2, z): z free
    let c = card("1527985");
    assert!(c.contains("\"label\":\"Fe3\",\"element\":\"Fe\",\"xyz\":[0.3231,0.8231,0.25],\"su\":[null,null,null],\"free\":[true,true,true]"), "{c}");
}

#[test]
fn dummy_atoms_are_left_out_and_said() {
    let c = card("1000452");
    assert_eq!(field(&c, "sites"), "5", "{c}");
    assert!(c.contains("dummy atom(s) (calc flag dum) left out"), "{c}");
}

#[test]
fn embedded_reflections_and_refinement_facts() {
    let c = card("4133984");
    assert_eq!(field(&c, "hkl_embedded"), "true");
    assert_eq!(field(&c, "R_gt"), "0.0241");
    assert_eq!(field(&c, "n_params"), "85");
    assert_eq!(field(&c, "n_refl"), "3730");
    assert_eq!(field(&c, "T"), "100");
}
