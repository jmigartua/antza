//! D31: CrysFML's tables read from data/lgpl/ hold what diff-ref-struct's generated source held: the declared lengths
//! of its arrays and entries copied here from that source (commit a0b7c9b1), first, last and one with an escape.
use antza_crystal::scattering_table::{ANODES, ANOMALOUS, NEUTRON_B, XRAY_FORM};
use antza_crystal::sg_fullprof::FULLPROF_SYMBOLS;

#[test]
fn lgpl_tables() {
    assert_eq!((XRAY_FORM.len(), ANOMALOUS.len(), NEUTRON_B.len(), ANODES.len(), FULLPROF_SYMBOLS.len()), (214, 98, 108, 7, 612));
    assert_eq!(XRAY_FORM[0], ("h", 1, [0.493002, 0.322912, 0.140191, 0.040810], [10.510900, 26.125700, 3.142360, 57.799698], 0.003038));
    assert_eq!(XRAY_FORM[213], ("d", 1, [0.493002, 0.322912, 0.140191, 0.040810], [10.510900, 26.125700, 3.142360, 57.799698], 0.003038));
    assert_eq!(ANOMALOUS.iter().find(|e| e.0 == "bk").unwrap().1, [-14.827, -10.539, -6.498, -7.990, -7.485]);
    assert_eq!(NEUTRON_B[0], ("H", 1, -0.3739));
    assert_eq!(ANODES[2], ("CU", 1.54059, 1.54431, 1.39220));
    assert_eq!(FULLPROF_SYMBOLS[0], (1, "P 1", "P 1"));
    assert!(FULLPROF_SYMBOLS.contains(&(150, "P 3 2 1", "P 3 2\"")));
}
