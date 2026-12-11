# Provenance of antza-crystal (written by ecosystem/tools/crystal_vendor.py; do not edit)

Origin: diff-ref-struct's core, `core/src/`, commit `a0b7c9b10f298d7323b3a2c9aefb67f54b9020da` (diff-ref-struct 0.82.0; the same files as at
`83a8714f`, the commit the command line's provenance string named). Decision D30 (10 December 2026): the modules the
`antza` command line uses, under Antza's licence (MIT OR Apache-2.0), Josu M. Igartua being their author; at R12
diff-ref-struct depends on this crate. Not checked against the origin: `lib.rs`, `scattering_table.rs`, `sg_fullprof.rs`
(the loaders of the LGPL tables, written here).

Third-party data: `sgtable.rs` and `wyckoff_table.rs` were generated from spglib's tables (BSD-3-Clause, by their own
headers); the files under `data/lgpl/` are CrysFML's tables (J. Rodríguez-Carvajal, ILL; LGPL-3), read at run time,
not compiled in (D31).

`make crystal-check` (or `python3 ecosystem/tools/crystal_vendor.py check`) re-derives every file below from the origin
and compares it byte for byte.

| File | How | Origin | Origin SHA-256 | File SHA-256 |
|---|---|---|---|---|
| `crates/crystal/src/cell.rs` | copy | `core/src/cell.rs` | `442380030e0bb44c` | `442380030e0bb44c` |
| `crates/crystal/src/cif.rs` | copy | `core/src/cif.rs` | `a073573d277f34b9` | `a073573d277f34b9` |
| `crates/crystal/src/isodistort.rs` | copy | `core/src/isodistort.rs` | `49b8a0c2f1e346d8` | `49b8a0c2f1e346d8` |
| `crates/crystal/src/lsq.rs` | excerpt, lines 854–1082 | `core/src/lsq.rs` | `0db45ed112292186` | `d72f08e7486bba6a` |
| `crates/crystal/src/mat3.rs` | copy | `core/src/mat3.rs` | `6249b82065553a3b` | `6249b82065553a3b` |
| `crates/crystal/src/mode_decomposition.rs` | copy | `core/src/mode_decomposition.rs` | `1adcba9bb2e65ea4` | `1adcba9bb2e65ea4` |
| `crates/crystal/src/modes.rs` | copy without lines 269–285 | `core/src/modes.rs` | `7640594ccda761b5` | `ac068541080d850d` |
| `crates/crystal/src/scattering.rs` | copy | `core/src/scattering.rs` | `9146ae367ff91ba6` | `9146ae367ff91ba6` |
| `crates/crystal/src/sgtable.rs` | copy | `core/src/sgtable.rs` | `834f351f4207bd1b` | `834f351f4207bd1b` |
| `crates/crystal/src/site.rs` | copy | `core/src/site.rs` | `23cb2f0fa677be6b` | `23cb2f0fa677be6b` |
| `crates/crystal/src/spacegroup.rs` | copy | `core/src/spacegroup.rs` | `42fb3c8dc1c4b1c4` | `42fb3c8dc1c4b1c4` |
| `crates/crystal/src/structure_factor.rs` | copy | `core/src/structure_factor.rs` | `0c2c53ec2d2fe3a3` | `0c2c53ec2d2fe3a3` |
| `crates/crystal/src/symop.rs` | copy | `core/src/symop.rs` | `d5aaf11c27994770` | `d5aaf11c27994770` |
| `crates/crystal/src/wyckoff_table.rs` | copy | `core/src/wyckoff_table.rs` | `771197a45983f651` | `771197a45983f651` |
| `data/lgpl/crysfml_anodes.tsv` | table ANODES, literal texts | `core/src/scattering_table.rs` | `d3d326b97ee2a90b` | `53713d8c91797342` |
| `data/lgpl/crysfml_anomalous.tsv` | table ANOMALOUS, literal texts | `core/src/scattering_table.rs` | `d3d326b97ee2a90b` | `33278d2dd9e15d00` |
| `data/lgpl/crysfml_fullprof_symbols.tsv` | table FULLPROF_SYMBOLS, literal texts | `core/src/sg_fullprof.rs` | `6d6ef33e1356893f` | `948222a84f7fe27f` |
| `data/lgpl/crysfml_neutron_b.tsv` | table NEUTRON_B, literal texts | `core/src/scattering_table.rs` | `d3d326b97ee2a90b` | `26f22fd7fce8eeef` |
| `data/lgpl/crysfml_xray_form.tsv` | table XRAY_FORM, literal texts | `core/src/scattering_table.rs` | `d3d326b97ee2a90b` | `e8327d71a7a301eb` |
