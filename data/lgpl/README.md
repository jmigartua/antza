# CrysFML's tables (LGPL-3)

These five files hold tables of CrysFML, the crystallographic library of FullProf (J. Rodríguez-Carvajal, Institut
Laue-Langevin), which is distributed under the GNU Lesser General Public License, version 3 (`COPYING.LESSER`, which
builds on the GNU General Public License, version 3, `COPYING`). They are distributed here under that licence, not under
Antza's (decision D31, 10 December 2026).

| File | CrysFML's table (`Src/CFML_Scattering_Chemical_Tables.f90`, `Src/CFML_Symmetry_Tables.f90`) |
|---|---|
| `crysfml_xray_form.tsv` | `Xray_Form`: X-ray form factors, four Gaussians and a constant |
| `crysfml_anomalous.tsv` | `Anomalous_ScFac`: f′ and f″ at the Kα1 lines of Cr, Fe, Cu, Mo, Ag |
| `crysfml_neutron_b.tsv` | `Chem_Info` (`SctF`): neutron coherent scattering lengths |
| `crysfml_anodes.tsv` | `Xray_Wavelengths`: Kα1, Kα2 and Kβ of seven anodes |
| `crysfml_fullprof_symbols.tsv` | `Spgr_Info`: space-group symbols as FullProf writes them, with their Hall symbols |

They were taken from the copy at https://github.com/easyscience/crysfml (commit 8ed8670) by diff-ref-struct, whose
generated Rust tables they reproduce literal for literal (`ecosystem/tools/crystal_vendor.py`). Antza reads them at run
time (`crates/crystal/src/lgpl.rs`); they are not compiled into its programs, and any of them can be replaced by a file
of the same format. The licence texts here are the Free Software Foundation's, as GMP distributes them.
