# Antza

An open symmetry engine for pseudosymmetry and symmetry modes, with its group theory checked by the Lean proof
assistant. Antza (Basque: *likeness*, a structure's likeness to a higher symmetry) finds the supergroups a crystal
structure lies close to, and writes every group-theoretical answer as a certificate that an independent checker,
written and proved in Lean, accepts or refuses.

This repository holds the trust core:

- `crates/exact`: exact arithmetic for crystallographic operations (integer rotations, translations in seventy-seconds).
- `crates/group`: space groups and their subgroup and supergroup relations, in exact arithmetic.
- `crates/cert`: the certificates the engine writes.
- `crates/find`: the search for supergroups consistent with a structure (with `moyo` and `nalgebra`).
- `lean/`: the Lean 4 library `Antza` and its checker `antzalean` (Lean's core only; claimed theorems carry no `sorry`
  and no `native_decide`), and `lean/bridge/`, which proves the library's groups and indices are Mathlib's.

The command line `antza` (the chain of supergroups, the displacement method, the loop and the symmetry modes) will join
when its last private dependency is released.

## Build and check

    make test     # the Rust libraries' tests
    make lean     # build the Lean library and its checker
    make bridge   # the Mathlib bridge (downloads Mathlib's cache, several GB)

Rust stable and the Lean toolchain named in `lean/lean-toolchain` (installed by `elan`) are required.

## Licence and citation

Code: MIT OR Apache-2.0, at your choice (`LICENSE-MIT`, `LICENSE-APACHE`). Derived data: CC BY 4.0
(`LICENSE-DATA.md`). Please cite Antza as `CITATION.cff` says, and the papers that report the results you use (in
preparation).
