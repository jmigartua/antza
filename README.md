# Antza

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25118601.svg)](https://doi.org/10.5281/zenodo.25118601)

An open symmetry engine for pseudosymmetry and symmetry modes, with its group theory checked by the Lean proof
assistant. Antza (Basque: *likeness*, a structure's likeness to a higher symmetry) finds the supergroups a crystal
structure lies close to, measures the displacements that would reach each of them, follows the chain up to the
aristotype, decomposes the distortion into symmetry modes, and writes every group-theoretical answer as a certificate
that an independent checker, written and proved in Lean, accepts or refuses.

Research software, offline and local: nothing is sent anywhere.

## What is here

- `crates/exact`: exact arithmetic for crystallographic operations (integer rotations, translations in seventy-seconds).
- `crates/group`: space groups and their subgroup and supergroup relations, in exact arithmetic.
- `crates/cert`: the certificates the engine writes.
- `crates/find`: the search for supergroups consistent with a structure (with `moyo` and `nalgebra`).
- `crates/crystal`: the 530 settings and their operators, Wyckoff positions, the CIF reader, structures, scattering and
  the table-free symmetry-mode decomposition, taken from the diff-ref-struct core (`crates/crystal/PROVENANCE.md`).
- `crates/cli`: the command line `antza` (`antza chain`, `supergroups`, `displace-to`, `loop`, `modes`, `significance`,
  `fcalc` and the rest; `antza glossary` lists them). Every answer is a JSON card.
- `lean/`: the Lean 4 library `Antza` and its checker `antzalean` (Lean's core only; claimed theorems carry no `sorry`
  and no `native_decide`), and `lean/bridge/`, which proves the library's groups and indices are Mathlib's.
- `data/`: the computed tables and certificates (the 530 groups, inclusions, normalisers, maximal subgroups, domains),
  the examples the tests read, oracle records from GAP's Cryst and spglib, and `data/lgpl/` (below).
- `data/paper-l/`: the data deposit of the paper on the certificate checker: the scan's step certificates and the COD
  entries it read (revisions and digests), the structure sample's completeness record and outputs, the reruns of the
  checker and the replay records (`data/paper-l/README.md`).
- `mcp/`: a server through which a language model asks the engine instead of computing symmetry itself.
- `timings/`: the script that times the Lean build and the checker against the engine (below, «Timings»).

## Build and check

    make test      # the Rust tests
    make lean      # build the Lean library and its checker
    make check     # the checker run on the shipped tables and certificates (it refuses mutated ones)
    make bridge    # the Mathlib bridge (downloads Mathlib's cache, several GB)

Rust stable (1.80 or later) and the Lean toolchain named in `lean/lean-toolchain` (installed by `elan`) are required.

A few tests compare the engine with reference files that are not distributed here: outputs of the Bilbao
Crystallographic Server saved by hand, and reference files of diff-ref-struct (ISODISTORT's and AMPLIMODES's outputs for
the course cases, FullProf's tutorials; the environment variable `ANTZA_DRS` names the folder of a diff-ref-struct
checkout). Without those files these tests say so and return; they pass in the authors' repository.

## Verify, do not trust

Every group-theoretical claim the engine makes (an inclusion, an index, a normaliser, a transformation) is written as a
certificate, and `antzalean` checks it with a checker proved correct in Lean, independently of the Rust that found it:

    lean/.lake/build/bin/antzalean certs data/inclusions.json

## PSEUDO's layout, Python, and the browser

`antza pseudo FILE` gives the Bilbao Crystallographic Server's PSEUDO as Antza computes it, in PSEUDO's own tables:
FILE is PSEUDO's text (its BCS format) or a CIF; `--to G 'P;p'` is its option 3, one supergroup. On every saved PSEUDO
result it was compared with, the cases agree; for polar structures they agree at PSEUDO's own origin, where Antza's
origin is the exact minimax and its largest displacement is never larger.

`python/` is the Python package (`pip install` the wheel `maturin build` makes): `antza.chain(...)`, `antza.pseudo(...)`,
`antza.displace_to(...)` and the rest return the engine's cards as dicts, computed in process.

`web/` is the browser page: the engine built to WebAssembly (`wasm-pack build --target web --out-dir site/pkg`), run in
a worker; a structure dropped in, the PSEUDO search, the chain or the structure's group computed on the reader's own
computer, nothing sent.

## A benchmark, and replays of the papers

`data/benchmark/cod-transitions/` is a public test set for any method that predicts, from a structure alone, whether
it transforms on heating to a higher space-group type: 1 760 entries of the Crystallography Open Database (transitions
and controls), split by compound, with a scorer that needs only Python (`score.py`) and Antza's own score as the
reference.

`replay/engine_replay.py` recomputes a seeded sample of the chains paper A reports and compares them node for node with
the published ones; the CI runs it on every tag, so that a change that would move a published number is seen at once.

## Timings

On every published release the `timings` workflow measures, on standard GitHub runners (Linux, and macOS), the Lean
library and its checker built from clean, module by module, and every checker family on its shipped inputs, with the
engine command that wrote each input where there is one: five runs each after a warm-up, wall time, CPU time
(user + sys) and peak memory, and the runner's CPU model and core count. The record, `timings-<version>.json`, is
uploaded with the workflow's run. The same script runs anywhere:

    python3 timings/antza_timings.py run --tree . --build-engine --out-dir .

## Licence and citation

Code: MIT OR Apache-2.0, at your choice (`LICENSE-MIT`, `LICENSE-APACHE`). Derived data: CC BY 4.0 (`LICENSE-DATA.md`).
The files under `data/lgpl/` are tables of CrysFML (J. Rodríguez-Carvajal, ILL) under their own licence, the GNU LGPL
version 3, read at run time and not compiled in (`data/lgpl/README.md`). Third-party notices: `NOTICE`.

Antza is archived by Zenodo: every version at [doi:10.5281/zenodo.25118601](https://doi.org/10.5281/zenodo.25118601)
(the concept DOI, which resolves to the latest), 0.9.1 at
[doi:10.5281/zenodo.25118602](https://doi.org/10.5281/zenodo.25118602), 0.9.2 at
[doi:10.5281/zenodo.25184023](https://doi.org/10.5281/zenodo.25184023), 0.9.3 at
[doi:10.5281/zenodo.25211651](https://doi.org/10.5281/zenodo.25211651) and 0.9.4 at
[doi:10.5281/zenodo.25224576](https://doi.org/10.5281/zenodo.25224576). Please cite Antza as `CITATION.cff` says, with
the version you used, and the papers that report the results you use (in preparation).
