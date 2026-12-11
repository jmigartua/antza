# Continuous replay

`engine_replay.py` recomputes a seeded sample of paper A's chains (`data/cod/n69/chains-0.06.jsonl`) with a build of
Antza and compares them node for node with the published ones. The CI runs it on every tag; run it by hand with

    python3 replay/engine_replay.py --n 30 --antza crates/target/release/antza

A difference means that a change moved a number a paper reports: it is recorded, not hidden, and the paper's version
DOI keeps the engine it used. The CIFs come from a local copy of the COD when there is one, else from the COD itself,
once, into `.replay-cache/`.
