# Data deposit: the certified checker paper (records)

The records behind the counts of the paper on Antza's certificate checker, deposited with release 0.9.3. The checker
and the tables it checks are the rest of this repository; this folder holds what the release did not: the scan's
certificates and its selection, the structure sample's completeness record and outputs, the reruns of the checker at
the commit the paper describes, and the replay records of the chains.

Every file is listed with its SHA-256 in `SHA256SUMS` (`shasum -a 256 -c SHA256SUMS` in this folder). `DEPOSIT.json`
gives the counts, the commits and each file's SHA-256.

## What is here

- `scan/certs/part-0001.json` … `part-0007.json`: the 34 723 step certificates the scan of the Crystallography Open
  Database emitted (format `antza-cert/2`), byte for byte as the scan wrote them. `scan/summary.json`: the scan's
  summary (engine version, start, counts, the checker's verdict on every certificate).
- `scan/selection.tsv`: the 26 101 COD entries the scan read, one per line: the COD identifier and path, the selection
  flags and space group, the formula, the entry's COD revision and date (from its header) and the SHA-256 of the file
  read, and the scan's status for it. `scan/selection-rules.json`: the selection's stages and counts.
- `sample/complete-record.json`: the completeness record of the structure sample (1 893 of 1 893 lists of
  k-supergroups over 631 structures, 594 of 594 non-polar and 37 of 37 polar structures, 4 436 of 4 436 candidate
  certificates), byte for byte. `sample/candidate-certificates.json`: the candidates' certificates it names.
- `sample/outputs/0001.json` … `0631.json`: the engine's 631 outputs the record read. One field is changed: `file`,
  which held a local path, now holds the SHA-256 of the input file. `sample/outputs.tsv` gives each output's SHA-256
  as emitted (from which the record's `outputs_digest` is recomputed: SHA-256 of the lines «name TAB sha256» in name
  order) and as deposited, and the input's SHA-256.
- `sample/inputs-sha256.txt`: the SHA-256 of the sample's 656 byte-distinct input structure files. The files
  themselves are not released. `sample/summary.json`: the sample's summary, its file names replaced by their SHA-256.
- `reruns/`: the reruns at the described commit: the clean build's ledgers and the 24 `check-exact` commands with
  their output (`reruns/a/`), every number's derivation (`variables.json`), the worked example; the rebuilt checker's census, the reruns of the tables and of the scan's
  certificates with their distinct parsed claims, the size of the development (`reruns/b/`).
- `replay/`: the comparison of the 1 760 chains recomputed with release 0.9.1 (`compare.json`, `changed36.json`, as
  first recorded: 36 changed), the same comparison recomputed against the reference commit's chains
  (`compare-at-reference.json`: 35 of 1 760 changed at each strain, one entry leaving the changed list; it names both
  commits and the SHA-256 of every input), and the engine replays of 0.9.1 and 0.9.2 (30 sampled chains each, seed
  20261210).
- `rerun-0.9.3.json`: this release's checker on the files above: every scan certificate, every candidate certificate
  and the 631 deposited outputs, with the counts equal to the record's.

## Checking

With the checker built (`make lean`):

    lean/.lake/build/bin/antzalean certs data/paper-l/scan/certs/part-0001.json      # and the other six
    lean/.lake/build/bin/antzalean certs data/paper-l/sample/candidate-certificates.json
    lean/.lake/build/bin/antzalean supergroups-complete data/paper-l/sample/outputs/0001.json …   # in batches

## Licence

The records are results of this work, under CC BY 4.0 (`LICENSE-DATA.md`). COD entries are in the public domain; only
their identifiers, revisions and digests are listed here. The code that made them is under MIT OR Apache-2.0.
