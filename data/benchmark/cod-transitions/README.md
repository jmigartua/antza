# COD transitions: a benchmark for predicting structural phase transitions on heating

**The task.** From the low-temperature crystal structure alone, score how likely the structure is to transform on
heating to a higher space-group type. A method is judged by how well its score separates the **transitions** (entries of
a compound whose space-group type changes to a proper supergroup type at a higher temperature, as the Crystallography
Open Database itself records) from the **controls** (entries of compounds measured at two or more temperatures without
a change of type).

**The data** (`entries.csv`, 1760 entries of 667 compounds): the COD id of the
low-temperature entry, the label (1 transition, 0 control), the compound (element fractions to three decimals), the
split (`choose` or `held`), and for a transition its high-temperature partner, the two type numbers and the two
temperatures. Built from the COD's metadata (28 November 2026; ambient pressure; two entries at least 10 K apart with
volumes per atom within 8 %) as paper A describes, after leaving out the entries the engine could not read or read in
another type than the file declares. The split is by compound, frozen with the SHA-256 of its canonical form
(`c221591c02e9c382084fdc73587ae631d6e71769fb48fa79a09d2090ee23ab44`): choose your settings on `choose`,
report once on `held` (897 entries).

**The measure** (`score.py`, standard library only): the area under the ROC curve on the held-out half, P(transition
scored likelier than a control) + ½ P(tie), with the 95 % percentile interval of 2 000 resamples of compounds with their
entries (seed 20261209). An entry without a score is the least likely.

    python3 score.py my-scores.csv                     # lower = likelier (a displacement)
    python3 score.py my-scores.csv --higher-is-likelier

**The reference** (`reference-antza.csv`): Antza's chosen score, the mean displacement to the nearest supergroup at a
strain tolerance of 0.06, infinite where no supergroup lies within 1 Å, gives AUC
**0.807 (0.743–0.872)** on the held-out half, as paper A reports.

**Licence and citation.** CC BY 4.0. The COD entries are in the public domain (CC0); cite the COD (Gražulis et al.
2009, 2012) and paper A, which defines the ground truth and its split. The entries' CIFs are fetched from
https://www.crystallography.net/cod/ by id.
