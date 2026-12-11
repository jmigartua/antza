# The course's examples

Structures from Josu M. Igartua's course on symmetry modes (UM6P, 2024), the cases the engine's loop was first checked
on (Josu, 10 December 2026: «yes, include the course's examples»). Structures only: no diffraction pattern and no
output of another program is kept here.

- `sr2scsbo6/input_caseA_parent_Fm-3m.cif`, `sr2scsbo6/input_caseA_distorted_P21n.cif`: Sr₂ScSbO₆, the Fm-3m parent
  (a = 8.087481 Å; Sb 4a, Sc 4b, Sr 8c, O 24e) and the 300 K P2₁/n structure, Sb at the origin, as diff-ref-struct wrote
  them on 15 October 2026 from the course's case A (its `manuals/bcs/isodistort/`, byte for byte).
- `../la2comno6/`: La₂CoMnO₆ at 300 K (P2₁/n) and 500 K (R-3), refined by modes in diff-ref-struct from the course's
  FullProf files.

The outputs of ISODISTORT and AMPLIMODES on these cases, and the refinement's own files, stay in the authors'
repositories as oracle records; the tests that compare with them say so when those files are absent.
