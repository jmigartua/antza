import AntzaBridge
/-! The bridge's ledger: the axioms of each theorem. Mathlib's own are Lean's three (propext, Classical.choice,
Quot.sound); no `sorry`, no `native_decide`. -/
open Antza.Bridge
#print axioms det_mul
#print axioms rinv_mul
#print axioms det_rinv
#print axioms opInv_mul
#print axioms uni_of_mem
#print axioms card_toSubgroup
#print axioms checkSub_relIndex
