import Antza.Op

/-!
# Sublattices

A sublattice of Z³ is given by a basis written as the columns of an integer matrix `H`. In Hermite normal form
(`isHNF`, the convention of `crates/exact`) it is upper triangular with a positive diagonal and each row reduced
right of the diagonal; its determinant is the index.

* `keptOk H R X`: the certificate that the rotation `R` keeps the lattice `H Z³`, with witness `X` such that
  `R H = H X`. Its meaning, `keptOk_sound`: for every integer vector `v`, `R (H v) = H (X v)`, a lattice vector again.
* `hnfCount n`: the matrices in Hermite form of determinant `n`, counted by enumeration. `hnfCount_eq_formula_le_64`: for every `n` up to
  64 the count equals the closed formula Σ_{d|n} d σ(d), checked by the kernel (`decide`), not by compiled code.
-/

namespace Antza

namespace M3

def isHNF (h : M3) : Bool :=
  h.a21 == 0 && h.a31 == 0 && h.a32 == 0 && 0 < h.a11 && 0 < h.a22 && 0 < h.a33 &&
  0 ≤ h.a12 && h.a12 < h.a11 && 0 ≤ h.a13 && h.a13 < h.a11 && 0 ≤ h.a23 && h.a23 < h.a22

theorem app_mul (a b : M3) (v : V3) : (a.mul b).app v = a.app (b.app v) := by
  obtain ⟨x, y, z⟩ := v
  simp only [mul, app, V3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

end M3

/-- The certificate that `R` keeps the lattice spanned by the columns of `H`: `H` in Hermite form and `R H = H X`. -/
def keptOk (H R X : M3) : Bool := H.isHNF && R.mul H == H.mul X

/-- `keptOk_sound`: an accepted certificate means `R` maps every lattice vector `H v` to the lattice vector `H (X v)`. -/
theorem keptOk_sound {H R X : M3} (h : keptOk H R X = true) : ∀ v : V3, R.app (H.app v) = H.app (X.app v) := by
  simp only [keptOk, Bool.and_eq_true, beq_iff_eq] at h
  intro v
  rw [← M3.app_mul, h.2, M3.app_mul]

/-- The divisors of `n` (for `n ≥ 1`). -/
def divisors (n : Nat) : List Nat := (List.range (n + 1)).filter (fun d => d > 0 && n % d == 0)

/-- The matrices in Hermite form of determinant `n`, counted by enumeration: a d f = n, b and c in 0..a, e in 0..d. -/
def hnfCount (n : Nat) : Nat :=
  ((divisors n).map fun a => ((divisors (n / a)).map fun d => a * a * d).sum).sum

/-- The closed formula Σ_{d|n} d σ(d) (OEIS A001001). -/
def sublatticeFormula (n : Nat) : Nat :=
  ((divisors n).map fun d => d * (divisors d).sum).sum

/-- `hnfCount_eq_formula_le_64`: the enumeration and the closed formula agree for every index up to 64, checked by the kernel. -/
theorem hnfCount_eq_formula_le_64 :
    ((List.range 65).drop 1).all (fun n => hnfCount n == sublatticeFormula n) = true := by
  decide

end Antza
