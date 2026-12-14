import Antza.Lattice
import Antza.Transform
import Antza.Generate

namespace Antza

/-- Every matrix in Hermite form of determinant `n`: a d f = n, b and c in 0..a, e in 0..d (columns are the basis). -/
def hnfList (n : Nat) : List M3 :=
  (divisors n).flatMap fun a => (divisors (n / a)).flatMap fun d =>
    (List.range a).flatMap fun (b : Nat) => (List.range a).flatMap fun (c : Nat) => (List.range d).map fun (e : Nat) =>
      (⟨(a : Int), (b : Int), (c : Int), 0, (d : Int), (e : Int), 0, 0, ((n / a / d : Nat) : Int)⟩ : M3)

theorem mem_divisors {d n : Nat} : d ∈ divisors n ↔ d < n + 1 ∧ 0 < d ∧ n % d = 0 := by
  simp [divisors, List.mem_filter, List.mem_range, Nat.pos_iff_ne_zero]

theorem det_upper (h : M3) (h21 : h.a21 = 0) (h31 : h.a31 = 0) (h32 : h.a32 = 0) :
    h.det = h.a11 * h.a22 * h.a33 := by
  simp only [M3.det, h21, h31, h32]; grind

/-- `hnfList_complete` (the enumeration is complete): every matrix in Hermite form of determinant `n` is in `hnfList n`. -/
theorem hnfList_complete {n : Nat} {h : M3} (hh : h.isHNF = true) (hd : h.det = (n : Int)) : h ∈ hnfList n := by
  simp only [M3.isHNF, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h21, h31⟩, h32⟩, p1⟩, p2⟩, p3⟩, b0⟩, b1⟩, c0⟩, c1⟩, e0⟩, e1⟩ := hh
  rw [det_upper h h21 h31 h32] at hd
  obtain ⟨a11, a12, a13, a21, a22, a23, a31, a32, a33⟩ := h
  simp only at h21 h31 h32 p1 p2 p3 b0 b1 c0 c1 e0 e1 hd ⊢
  subst h21 h31 h32
  obtain ⟨a, rfl⟩ : ∃ a : Nat, a11 = a := ⟨a11.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  obtain ⟨d, rfl⟩ : ∃ d : Nat, a22 = d := ⟨a22.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  obtain ⟨f, rfl⟩ : ∃ f : Nat, a33 = f := ⟨a33.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b : Nat, a12 = b := ⟨a12.toNat, (Int.toNat_of_nonneg b0).symm⟩
  obtain ⟨c, rfl⟩ : ∃ c : Nat, a13 = c := ⟨a13.toNat, (Int.toNat_of_nonneg c0).symm⟩
  obtain ⟨e, rfl⟩ : ∃ e : Nat, a23 = e := ⟨a23.toNat, (Int.toNat_of_nonneg e0).symm⟩
  have hn : a * d * f = n := by exact_mod_cast hd
  have ha : 0 < a := by omega
  have hdpos : 0 < d := by omega
  have hf : 0 < f := by omega
  have hna : n / a = d * f := by rw [← hn, Nat.mul_assoc, Nat.mul_div_cancel_left _ ha]
  have hnad : n / a / d = f := by rw [hna, Nat.mul_div_cancel_left _ hdpos]
  have hdf : 0 < d * f := Nat.mul_pos hdpos hf
  unfold hnfList
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, mem_divisors]
  refine ⟨a, ⟨?_, ha, ?_⟩, d, ⟨?_, hdpos, ?_⟩, b, by omega, c, by omega, e, by omega, ?_⟩
  · have : a ≤ n := by rw [← hn, Nat.mul_assoc]; exact Nat.le_mul_of_pos_right a hdf
    omega
  · rw [← hn, Nat.mul_assoc, Nat.mul_mod_right]
  · have : d ≤ d * f := Nat.le_mul_of_pos_right d hf
    omega
  · rw [hna, Nat.mul_mod_right]
  · rw [hnad]

theorem divExact_some {m X : M3} {k : Int} (h : M3.divExact m k = some X) : k ≠ 0 ∧ m = M3.smul k X := by
  unfold M3.divExact at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc
    refine ⟨hk, ?_⟩
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := m
    simp only [M3.smul, M3.mk.injEq] at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
    exact ⟨(Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h1)).symm, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h2)).symm,
      (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h3)).symm, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h4)).symm,
      (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h5)).symm, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h6)).symm,
      (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h7)).symm, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h8)).symm,
      (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h9)).symm⟩
  · simp at h

theorem divExact_of {m X : M3} {k : Int} (hk : k ≠ 0) (h : m = M3.smul k X) : M3.divExact m k = some X := by
  subst h
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := X
  simp [M3.divExact, M3.smul, hk, Int.mul_emod_right, Int.mul_ediv_cancel_left]

/-- `R` keeps the lattice of the columns of `S`: adj S · R · S divisible by det S (the witness X is the quotient). -/
def keptBy (S R : M3) : Bool := (M3.divExact ((S.adj.mul R).mul S) S.det).isSome

/-- `keptBy_iff`: `keptBy` says exactly that an integer witness exists, `R S = S X` (S of nonzero determinant). -/
theorem keptBy_iff {S R : M3} (hD : S.det ≠ 0) : keptBy S R = true ↔ ∃ X : M3, R.mul S = S.mul X := by
  unfold keptBy
  constructor
  · intro h
    obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_, hY⟩ := divExact_some hX
    refine ⟨X, M3.smul_cancel hD ?_⟩
    calc M3.smul S.det (R.mul S) = ((M3.smul S.det M3.one).mul R).mul S := by
          rw [M3.smul_mul, M3.smul_mul, M3.one_mul]
      _ = ((S.mul S.adj).mul R).mul S := by rw [M3.mul_adj]
      _ = S.mul ((S.adj.mul R).mul S) := by simp only [M3.mul_assoc]
      _ = S.mul (M3.smul S.det X) := by rw [hY]
      _ = M3.smul S.det (S.mul X) := by rw [M3.mul_smul]
  · rintro ⟨X, hX⟩
    refine Option.isSome_iff_exists.mpr ⟨X, divExact_of hD ?_⟩
    calc (S.adj.mul R).mul S = S.adj.mul (R.mul S) := by rw [M3.mul_assoc]
      _ = S.adj.mul (S.mul X) := by rw [hX]
      _ = (S.adj.mul S).mul X := by rw [M3.mul_assoc]
      _ = M3.smul S.det X := by rw [M3.adj_mul, M3.smul_mul, M3.one_mul]

theorem isHNF_det_pos {S : M3} (h : S.isHNF = true) : 0 < S.det := by
  simp only [M3.isHNF, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h21, h31⟩, h32⟩, p1⟩, p2⟩, p3⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  rw [det_upper S h21 h31 h32]
  exact Int.mul_pos (Int.mul_pos p1 p2) p3

/-- The completeness certificate for one group's rotations `rots` and one index `n`: the engine's list `E` of kept
sublattices equals Lean's own, the Hermite forms of determinant `n` (`hnfList`) that every rotation keeps. -/
def completeOk (rots E : List M3) (n : Nat) : Bool :=
  let L := (hnfList n).filter (fun S => rots.all (keptBy S))
  L.all (fun S => E.contains S) && E.all (fun S => L.contains S)

/-- `completeOk_sound`: an accepted completeness certificate means the engine's list holds every matrix in Hermite form of
determinant `n` whose lattice the rotations keep, and nothing else. That each lattice appears once in the list rests on the
classical uniqueness of the Hermite basis of a sublattice (Billiet and Rolley Le Coz 1980, Acta Cryst. A36, 242–248,
proved there with the off-diagonal residues centred on zero), which is not formalised here, nor are the existence of that
basis for every sublattice and the determinant being the index. The theorem fixes no basis: the sublattices are
those of the ℤ³ of the basis the rotations are written in. Given a centred setting's conventional rotations that ℤ³ is
not the translation lattice L (DOM-1); `completePrimOk_sound` (Primitive.lean) applies this certificate in a basis of L. -/
theorem completeOk_sound {rots E : List M3} {n : Nat} (h : completeOk rots E n = true) :
    (∀ S : M3, S.isHNF = true → S.det = n → (∀ R ∈ rots, ∃ X, R.mul S = S.mul X) → S ∈ E) ∧
    (∀ S ∈ E, S ∈ hnfList n ∧ ∀ R ∈ rots, ∃ X, R.mul S = S.mul X) := by
  simp only [completeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_filter] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · intro S hS hd hk
    have hD : S.det ≠ 0 := by have := isHNF_det_pos hS; omega
    exact h1 S ⟨hnfList_complete hS hd, fun R hR => (keptBy_iff hD).mpr (hk R hR)⟩
  · intro S hS
    obtain ⟨hl, hall⟩ := h2 S hS
    refine ⟨hl, fun R hR => ?_⟩
    have hk := hall R hR
    by_cases hD : S.det = 0
    · exact absurd hk (by simp [keptBy, M3.divExact, hD])
    · exact (keptBy_iff hD).mp hk

end Antza
