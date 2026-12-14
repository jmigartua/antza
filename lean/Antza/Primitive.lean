import Antza.Complete

/-!
# Kept sublattices in a primitive basis (DOM-1, D43)

`completeOk` (T22) fixes no basis: it enumerates the Hermite forms of determinant `n` kept by the matrices it is given.
Given a setting's conventional rotations it speaks of the sublattices of the conventional Z³, which for the 230 centred
settings is not the translation lattice L. Here the same, unchanged certificate is applied in a basis of L itself:

* `Span (latticeGens cents)`: the lattice 72 L, spanned over ℤ by 72 eᵢ and the centring translations `cents` (all in
  seventy-seconds, the literal `72`, D16).
* `latticeOk M cents`: the columns of `M` lie in 72 ℤ³ + (0 or a centring), and every 72 eᵢ and every centring is an
  integer combination of the columns of `M`. `latticeOk_sound`: then the vectors `M w` (w integral) are exactly 72 L:
  `M = 72 P` with `P` a basis of L.
* `kept_transfer`: if `R M = M R′` (`R′ = P⁻¹ R P`) and det M ≠ 0, `R′` keeps `S Z³` iff `R` keeps `M S Z³`.
* `completePrimOk M cents rots E n`: `latticeOk`, every `R` keeps `M Z³` (its witness is `R′`), and `completeOk` on the
  `R′`. `completePrimOk_sound`: `E` holds exactly the Hermite forms `S` of determinant `n` with `M S` kept by every
  conventional rotation, i.e. the sublattices `P S Z³` of L of index `n` kept by the point group, each once.
* (iii) `crossOk M rotsP C k`: the conventional list `C` of index `m` equals, as lattices, the primitive enumeration of
  index `k = c m` restricted to `M S ∈ 72 ℤ³` (`P S` integral), divided by 72 (`crossOk_sound`).

That a Hermite basis exists for every sublattice (so that «each once» covers every lattice) is the classical step
DOM-3 names; it is used, not proved, here as in T22.
-/

namespace Antza

/-- The lattice spanned over ℤ by `gens`. -/
inductive Span (gens : List V3) : V3 → Prop
  | zero : Span gens ⟨0, 0, 0⟩
  | gen {g : V3} : g ∈ gens → Span gens g
  | add {u v : V3} : Span gens u → Span gens v → Span gens (V3.add u v)
  | sub {u v : V3} : Span gens u → Span gens v → Span gens (V3.sub u v)

/-- The generators of 72 L: 72 eᵢ and the centring translations (in seventy-seconds). -/
def latticeGens (cents : List V3) : List V3 := ⟨72, 0, 0⟩ :: ⟨0, 72, 0⟩ :: ⟨0, 0, 72⟩ :: cents

theorem Span.smul_nat {gens : List V3} {v : V3} (h : Span gens v) : ∀ k : Nat, Span gens (V3.smul (k : Int) v)
  | 0 => by
    have : V3.smul ((0 : Nat) : Int) v = ⟨0, 0, 0⟩ := by simp [V3.smul]
    rw [this]; exact Span.zero
  | k + 1 => by
    have : V3.smul ((k + 1 : Nat) : Int) v = V3.add (V3.smul (k : Int) v) v := by
      obtain ⟨x, y, z⟩ := v
      simp only [V3.smul, V3.add, V3.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> rw [Int.add_mul, Int.one_mul]
    rw [this]; exact Span.add (Span.smul_nat h k) h

/-- A lattice is closed under integer multiples. -/
theorem Span.smul {gens : List V3} {v : V3} (h : Span gens v) (k : Int) : Span gens (V3.smul k v) := by
  cases k with
  | ofNat k => exact Span.smul_nat h k
  | negSucc k =>
    have : V3.smul (Int.negSucc k) v = V3.sub ⟨0, 0, 0⟩ (V3.smul ((k + 1 : Nat) : Int) v) := by
      obtain ⟨x, y, z⟩ := v
      simp only [V3.smul, V3.sub, V3.mk.injEq, Int.negSucc_eq]
      refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> rw [Int.neg_mul] <;> omega
    rw [this]; exact Span.sub Span.zero (Span.smul_nat h (k + 1))

namespace M3
def col1 (m : M3) : V3 := ⟨m.a11, m.a21, m.a31⟩
def col2 (m : M3) : V3 := ⟨m.a12, m.a22, m.a32⟩
def col3 (m : M3) : V3 := ⟨m.a13, m.a23, m.a33⟩

theorem app_cols (m : M3) (w : V3) :
    m.app w = V3.add (V3.add (V3.smul w.x m.col1) (V3.smul w.y m.col2)) (V3.smul w.z m.col3) := by
  obtain ⟨x, y, z⟩ := w
  simp only [app, col1, col2, col3, V3.smul, V3.add, V3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind
end M3

/-- `v` lies in 72 ℤ³ + t for some t among 0 and the centrings: a vector of 72 L. -/
def inLatticeCoset (cents : List V3) (v : V3) : Bool :=
  ((⟨0, 0, 0⟩ : V3) :: cents).any fun t => (v.x - t.x) % 72 == 0 && (v.y - t.y) % 72 == 0 && (v.z - t.z) % 72 == 0

/-- `v` is an integer combination of the columns of `M`: adj M · v divisible by det M. -/
def inCols (M : M3) (v : V3) : Bool :=
  let a := M.adj.app v
  M.det != 0 && a.x % M.det == 0 && a.y % M.det == 0 && a.z % M.det == 0

/-- The certificate that `M` (= 72 P) is a basis of 72 L: its columns in 72 L, and 72 L's generators in `M ℤ³`. -/
def latticeOk (M : M3) (cents : List V3) : Bool :=
  M.det != 0 && [M.col1, M.col2, M.col3].all (inLatticeCoset cents) && (latticeGens cents).all (inCols M)

theorem coset_span {cents : List V3} {v : V3} (h : inLatticeCoset cents v = true) : Span (latticeGens cents) v := by
  simp only [inLatticeCoset, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨t, ht, ⟨hx, hy⟩, hz⟩ := h
  have st : Span (latticeGens cents) t := by
    rcases List.mem_cons.mp ht with rfl | hc
    · exact Span.zero
    · exact Span.gen (by simp [latticeGens, hc])
  have e1 : Span (latticeGens cents) ⟨72, 0, 0⟩ := Span.gen (by simp [latticeGens])
  have e2 : Span (latticeGens cents) ⟨0, 72, 0⟩ := Span.gen (by simp [latticeGens])
  have e3 : Span (latticeGens cents) ⟨0, 0, 72⟩ := Span.gen (by simp [latticeGens])
  have hv : v = V3.add t (V3.add (V3.add (V3.smul ((v.x - t.x) / 72) ⟨72, 0, 0⟩)
      (V3.smul ((v.y - t.y) / 72) ⟨0, 72, 0⟩)) (V3.smul ((v.z - t.z) / 72) ⟨0, 0, 72⟩)) := by
    obtain ⟨x, y, z⟩ := v
    simp only [V3.smul, V3.add, V3.mk.injEq] at hx hy hz ⊢
    refine ⟨?_, ?_, ?_⟩ <;> omega
  rw [hv]
  exact Span.add st (Span.add (Span.add (e1.smul _) (e2.smul _)) (e3.smul _))

theorem app_of_inCols {M : M3} {v : V3} (h : inCols M v = true) : ∃ w : V3, v = M.app w := by
  simp only [inCols, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hD, hx⟩, hy⟩, hz⟩ := h
  let a := M.adj.app v
  refine ⟨⟨a.x / M.det, a.y / M.det, a.z / M.det⟩, V3.smul_cancel hD ?_⟩
  have ha : a = V3.smul M.det ⟨a.x / M.det, a.y / M.det, a.z / M.det⟩ := by
    simp only [V3.smul]
    rw [Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hx), Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hy),
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hz)]
  calc V3.smul M.det v = (M3.smul M.det M3.one).app v := by rw [M3.smul_app, M3.one_app]
    _ = (M.mul M.adj).app v := by rw [M3.mul_adj]
    _ = M.app a := M3.app_mul _ _ _
    _ = M.app (V3.smul M.det ⟨a.x / M.det, a.y / M.det, a.z / M.det⟩) := by rw [← ha]
    _ = V3.smul M.det (M.app ⟨a.x / M.det, a.y / M.det, a.z / M.det⟩) := M3.app_smul _ _ _

/-- `latticeOk_sound`: an accepted lattice certificate means the integer combinations of `M`'s columns are exactly
the lattice 72 L spanned by 72 eᵢ and the centrings: `M / 72` is a basis of the translation lattice L. -/
theorem latticeOk_sound {M : M3} {cents : List V3} (h : latticeOk M cents = true) :
    ∀ v : V3, Span (latticeGens cents) v ↔ ∃ w : V3, v = M.app w := by
  simp only [latticeOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨_, hcols⟩, hgens⟩ := h
  intro v
  constructor
  · intro hv
    induction hv with
    | zero => exact ⟨⟨0, 0, 0⟩, by simp only [M3.app, V3.mk.injEq]; omega⟩
    | gen hg => exact app_of_inCols (hgens _ hg)
    | add _ _ ihu ihv =>
      obtain ⟨wu, rfl⟩ := ihu; obtain ⟨wv, rfl⟩ := ihv
      exact ⟨V3.add wu wv, (M3.app_add _ _ _).symm⟩
    | sub _ _ ihu ihv =>
      obtain ⟨wu, rfl⟩ := ihu; obtain ⟨wv, rfl⟩ := ihv
      exact ⟨V3.sub wu wv, (M3.app_sub _ _ _).symm⟩
  · rintro ⟨w, rfl⟩
    have c1 := coset_span (hcols M.col1 (by simp))
    have c2 := coset_span (hcols M.col2 (by simp))
    have c3 := coset_span (hcols M.col3 (by simp))
    rw [M3.app_cols]
    exact Span.add (Span.add (c1.smul _) (c2.smul _)) (c3.smul _)

theorem latticeOk_det {M : M3} {cents : List V3} (h : latticeOk M cents = true) : M.det ≠ 0 := by
  simp only [latticeOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact h.1.1

/-- The witness of `keptBy M R` is `R′` with `R M = M R′`, i.e. `R′ = P⁻¹ R P`. -/
theorem conj_of_divExact {M R R' : M3} (hM : M.det ≠ 0)
    (h : M3.divExact ((M.adj.mul R).mul M) M.det = some R') : R.mul M = M.mul R' := by
  obtain ⟨_, hY⟩ := divExact_some h
  apply M3.smul_cancel hM
  calc M3.smul M.det (R.mul M) = ((M3.smul M.det M3.one).mul R).mul M := by
        rw [M3.smul_mul, M3.smul_mul, M3.one_mul]
    _ = ((M.mul M.adj).mul R).mul M := by rw [M3.mul_adj]
    _ = M.mul ((M.adj.mul R).mul M) := by simp only [M3.mul_assoc]
    _ = M.mul (M3.smul M.det R') := by rw [hY]
    _ = M3.smul M.det (M.mul R') := by rw [M3.mul_smul]

/-- `kept_transfer`: with `R M = M R′` and det M ≠ 0, `R′` keeps the lattice of `S` (in L's coordinates) exactly when
`R` keeps the lattice of `M S` (in the conventional coordinates). -/
theorem kept_transfer {M R R' S : M3} (hM : M.det ≠ 0) (hc : R.mul M = M.mul R') :
    (∃ X, R'.mul S = S.mul X) ↔ (∃ X, R.mul (M.mul S) = (M.mul S).mul X) := by
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨X, ?_⟩
    calc R.mul (M.mul S) = (R.mul M).mul S := by rw [M3.mul_assoc]
      _ = (M.mul R').mul S := by rw [hc]
      _ = M.mul (R'.mul S) := by rw [M3.mul_assoc]
      _ = M.mul (S.mul X) := by rw [hX]
      _ = (M.mul S).mul X := by rw [M3.mul_assoc]
  · rintro ⟨X, hX⟩
    refine ⟨X, ?_⟩
    have h1 : M.mul (R'.mul S) = M.mul (S.mul X) := by
      calc M.mul (R'.mul S) = (M.mul R').mul S := by rw [M3.mul_assoc]
        _ = (R.mul M).mul S := by rw [hc]
        _ = R.mul (M.mul S) := by rw [M3.mul_assoc]
        _ = (M.mul S).mul X := hX
        _ = M.mul (S.mul X) := by rw [M3.mul_assoc]
    apply M3.smul_cancel hM
    calc M3.smul M.det (R'.mul S) = (M3.smul M.det M3.one).mul (R'.mul S) := by rw [M3.smul_mul, M3.one_mul]
      _ = (M.adj.mul M).mul (R'.mul S) := by rw [M3.adj_mul]
      _ = M.adj.mul (M.mul (R'.mul S)) := by rw [M3.mul_assoc]
      _ = M.adj.mul (M.mul (S.mul X)) := by rw [h1]
      _ = (M.adj.mul M).mul (S.mul X) := by rw [M3.mul_assoc]
      _ = M3.smul M.det (S.mul X) := by rw [M3.adj_mul, M3.smul_mul, M3.one_mul]

/-- The rotations written in L's basis: `R′ = adj M · R · M / det M` for each `R` (when integral). -/
def primRots (M : M3) (rots : List M3) : List M3 :=
  rots.filterMap fun R => M3.divExact ((M.adj.mul R).mul M) M.det

/-- The completeness certificate in a primitive basis: `M` a basis of 72 L (`latticeOk`), every rotation keeping it,
and `completeOk` (unchanged) on the rotations written in that basis. -/
def completePrimOk (M : M3) (cents : List V3) (rots E : List M3) (n : Nat) : Bool :=
  latticeOk M cents && rots.all (keptBy M) && completeOk (primRots M rots) E n

/-- `completePrimOk_sound`: when the certificate is accepted, `M ℤ³ = 72 L`, and the engine's list `E` holds every
matrix `S` in Hermite form of determinant `n` whose lattice `M S` every conventional rotation keeps, and nothing else:
the sublattices `P S ℤ³` of the translation lattice L (P = M / 72) of index `n` kept by the point group, each once. -/
theorem completePrimOk_sound {M : M3} {cents : List V3} {rots E : List M3} {n : Nat}
    (h : completePrimOk M cents rots E n = true) :
    (∀ v : V3, Span (latticeGens cents) v ↔ ∃ w : V3, v = M.app w) ∧
    (∀ S : M3, S.isHNF = true → S.det = n → (∀ R ∈ rots, ∃ X, R.mul (M.mul S) = (M.mul S).mul X) → S ∈ E) ∧
    (∀ S ∈ E, S ∈ hnfList n ∧ ∀ R ∈ rots, ∃ X, R.mul (M.mul S) = (M.mul S).mul X) := by
  simp only [completePrimOk, Bool.and_eq_true] at h
  obtain ⟨⟨hL, hK⟩, hC⟩ := h
  have hM := latticeOk_det hL
  obtain ⟨c1, c2⟩ := completeOk_sound hC
  -- each conventional rotation has its R′ among `primRots`, and each R′ comes from a conventional rotation
  have fwd : ∀ R ∈ rots, ∃ R' ∈ primRots M rots, R.mul M = M.mul R' := by
    intro R hR
    have hk := List.all_eq_true.mp hK R hR
    unfold keptBy at hk
    obtain ⟨R', hR'⟩ := Option.isSome_iff_exists.mp hk
    exact ⟨R', List.mem_filterMap.mpr ⟨R, hR, hR'⟩, conj_of_divExact hM hR'⟩
  have back : ∀ R' ∈ primRots M rots, ∃ R ∈ rots, R.mul M = M.mul R' := by
    intro R' hR'
    obtain ⟨R, hR, he⟩ := List.mem_filterMap.mp hR'
    exact ⟨R, hR, conj_of_divExact hM he⟩
  refine ⟨latticeOk_sound hL, ?_, ?_⟩
  · intro S hS hd hk
    refine c1 S hS hd fun R' hR' => ?_
    obtain ⟨R, hR, hc⟩ := back R' hR'
    exact (kept_transfer hM hc).mpr (hk R hR)
  · intro S hSE
    obtain ⟨hl, hk⟩ := c2 S hSE
    refine ⟨hl, fun R hR => ?_⟩
    obtain ⟨R', hR', hc⟩ := fwd R hR
    exact (kept_transfer hM hc).mp (hk R' hR')

/-! ## (iii) The conventional lists against the primitive ones -/

/-- The columns of `B` are integer combinations of the columns of `A`: adj A · B divisible by det A. -/
def spans (A B : M3) : Bool := A.det != 0 && (M3.divExact (A.adj.mul B) A.det).isSome

theorem spans_sound {A B : M3} (h : spans A B = true) : ∃ X, B = A.mul X := by
  simp only [spans, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hD, hs⟩ := h
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨_, hY⟩ := divExact_some hX
  refine ⟨X, M3.smul_cancel hD ?_⟩
  calc M3.smul A.det B = (M3.smul A.det M3.one).mul B := by rw [M3.smul_mul, M3.one_mul]
    _ = (A.mul A.adj).mul B := by rw [M3.mul_adj]
    _ = A.mul (A.adj.mul B) := by rw [M3.mul_assoc]
    _ = A.mul (M3.smul A.det X) := by rw [hY]
    _ = M3.smul A.det (A.mul X) := by rw [M3.mul_smul]

/-- `A` and `B` span the same lattice. -/
def sameLattice (A B : M3) : Bool := spans A B && spans B A

/-- The primitive enumeration of index `k` (Lean's own: `hnfList k` kept by every `R′` of `rotsP`), restricted to the
`S` with `M S` in 72 ℤ³ (`P S` integral), written in the conventional basis (`M S / 72`). -/
def insideZ3 (M : M3) (rotsP : List M3) (k : Nat) : List M3 :=
  ((hnfList k).filter (fun S => rotsP.all (keptBy S))).filterMap (fun S => M3.divExact (M.mul S) 72)

/-- (iii) The conventional list `C` (index m) and the primitive enumeration of index `k = c m` inside ℤ³ are the same
lattices, each of one equal to one of the other. -/
def crossOk (M : M3) (rotsP C : List M3) (k : Nat) : Bool :=
  (insideZ3 M rotsP k).all (fun B => C.any (sameLattice B)) && C.all (fun A => (insideZ3 M rotsP k).any (sameLattice A))

/-- `crossOk_sound`: when the cross-check is accepted, every kept primitive sublattice of index `k` whose basis `M S`
lies in 72 ℤ³ spans, divided by 72, the same lattice as a matrix of `C`, and every matrix of `C` is one of those. -/
theorem crossOk_sound {M : M3} {rotsP C : List M3} {k : Nat} (h : crossOk M rotsP C k = true) :
    (∀ S ∈ hnfList k, (∀ R ∈ rotsP, keptBy S R = true) → ∀ B, M.mul S = M3.smul 72 B →
      ∃ A ∈ C, (∃ X, B = A.mul X) ∧ ∃ Y, A = B.mul Y) ∧
    (∀ A ∈ C, ∃ S ∈ hnfList k, (∀ R ∈ rotsP, keptBy S R = true) ∧ ∃ B, M.mul S = M3.smul 72 B ∧
      (∃ X, A = B.mul X) ∧ ∃ Y, B = A.mul Y) := by
  simp only [crossOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · intro S hS hk B hB
    have hmem : B ∈ insideZ3 M rotsP k := by
      unfold insideZ3
      refine List.mem_filterMap.mpr ⟨S, List.mem_filter.mpr ⟨hS, List.all_eq_true.mpr hk⟩, ?_⟩
      exact divExact_of (by decide) hB
    obtain ⟨A, hA, hs⟩ := h1 B hmem
    simp only [sameLattice, Bool.and_eq_true] at hs
    exact ⟨A, hA, spans_sound hs.2, spans_sound hs.1⟩
  · intro A hA
    obtain ⟨B, hB, hs⟩ := h2 A hA
    unfold insideZ3 at hB
    obtain ⟨S, hSf, hSB⟩ := List.mem_filterMap.mp hB
    obtain ⟨hS, hk⟩ := List.mem_filter.mp hSf
    simp only [sameLattice, Bool.and_eq_true] at hs
    exact ⟨S, hS, List.all_eq_true.mp hk, B, (divExact_some hSB).2, spans_sound hs.2, spans_sound hs.1⟩

end Antza
