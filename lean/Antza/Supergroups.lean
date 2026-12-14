import Antza.Op
import Antza.Group
import Antza.Closure
import Std.Data.HashSet

/-!
# The supergroups of a given structure, proved complete

`antza supergroups-of` writes its candidates before merging them under H's normaliser (field `raw`), with H's
operators (primitive basis, modulo its lattice) and the rotations its t-search was given. Here Lean builds the lists
itself and checks the engine's.

The k-supergroups: G = H·T, T a group of n translations (n = 2, 3, 4) that H's rotations keep, with no such group of
translations strictly between {0} and T. T's translations are multiples of 1/n, so T is a subgroup of the n³
translations of that grid (`gridT n`). Its subgroups are listed as the point groups' are (the same closure, on
operators; `subsOk_complete` again, `subsOkO_complete`).
-/

namespace Antza

/-- One round of closure: the members and every product of two members, repeats removed (through a hash set). -/
def oround (S : List Op) : List Op := (Std.HashSet.ofList (S ++ S.flatMap fun a => S.map fun b => a.mul b)).toList

/-- At most `n` rounds, stopping when a round adds nothing (six reach every product of up to 64 factors, enough for a
point group of order at most 48). -/
def oclose : Nat → List Op → List Op
  | 0, S => S
  | n + 1, S => let S' := oround S; if S'.length = S.length then S else oclose n S'

theorem mem_oround {S : List Op} {x : Op} :
    x ∈ oround S ↔ x ∈ S ++ S.flatMap fun a => S.map fun b => a.mul b := by
  simp only [oround, Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]

theorem mem_oround_of {S : List Op} {x : Op} (h : x ∈ S) : x ∈ oround S :=
  mem_oround.mpr (List.mem_append.mpr (Or.inl h))

theorem oround_sub {S K : List Op} (hS : ∀ x ∈ S, x ∈ K) (hK : ∀ a ∈ K, ∀ b ∈ K, a.mul b ∈ K) :
    ∀ x ∈ oround S, x ∈ K := by
  intro x hx
  simp only [mem_oround, List.mem_append, List.mem_flatMap, List.mem_map] at hx
  rcases hx with h | ⟨a, ha, b, hb, rfl⟩
  · exact hS x h
  · exact hK a (hS a ha) b (hS b hb)

theorem mem_oclose_of : ∀ (n : Nat) {S : List Op} {x : Op}, x ∈ S → x ∈ oclose n S
  | 0, _, _, h => h
  | n + 1, S, _, h => by
    simp only [oclose]
    split
    · exact h
    · exact mem_oclose_of n (mem_oround_of h)

theorem oclose_sub : ∀ (n : Nat) {S K : List Op}, (∀ x ∈ S, x ∈ K) → (∀ a ∈ K, ∀ b ∈ K, a.mul b ∈ K) →
    ∀ x ∈ oclose n S, x ∈ K
  | 0, _, _, hS, _ => hS
  | n + 1, S, _, hS, hK => by
    simp only [oclose]
    split
    · exact hS
    · exact oclose_sub n (oround_sub hS hK) hK

/-- The same elements, as sets. -/
def sameO (a b : List Op) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

/-- The certificate: `subs` holds the trivial group, and for each member and each element of `P`, the closure of the
member with that element added is (as a set) a member again. -/
def subsOkO (P : List Op) (subs : List (List Op)) : Bool :=
  subs.any (fun s => sameO s [Op.one]) &&
  subs.all (fun s => P.all (fun p => let c := oclose 6 (p :: s); subs.any (fun t => t.length == c.length && sameO t c)))

theorem sameO_iff {a b : List Op} : sameO a b = true ↔ ∀ x, x ∈ a ↔ x ∈ b := by
  simp only [sameO, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨h1, h2⟩ x; exact ⟨h1 x, h2 x⟩
  · intro h; exact ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

theorem filter_len_leO {l : List Op} {q r : Op → Bool} (h : ∀ x ∈ l, q x = true → r x = true) :
    (l.filter q).length ≤ (l.filter r).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    by_cases hq : q a = true
    · have hr := h a List.mem_cons_self hq
      simp [hq, hr]; omega
    · by_cases hr : r a = true
      · simp [hq, hr]; omega
      · simp [hq, hr]; omega

theorem filter_len_ltO {l : List Op} {q r : Op → Bool} (h : ∀ x ∈ l, q x = true → r x = true)
    {p : Op} (hp : p ∈ l) (hr : r p = true) (hq : q p = false) : (l.filter q).length < (l.filter r).length := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    have hle := filter_len_leO (l := l) (fun x hx => h x (List.mem_cons_of_mem a hx))
    rcases List.mem_cons.mp hp with rfl | hpl
    · simp [hq, hr]; omega
    · have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx)) hpl
      by_cases hqa : q a = true
      · have hra := h a List.mem_cons_self hqa
        simp [hqa, hra]; omega
      · by_cases hra : r a = true
        · simp [hqa, hra]; omega
        · simp [hqa, hra]; omega

/-- `subsOk_complete` for operators: when `subsOkO P subs` accepts, every subset `K` of `P` that holds the identity and is closed under the product
(every subgroup of the point group) is, as a set, a member of `subs`. -/
theorem subsOkO_complete {P : List Op} {subs : List (List Op)} (h : subsOkO P subs = true) {K : List Op}
    (hKP : ∀ x ∈ K, x ∈ P) (h1 : Op.one ∈ K) (hK : ∀ a ∈ K, ∀ b ∈ K, a.mul b ∈ K) :
    ∃ s ∈ subs, ∀ x, x ∈ s ↔ x ∈ K := by
  simp only [subsOkO, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨⟨s0, hs0, hs0e⟩, hstep⟩ := h
  have key : ∀ n : Nat, ∀ s ∈ subs, (∀ x ∈ s, x ∈ K) → (K.filter (fun x => !s.contains x)).length ≤ n →
      ∃ t ∈ subs, ∀ x, x ∈ t ↔ x ∈ K := by
    intro n
    induction n with
    | zero =>
      intro s hs hsK hlen
      refine ⟨s, hs, fun x => ⟨hsK x, fun hx => ?_⟩⟩
      have : K.filter (fun x => !s.contains x) = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hx' := List.filter_eq_nil_iff.mp this x hx
      simpa using hx'
    | succ n ih =>
      intro s hs hsK hlen
      by_cases hall : ∀ x ∈ K, x ∈ s
      · exact ⟨s, hs, fun x => ⟨hsK x, hall x⟩⟩
      · obtain ⟨p, hpK, hps⟩ : ∃ p ∈ K, p ∉ s := Classical.byContradiction fun hc =>
          hall fun x hx => Classical.byContradiction fun hxs => hc ⟨x, hx, hxs⟩
        obtain ⟨t, ht, hte⟩ := hstep s hs p (hKP p hpK)
        have hteq := (sameO_iff.mp hte.2)
        have hps' : p :: s ⊆ K := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hpK
          · exact hsK x hx
        have htK : ∀ x ∈ t, x ∈ K := fun x hx => oclose_sub 6 (fun y hy => hps' hy) hK x ((hteq x).mp hx)
        have hst : ∀ x ∈ s, x ∈ t := fun x hx => (hteq x).mpr (mem_oclose_of 6 (List.mem_cons_of_mem p hx))
        have hpt : p ∈ t := (hteq p).mpr (mem_oclose_of 6 List.mem_cons_self)
        have hlt : (K.filter (fun x => !t.contains x)).length < (K.filter (fun x => !s.contains x)).length := by
          refine filter_len_ltO (fun x _ hq => ?_) hpK ?_ ?_
          · have hxt : x ∉ t := by simpa using hq
            have hxs : x ∉ s := fun h' => hxt (hst x h')
            simpa using hxs
          · simpa using hps
          · simpa using hpt
        exact ih t ht htK (by omega)
  have hs0K : ∀ x ∈ s0, x ∈ K := by
    intro x hx
    have := (sameO_iff.mp hs0e x).mp hx
    simp at this; rw [this]; exact h1
  exact key _ s0 hs0 hs0K (Nat.le_refl _)


/-- The n³ translations of the grid of 1/n (seventy-seconds, n dividing 72). -/
def gridT (n : Nat) : List Op :=
  (List.range n).flatMap fun a => (List.range n).flatMap fun b => (List.range n).map fun c =>
    (⟨M3.one, ⟨(72 / n * a : Nat), (72 / n * b : Nat), (72 / n * c : Nat)⟩⟩ : Op)

/-- The subgroups of a finite list of operators, listed by ordinary code (as `subgroupsOf`); `subsOkO` checks it. -/
def subgroupsOfO (U : List Op) : List (List Op) := Id.run do
  let mut subs : Array (List Op) := #[[Op.one]]
  let mut i := 0
  for _ in [0:4096] do
    if h : i < subs.size then
      let s := subs[i]
      for p in U do
        let t := oclose 6 (p :: s)
        unless subs.any (fun u => u.length == t.length && sameO u t) do
          subs := subs.push t
      i := i + 1
  return subs.toList

/-- H's rotations keep the translations `T`: R t is in T for every operator of H and every t in T. -/
def invariant (H T : List Op) : Bool := H.all fun h => T.all fun t => T.contains ⟨M3.one, (h.r.app t.t).red⟩

/-- A member is a group: the identity, closed, without repeats. -/
def isGroupO (s : List Op) : Bool := s.contains Op.one && s.all (fun a => s.all (fun b => s.contains (a.mul b))) && decide s.Nodup

/-- `s` gives a k-supergroup of index n: n translations, kept by H, no kept group of translations strictly between. -/
def kValid (H : List Op) (subs : List (List Op)) (n : Nat) (s : List Op) : Bool :=
  s.length == n && invariant H s &&
  subs.all (fun s' => !(s'.all (s.contains ·) && 1 < s'.length && s'.length < s.length && invariant H s'))

/-- The part of `kOk` that does not depend on the structure: the subgroups of the grid complete and made of groups. -/
def kBase (n : Nat) (subs : List (List Op)) : Bool := subsOkO (gridT n) subs && subs.all isGroupO

/-- The groups H·T of the valid T: each closed by the routine `cw` and validated (`closureBy`, CP1): `none` when the
routine's list is not the group H and T generate. -/
def kExt (H : List Op) (n : Nat) (subs : List (List Op)) (cw : Closer) : List (Option (List Op)) :=
  (subs.filter (kValid H subs n)).map fun s => closureBy cw (H ++ s) 100000

/-- The part of `kOk` that reads the structure (H and the engine's list); `kBase` is the same for every structure.
Every validated extension is listed, and every listed group is one of them; an extension the routine got wrong is
refused. -/
def kRest (H : List Op) (n : Nat) (subs : List (List Op)) (rawK : List (List Op)) (cw : Closer := closureRoutine) : Bool :=
  let es := kExt H n subs cw
  es.all (fun e => match e with
    | some e => rawK.any (fun L => sameO L e)
    | none => false) &&
  rawK.all (fun L => es.any fun e => match e with
    | some e => sameO L e
    | none => false)

/-- The certificate for the k-supergroups of index n: the subgroups of the grid complete (`subsOkO`) and made of
groups; every valid one gives (H with it, closed and validated) a group the engine lists, and every group the engine
lists of this index is one of those. -/
def kOk (H : List Op) (n : Nat) (subs : List (List Op)) (rawK : List (List Op)) (cw : Closer := closureRoutine) : Bool :=
  kBase n subs && kRest H n subs rawK cw

theorem sameO_of {a b : List Op} (h : ∀ x, x ∈ a ↔ x ∈ b) : sameO a b = true := sameO_iff.mpr h

theorem invariant_congr {H T T' : List Op} (h : ∀ x, x ∈ T ↔ x ∈ T') : invariant H T = invariant H T' := by
  unfold invariant
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.contains_iff_mem]
  constructor
  · intro hT x hx t ht; exact (h _).mp (hT x hx t ((h t).mpr ht))
  · intro hT x hx t ht; exact (h _).mpr (hT x hx t ((h t).mp ht))

/-- `kOk_complete` (T31, restated by CP1): when `kOk` accepts, every group T of n translations of the grid that H's
rotations keep, with no kept group of translations strictly between {0} and T, is (as a set) a listed subgroup, and
the engine lists, as a set, exactly the group generated by H and T, whatever closure routine `cw` was used. -/
theorem kOk_complete {H : List Op} {n : Nat} {subs rawK : List (List Op)} {cw : Closer}
    (h : kOk H n subs rawK cw = true)
    {T : List Op} (hTU : ∀ x ∈ T, x ∈ gridT n) (h1 : Op.one ∈ T) (hc : ∀ a ∈ T, ∀ b ∈ T, a.mul b ∈ T)
    (hnd : T.Nodup) (hlen : T.length = n) (hinv : invariant H T = true)
    (hmin : ∀ T' : List Op, Op.one ∈ T' → (∀ a ∈ T', ∀ b ∈ T', a.mul b ∈ T') → T'.Nodup → (∀ x ∈ T', x ∈ T) →
      invariant H T' = true → T'.length ≤ 1 ∨ T'.length = T.length) :
    ∃ s ∈ subs, (∀ x, x ∈ s ↔ x ∈ T) ∧ ∃ L ∈ rawK, ∀ x, x ∈ L ↔ Generated (H ++ T) x := by
  simp only [kOk, kBase, kRest, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hsubs, hgroups⟩, hexp, _⟩ := h
  obtain ⟨s, hs, hsT⟩ := subsOkO_complete hsubs hTU h1 hc
  have hg := hgroups s hs
  simp only [isGroupO, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hg
  obtain ⟨⟨_, _⟩, hsnd⟩ := hg
  have hperm : s.Perm T := (List.perm_ext_iff_of_nodup hsnd hnd).mpr hsT
  have hslen : s.length = n := hperm.length_eq.trans hlen
  have hvalid : kValid H subs n s = true := by
    simp only [kValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨⟨hslen, (invariant_congr hsT).trans hinv⟩, fun s' hs' => ?_⟩
    have hg' := hgroups s' hs'
    simp only [isGroupO, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hg'
    obtain ⟨⟨h1', hc'⟩, hnd'⟩ := hg'
    cases hsub : s'.all (s.contains ·)
    · simp
    · simp only [List.all_eq_true, List.contains_iff_mem] at hsub
      cases hi : invariant H s'
      · simp
      · have hsubT : ∀ x ∈ s', x ∈ T := fun x hx => (hsT x).mp (hsub x hx)
        rcases hmin s' h1' (fun a ha b hb => hc' a ha b hb) hnd' hsubT hi with hle | heq
        · simp; omega
        · rw [hperm.length_eq] at *; simp; omega
  have hmem : closureBy cw (H ++ s) 100000 ∈ kExt H n subs cw :=
    List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, hvalid⟩, rfl⟩
  have he := hexp _ hmem
  split at he
  · rename_i e hcl
    simp only [List.any_eq_true] at he
    obtain ⟨L, hL, hLe⟩ := he
    have hgen := (closureBy_sound hcl).1
    have hHs : ∀ g, g ∈ H ++ s ↔ g ∈ H ++ T := by
      intro g; simp only [List.mem_append, hsT g]
    refine ⟨s, hs, hsT, L, hL, fun x => ?_⟩
    rw [(sameO_iff.mp hLe) x, ← hgen x, generated_congr hHs x]
  · simp at he

/-- `kOk_sound` (T31): when `kOk` accepts, every group the engine lists is, as a set, the group generated by H and a
valid group of translations (n translations of the grid kept by H's rotations, none kept strictly between), whatever
closure routine `cw` was used. -/
theorem kOk_sound {H : List Op} {n : Nat} {subs rawK : List (List Op)} {cw : Closer}
    (h : kOk H n subs rawK cw = true) :
    ∀ L ∈ rawK, ∃ s ∈ subs, kValid H subs n s = true ∧ ∀ x, x ∈ L ↔ Generated (H ++ s) x := by
  simp only [kOk, kRest, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨_, _, hlist⟩ := h
  intro L hL
  have hl := hlist L hL
  simp only [List.any_eq_true] at hl
  obtain ⟨e, he, hLe⟩ := hl
  obtain ⟨s, hsf, rfl⟩ := List.mem_map.mp he
  obtain ⟨hs, hvalid⟩ := List.mem_filter.mp hsf
  split at hLe
  · rename_i E hcl
    exact ⟨s, hs, hvalid, fun x => by rw [(sameO_iff.mp hLe) x, ← (closureBy_sound hcl).1 x]⟩
  · simp at hLe

end Antza
