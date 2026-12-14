import Antza.Op
import Std.Data.HashSet

/-!
# The subgroups of a point group, proved complete

A point group is a finite list `P` of integer matrices (at most 48). Its subgroups are listed by Lean itself
(`subgroupsOf`, ordinary code): start from the trivial group and, for every subgroup found and every element of `P`,
close the subgroup with that element added. The certificate `subsOk P subs` checks that the list `subs` holds the
trivial group and is closed under that step; `subsOk_complete` proves that then every subgroup of `P` (indeed
every subset with the identity that is closed under the product) is in the list, whatever the number of generators it
needs: add its elements one at a time, from the trivial group, each step staying inside it.
-/

namespace Antza

/-- One round of closure: the members and every product of two members, repeats removed (through a hash set). -/
def rround (S : List M3) : List M3 := (Std.HashSet.ofList (S ++ S.flatMap fun a => S.map fun b => a.mul b)).toList

/-- At most `n` rounds, stopping when a round adds nothing (six reach every product of up to 64 factors, enough for a
point group of order at most 48). -/
def rclose : Nat → List M3 → List M3
  | 0, S => S
  | n + 1, S => let S' := rround S; if S'.length = S.length then S else rclose n S'

theorem mem_rround {S : List M3} {x : M3} :
    x ∈ rround S ↔ x ∈ S ++ S.flatMap fun a => S.map fun b => a.mul b := by
  simp only [rround, Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]

theorem mem_rround_of {S : List M3} {x : M3} (h : x ∈ S) : x ∈ rround S :=
  mem_rround.mpr (List.mem_append.mpr (Or.inl h))

theorem rround_sub {S K : List M3} (hS : ∀ x ∈ S, x ∈ K) (hK : ∀ a ∈ K, ∀ b ∈ K, a.mul b ∈ K) :
    ∀ x ∈ rround S, x ∈ K := by
  intro x hx
  simp only [mem_rround, List.mem_append, List.mem_flatMap, List.mem_map] at hx
  rcases hx with h | ⟨a, ha, b, hb, rfl⟩
  · exact hS x h
  · exact hK a (hS a ha) b (hS b hb)

theorem mem_rclose_of : ∀ (n : Nat) {S : List M3} {x : M3}, x ∈ S → x ∈ rclose n S
  | 0, _, _, h => h
  | n + 1, S, _, h => by
    simp only [rclose]
    split
    · exact h
    · exact mem_rclose_of n (mem_rround_of h)

theorem rclose_sub : ∀ (n : Nat) {S K : List M3}, (∀ x ∈ S, x ∈ K) → (∀ a ∈ K, ∀ b ∈ K, a.mul b ∈ K) →
    ∀ x ∈ rclose n S, x ∈ K
  | 0, _, _, hS, _ => hS
  | n + 1, S, _, hS, hK => by
    simp only [rclose]
    split
    · exact hS
    · exact rclose_sub n (rround_sub hS hK) hK

/-- The same elements, as sets. -/
def sameM (a b : List M3) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

/-- The certificate: `subs` holds the trivial group, and for each member and each element of `P`, the closure of the
member with that element added is (as a set) a member again. -/
def subsOk (P : List M3) (subs : List (List M3)) : Bool :=
  subs.any (fun s => sameM s [M3.one]) &&
  subs.all (fun s => P.all (fun p => let c := rclose 6 (p :: s); subs.any (fun t => t.length == c.length && sameM t c)))

theorem sameM_iff {a b : List M3} : sameM a b = true ↔ ∀ x, x ∈ a ↔ x ∈ b := by
  simp only [sameM, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨h1, h2⟩ x; exact ⟨h1 x, h2 x⟩
  · intro h; exact ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

theorem filter_len_le {l : List M3} {q r : M3 → Bool} (h : ∀ x ∈ l, q x = true → r x = true) :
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

theorem filter_len_lt {l : List M3} {q r : M3 → Bool} (h : ∀ x ∈ l, q x = true → r x = true)
    {p : M3} (hp : p ∈ l) (hr : r p = true) (hq : q p = false) : (l.filter q).length < (l.filter r).length := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    have hle := filter_len_le (l := l) (fun x hx => h x (List.mem_cons_of_mem a hx))
    rcases List.mem_cons.mp hp with rfl | hpl
    · simp [hq, hr]; omega
    · have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx)) hpl
      by_cases hqa : q a = true
      · have hra := h a List.mem_cons_self hqa
        simp [hqa, hra]; omega
      · by_cases hra : r a = true
        · simp [hqa, hra]; omega
        · simp [hqa, hra]; omega

/-- `subsOk_complete`: when `subsOk P subs` accepts, every subset `K` of `P` that holds the identity and is closed under the product
(every subgroup of the point group) is, as a set, a member of `subs`. -/
theorem subsOk_complete {P : List M3} {subs : List (List M3)} (h : subsOk P subs = true) {K : List M3}
    (hKP : ∀ x ∈ K, x ∈ P) (h1 : M3.one ∈ K) (hK : ∀ a ∈ K, ∀ b ∈ K, a.mul b ∈ K) :
    ∃ s ∈ subs, ∀ x, x ∈ s ↔ x ∈ K := by
  simp only [subsOk, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h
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
        have hteq := (sameM_iff.mp hte.2)
        have hps' : p :: s ⊆ K := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hpK
          · exact hsK x hx
        have htK : ∀ x ∈ t, x ∈ K := fun x hx => rclose_sub 6 (fun y hy => hps' hy) hK x ((hteq x).mp hx)
        have hst : ∀ x ∈ s, x ∈ t := fun x hx => (hteq x).mpr (mem_rclose_of 6 (List.mem_cons_of_mem p hx))
        have hpt : p ∈ t := (hteq p).mpr (mem_rclose_of 6 List.mem_cons_self)
        have hlt : (K.filter (fun x => !t.contains x)).length < (K.filter (fun x => !s.contains x)).length := by
          refine filter_len_lt (fun x _ hq => ?_) hpK ?_ ?_
          · have hxt : x ∉ t := by simpa using hq
            have hxs : x ∉ s := fun h' => hxt (hst x h')
            simpa using hxs
          · simpa using hps
          · simpa using hpt
        exact ih t ht htK (by omega)
  have hs0K : ∀ x ∈ s0, x ∈ K := by
    intro x hx
    have := (sameM_iff.mp hs0e x).mp hx
    simp at this; rw [this]; exact h1
  exact key _ s0 hs0 hs0K (Nat.le_refl _)

/-- The subgroups of `P`, listed by ordinary code (from the trivial group, each member closed with each element of
`P` added, until nothing new appears); `subsOk` checks what it returns. -/
def subgroupsOf (P : List M3) : List (List M3) := Id.run do
  let mut subs : Array (List M3) := #[[M3.one]]
  let mut i := 0
  for _ in [0:4096] do
    if h : i < subs.size then
      let s := subs[i]
      for p in P do
        let t := rclose 6 (p :: s)
        unless subs.any (fun u => u.length == t.length && sameM u t) do
          subs := subs.push t
      i := i + 1
  return subs.toList

/-- A member is a group inside `P`: the identity, closed under the product, every element in `P`. -/
def isSub (P s : List M3) : Bool :=
  s.contains M3.one && s.all (fun a => s.all (fun b => s.contains (a.mul b))) && s.all (P.contains ·)

/-- `s` is a proper member with no proper member strictly above it. -/
def isMax (P : List M3) (subs : List (List M3)) (s : List M3) : Bool :=
  !(sameM s P) && subs.all (fun t => !(s.all (t.contains ·) && !(sameM t s) && !(sameM t P)))

/-- `g L g⁻¹`, with `g⁻¹` the element of `P` that multiplies `g` to the identity. -/
def conjBy (P : List M3) (g : M3) (L : List M3) : List M3 :=
  match P.find? (fun h => g.mul h == M3.one) with
  | some gi => L.map (fun k => (g.mul k).mul gi)
  | none => []

/-- The part of `maxOk` that reads the listed classes (the subgroup list's own checks aside). -/
def maxRest (P : List M3) (subs listed : List (List M3)) : Bool :=
  subs.all (isSub P) &&
  listed.all (fun L => subs.any (fun s => sameM s L) && isMax P subs L) &&
  (listed.zipIdx.all fun (L, i) => listed.zipIdx.all fun (L', j) => i == j || !(P.any fun g => sameM (conjBy P g L) L')) &&
  subs.all (fun s => !(isMax P subs s) || listed.any (fun L => P.any (fun g => sameM (conjBy P g L) s)))

/-- The certificate of the maximal subgroups of `P`, one per class: `subs` complete (`subsOk`) and made of groups;
each listed set a maximal member; no two listed conjugate; every maximal member conjugate to a listed one. -/
def maxOk (P : List M3) (subs listed : List (List M3)) : Bool :=
  subsOk P subs && maxRest P subs listed

/-- `maxOk_complete`: when `maxOk` accepts, every maximal subgroup `K` of `P` (proper, with no subgroup strictly between it and
`P`) is conjugate in `P` to a listed one. -/
theorem maxOk_complete {P : List M3} {subs listed : List (List M3)} (h : maxOk P subs listed = true) {K : List M3}
    (hKP : ∀ x ∈ K, x ∈ P) (h1 : M3.one ∈ K) (hK : ∀ a ∈ K, ∀ b ∈ K, a.mul b ∈ K)
    (hprop : ∃ x ∈ P, x ∉ K)
    (hmax : ∀ K' : List M3, (∀ x ∈ K', x ∈ P) → M3.one ∈ K' → (∀ a ∈ K', ∀ b ∈ K', a.mul b ∈ K') →
      (∀ x ∈ K, x ∈ K') → (∀ x ∈ K', x ∈ K) ∨ (∀ x ∈ P, x ∈ K')) :
    ∃ L ∈ listed, ∃ g ∈ P, ∀ x, x ∈ conjBy P g L ↔ x ∈ K := by
  simp only [maxOk, maxRest, Bool.and_eq_true] at h
  obtain ⟨hsubs, ⟨⟨⟨hgroups, _⟩, _⟩, hcov⟩⟩ := h
  obtain ⟨s, hs, hsK⟩ := subsOk_complete hsubs hKP h1 hK
  have hismax : isMax P subs s = true := by
    simp only [isMax, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
    refine ⟨?_, fun t ht => ?_⟩
    · obtain ⟨x, hxP, hxK⟩ := hprop
      cases hsp : sameM s P
      · rfl
      · exact absurd ((hsK x).mp ((sameM_iff.mp hsp x).mpr hxP)) hxK
    · have hg := List.all_eq_true.mp hgroups t ht
      simp only [isSub, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hg
      obtain ⟨⟨ht1, htc⟩, htP⟩ := hg
      cases hst : s.all (t.contains ·)
      · rfl
      · simp only [List.all_eq_true, List.contains_iff_mem] at hst
        rcases hmax t htP ht1 htc (fun x hx => hst x ((hsK x).mpr hx)) with hin | hall
        · have : sameM t s = true := sameM_iff.mpr fun x => ⟨fun hx => (hsK x).mpr (hin x hx), fun hx => hst x hx⟩
          simp [this]
        · have : sameM t P = true := sameM_iff.mpr fun x => ⟨fun hx => htP x hx, fun hx => hall x hx⟩
          simp [this]
  have hc := List.all_eq_true.mp hcov s hs
  simp only [hismax, Bool.not_true, Bool.false_or, List.any_eq_true] at hc
  obtain ⟨L, hL, g, hg, hgs⟩ := hc
  exact ⟨L, hL, g, hg, fun x => (sameM_iff.mp hgs x).trans (hsK x)⟩

end Antza
