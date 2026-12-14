import Antza.Supergroups
import Antza.PointGroups

/-!
# The t-supergroups of a given structure, proved complete relative to the rotations given

A t-supergroup G of H keeps H's translations and adds rotations: modulo the lattice it has exactly one operator per
rotation of its point group K. The rotations come from the cell's pseudo-holohedry, a floating-point test made by
the engine and handed to Lean; completeness is therefore relative to them.

The pruning lemma first (`prune`): if such a G holds g = {R|t} and R^m = I, the m-th power of g is an operator of G
with rotation I, hence the identity, so its translation Σ_{j<m} R^j t (`tsum`) vanishes modulo the lattice. Lean
tests that before trying any closure, and the lemma says the test never discards a real candidate.
-/

namespace Antza

def rpow (R : M3) : Nat → M3
  | 0 => M3.one
  | k + 1 => R.mul (rpow R k)

def opPow (g : Op) : Nat → Op
  | 0 => Op.one
  | k + 1 => g.mul (opPow g k)

/-- Σ_{j<k} R^j t, exactly (unreduced). -/
def tsum (R : M3) (t : V3) : Nat → V3
  | 0 => ⟨0, 0, 0⟩
  | k + 1 => V3.add (R.app (tsum R t k)) t

theorem opPow_r (g : Op) : ∀ k, (opPow g k).r = rpow g.r k
  | 0 => rfl
  | k + 1 => by simp only [opPow, rpow, Op.mul, opPow_r g k]

theorem opPow_t (g : Op) : ∀ k, (opPow g k).t = (tsum g.r g.t k).red
  | 0 => by simp [opPow, tsum, Op.one, V3.red]
  | k + 1 => by
    simp only [opPow, tsum, Op.mul, opPow_t g k]
    obtain ⟨x, y, z⟩ := tsum g.r g.t k
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨tx, ty, tz⟩⟩ := g
    simp only [M3.app, V3.add, V3.red, Op.emod_lin]

theorem opPow_mem {G : List Op} (hc : ∀ a ∈ G, ∀ b ∈ G, a.mul b ∈ G) (h1 : Op.one ∈ G) {g : Op} (hg : g ∈ G) :
    ∀ k, opPow g k ∈ G
  | 0 => h1
  | k + 1 => hc g hg _ (opPow_mem hc h1 hg k)

/-- Two operators of a list with one operator per rotation, of the same rotation, are the same. -/
theorem eq_of_rot {l : List Op} (h : (l.map (·.r)).Nodup) {a b : Op} (ha : a ∈ l) (hb : b ∈ l) (hab : a.r = b.r) :
    a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    obtain ⟨hx, hxs⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd ⟨b, hb', hab.symm⟩ hx
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd ⟨a, ha', hab⟩ hx
      · exact ih hxs ha' hb'

/-- The pruning lemma: in a group list with one operator per rotation, an operator {R|t} with R^m = I has
Σ_{j<m} R^j t ≡ 0 modulo the lattice. -/
theorem prune {G : List Op} (hc : ∀ a ∈ G, ∀ b ∈ G, a.mul b ∈ G) (h1 : Op.one ∈ G)
    (hrot : (G.map (·.r)).Nodup) {g : Op} (hg : g ∈ G) {m : Nat} (hm : rpow g.r m = M3.one) :
    (tsum g.r g.t m).red = ⟨0, 0, 0⟩ := by
  have hp := opPow_mem hc h1 hg m
  have hr : (opPow g m).r = Op.one.r := by rw [opPow_r, hm]; rfl
  have heq : opPow g m = Op.one := eq_of_rot hrot hp h1 hr
  rw [← opPow_t, heq]; rfl

theorem oround_nodup (S : List Op) : (oround S).Nodup := by
  unfold oround
  exact (Std.HashSet.distinct_toList).imp fun h hab => by simp [hab] at h

/-- The closure of `S`, at most `n` rounds, abandoned (none) as soon as it holds more than `cap` operators. -/
def ocap (cap : Nat) : Nat → List Op → Option (List Op)
  | 0, S => some S
  | n + 1, S =>
    let S' := oround S
    if S'.length > cap then none else if S'.length = S.length then some S' else ocap cap n S'

theorem ocap_sub {cap : Nat} {G : List Op} (hc : ∀ a ∈ G, ∀ b ∈ G, a.mul b ∈ G) :
    ∀ (n : Nat) {S e : List Op}, (∀ x ∈ S, x ∈ G) → ocap cap n S = some e → ∀ x ∈ e, x ∈ G
  | 0, _, _, hS, h => by simp only [ocap, Option.some.injEq] at h; subst h; exact hS
  | n + 1, S, e, hS, h => by
    simp only [ocap] at h
    have hS' := oround_sub hS hc
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact hS'
      · exact ocap_sub hc n hS' h

theorem ocap_mem {cap : Nat} : ∀ (n : Nat) {S e : List Op}, ocap cap n S = some e → ∀ x ∈ S, x ∈ e
  | 0, _, _, h => by simp only [ocap, Option.some.injEq] at h; subst h; exact fun _ hx => hx
  | n + 1, S, e, h => by
    simp only [ocap] at h
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact fun _ hx => mem_oround_of hx
      · exact fun x hx => ocap_mem n h x (mem_oround_of hx)

theorem ocap_nodup {cap : Nat} : ∀ (n : Nat) {S e : List Op}, ocap cap (n + 1) S = some e → e.Nodup
  | 0, S, e, h => by
    simp only [ocap] at h
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact oround_nodup S
      · simp only [Option.some.injEq] at h; subst h; exact oround_nodup S
  | n + 1, S, e, h => by
    simp only [ocap] at h
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact oround_nodup S
      · exact ocap_nodup n h

/-- Never abandoned when a repeat-free group list of at most `cap` operators holds `S`. -/
theorem ocap_some {cap : Nat} {G : List Op} (hc : ∀ a ∈ G, ∀ b ∈ G, a.mul b ∈ G) (hnd : G.Nodup)
    (hlen : G.length ≤ cap) : ∀ (n : Nat) {S : List Op}, (∀ x ∈ S, x ∈ G) → ∃ e, ocap cap n S = some e
  | 0, _, _ => ⟨_, rfl⟩
  | n + 1, S, hS => by
    have hS' := oround_sub hS hc
    have hle : (oround S).length ≤ G.length := List.Nodup.length_le_of_subset (oround_nodup S) (fun x hx => hS' x hx)
    simp only [ocap]
    split
    · rename_i hgt; omega
    · split
      · exact ⟨_, rfl⟩
      · exact ocap_some hc hnd hlen n hS'

theorem rround_nodup (S : List M3) : (rround S).Nodup := by
  unfold rround
  exact (Std.HashSet.distinct_toList).imp fun h hab => by simp [hab] at h

/-- The closure of rotations `S`, at most `n` rounds, abandoned (none) above `cap` rotations: the rotations the
engine is handed may number hundreds (a near-degenerate cell) and need not form a group, and no crystallographic
point group has more than 48. -/
def rcap (cap : Nat) : Nat → List M3 → Option (List M3)
  | 0, S => some S
  | n + 1, S =>
    let S' := rround S
    if S'.length > cap then none else if S'.length = S.length then some S' else rcap cap n S'

theorem rcap_sub {cap : Nat} {K : List M3} (hc : ∀ a ∈ K, ∀ b ∈ K, a.mul b ∈ K) :
    ∀ (n : Nat) {S e : List M3}, (∀ x ∈ S, x ∈ K) → rcap cap n S = some e → ∀ x ∈ e, x ∈ K
  | 0, _, _, hS, h => by simp only [rcap, Option.some.injEq] at h; subst h; exact hS
  | n + 1, S, e, hS, h => by
    simp only [rcap] at h
    have hS' := rround_sub hS hc
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact hS'
      · exact rcap_sub hc n hS' h

theorem rcap_mem {cap : Nat} : ∀ (n : Nat) {S e : List M3}, rcap cap n S = some e → ∀ x ∈ S, x ∈ e
  | 0, _, _, h => by simp only [rcap, Option.some.injEq] at h; subst h; exact fun _ hx => hx
  | n + 1, S, e, h => by
    simp only [rcap] at h
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact fun _ hx => mem_rround_of hx
      · exact fun x hx => rcap_mem n h x (mem_rround_of hx)

theorem rcap_some {cap : Nat} {K : List M3} (hc : ∀ a ∈ K, ∀ b ∈ K, a.mul b ∈ K) (hnd : K.Nodup)
    (hlen : K.length ≤ cap) : ∀ (n : Nat) {S : List M3}, (∀ x ∈ S, x ∈ K) → ∃ e, rcap cap n S = some e
  | 0, _, _ => ⟨_, rfl⟩
  | n + 1, S, hS => by
    have hS' := rround_sub hS hc
    have hle : (rround S).length ≤ K.length := List.Nodup.length_le_of_subset (rround_nodup S) (fun x hx => hS' x hx)
    simp only [rcap]
    split
    · rename_i hgt; omega
    · split
      · exact ⟨_, rfl⟩
      · exact rcap_some hc hnd hlen n hS'

/-- The closure of `S` capped at 48 rotations, or the empty list when the cap is exceeded. -/
def rcl (S : List M3) : List M3 := (rcap 48 7 S).getD []

theorem rcl_of {S c : List M3} (h : rcap 48 7 S = some c) : rcl S = c := by simp [rcl, h]

theorem rcl_sub {S K : List M3} (hS : ∀ x ∈ S, x ∈ K) (hc : ∀ a ∈ K, ∀ b ∈ K, a.mul b ∈ K) : ∀ x ∈ rcl S, x ∈ K := by
  unfold rcl
  cases h : rcap 48 7 S with
  | none => simp
  | some c => simpa using rcap_sub hc 7 hS h

/-- The closure of `S`, when within the cap, is a group (beyond it, no point group can hold `S`). -/
def capOk (S : List M3) : Bool := match rcap 48 7 S with
  | none => true
  | some c => isSub c c

/-- Every result some, or none: an `Option`-valued map over a list, written out (with an accumulator, so that a list of
hundreds of thousands of translations does not exhaust the stack) so that its meaning is plain. -/
def allSomeAux {α β : Type} (f : α → Option β) : List α → List β → Option (List β)
  | [], acc => some acc
  | x :: xs, acc => match f x with
    | some y => allSomeAux f xs (y :: acc)
    | none => none

def allSome {α β : Type} (f : α → Option β) (l : List α) : Option (List β) := allSomeAux f l []

theorem allSomeAux_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {acc r : List β}, allSomeAux f l acc = some r →
    (∀ x ∈ l, ∃ y, f x = some y ∧ y ∈ r) ∧ (∀ y ∈ acc, y ∈ r)
  | [], acc, r, h => by simp only [allSomeAux, Option.some.injEq] at h; subst h; exact ⟨fun _ hx => by simp at hx, fun _ hy => hy⟩
  | a :: as, acc, r, h => by
    simp only [allSomeAux] at h
    split at h
    · rename_i y hy
      obtain ⟨hall, hacc⟩ := allSomeAux_mem h
      refine ⟨fun x hx => ?_, fun z hz => hacc z (List.mem_cons_of_mem y hz)⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨y, hy, hacc y List.mem_cons_self⟩
      · exact hall x hx'
    · simp at h

theorem allSome_mem {α β : Type} {f : α → Option β} {l : List α} {r : List β} (h : allSome f l = some r) :
    ∀ x ∈ l, ∃ y, f x = some y ∧ y ∈ r := (allSomeAux_mem h).1

def closedO (e : List Op) : Bool := e.all fun a => e.all fun b => e.contains (a.mul b)

def rotsOf (l : List Op) : List M3 := (l.map (·.r)).eraseDups

theorem mem_rotsOf {l : List Op} {k : M3} : k ∈ rotsOf l ↔ ∃ x ∈ l, x.r = k := by
  simp [rotsOf, List.mem_eraseDups, List.mem_map]

def grid72 : List V3 :=
  (List.range 72).flatMap fun (a : Nat) => (List.range 72).flatMap fun (b : Nat) => (List.range 72).map fun (c : Nat) =>
    (⟨(a : Int), (b : Int), (c : Int)⟩ : V3)

theorem mem_grid72 {t : V3} (h0x : 0 ≤ t.x) (h1x : t.x < 72) (h0y : 0 ≤ t.y) (h1y : t.y < 72) (h0z : 0 ≤ t.z)
    (h1z : t.z < 72) : t ∈ grid72 := by
  obtain ⟨x, y, z⟩ := t
  simp only at h0x h1x h0y h1y h0z h1z
  simp only [grid72, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨x.toNat, by omega, y.toNat, by omega, z.toNat, by omega, by simp only [V3.mk.injEq]; omega⟩

/-- The order of a rotation (at most 48), if found. -/
def rorder (R : M3) : Option Nat := ((List.range 49).drop 1).find? (fun k => rpow R k == M3.one)

theorem rorder_spec {R : M3} {m : Nat} (h : rorder R = some m) : rpow R m = M3.one := by
  unfold rorder at h
  have := List.find?_some h
  simpa using this

/-- The candidate point groups: the closures of H's point group with one more rotation of those given, each once. -/
def kList (pg holo : List M3) : List (List M3) :=
  (holo.filter (fun R => !pg.contains R)).foldl
    (fun acc R => let K := rcl (R :: pg); if acc.any (sameM · K) then acc else acc ++ [K]) []

theorem kList_fold_cover (pg : List M3) : ∀ (xs : List M3) (acc : List (List M3)),
    (∀ R ∈ xs, ∃ K ∈ xs.foldl (fun acc R => let K := rcl (R :: pg); if acc.any (sameM · K) then acc else acc ++ [K]) acc,
      sameM K (rcl (R :: pg)) = true) ∧
    (∀ K ∈ acc, K ∈ xs.foldl (fun acc R => let K := rcl (R :: pg); if acc.any (sameM · K) then acc else acc ++ [K]) acc)
  | [], acc => ⟨fun _ h => by simp at h, fun _ h => h⟩
  | R :: xs, acc => by
    simp only [List.foldl_cons]
    generalize hacc' : (if acc.any (sameM · (rcl (R :: pg))) then acc else acc ++ [rcl (R :: pg)]) = acc'
    obtain ⟨hcov, hkeep⟩ := kList_fold_cover pg xs acc'
    refine ⟨fun R' hR' => ?_, fun K hK => hkeep K ?_⟩
    · rcases List.mem_cons.mp hR' with rfl | hR'
      · by_cases ha : acc.any (sameM · (rcl (R' :: pg))) = true
        · simp only [ha, ite_true] at hacc'
          subst hacc'
          obtain ⟨K, hK, hKs⟩ := List.any_eq_true.mp ha
          exact ⟨K, hkeep K hK, hKs⟩
        · simp only [ha, Bool.false_eq_true, ite_false] at hacc'
          subst hacc'
          refine ⟨rcl (R' :: pg), hkeep _ (List.mem_append.mpr (Or.inr List.mem_cons_self)), ?_⟩
          exact sameM_iff.mpr fun _ => Iff.rfl
      · exact hcov R' hR'
    · split at hacc'
      · subst hacc'; exact hK
      · subst hacc'; exact List.mem_append.mpr (Or.inl hK)

/-- A candidate point group is good: inside the rotations given, a group, and H's point group maximal in it (the
closure of H's with any of its other elements is all of it). -/
def kGood (pg holo K : List M3) : Bool :=
  K.all (holo.contains ·) && isSub K K && K.all (fun x => pg.contains x || sameM (rcl (x :: pg)) K)

/-- One translation t: none when the check cannot decide (the capped closure is not closed), some none when no
t-supergroup holds {R0|t}, some (some e) when e is one. -/
def tStep (H : List Op) (K : List M3) (R0 : M3) (t : V3) : Option (Option (List Op)) :=
  match ocap K.length 7 (H ++ [⟨R0, t⟩]) with
  | none => some none
  | some e => if closedO e then
      (if decide (e.map (·.r)).Nodup && K.all (fun k => e.any (fun y => y.r == k)) then some (some e) else some none)
    else none

def tCands (H : List Op) (K : List M3) (R0 : M3) (m : Nat) : Option (List (List Op)) :=
  (allSome (tStep H K R0) (grid72.filter (fun t => (tsum R0 t m).red == ⟨0, 0, 0⟩))).map (·.filterMap id)

/-- How much the pruning test constrains with R: the number of nonzero rows of Σ_{j<m} R^j (a mirror two, a rotation
one, the inversion none). Only a choice of rotation; nothing proved rests on it. -/
def pruneScore (R : M3) : Nat :=
  match rorder R with
  | some m =>
    let c := [tsum R ⟨1, 0, 0⟩ m, tsum R ⟨0, 1, 0⟩ m, tsum R ⟨0, 0, 1⟩ m]
    (if c.any (·.x != 0) then 1 else 0) + (if c.any (·.y != 0) then 1 else 0) + (if c.any (·.z != 0) then 1 else 0)
  | none => 0

/-- The rotation of K outside H's point group whose pruning test constrains most (the first of the best). -/
def pickR0 (pg K : List M3) : Option M3 :=
  (K.filter (fun x => !pg.contains x)).foldl
    (fun best x => match best with
      | none => some x
      | some b => if pruneScore x > pruneScore b then some x else some b) none

theorem pickR0_fold_mem {l : List M3} : ∀ (xs : List M3) (acc : Option M3), (∀ b, acc = some b → b ∈ l) →
    (∀ x ∈ xs, x ∈ l) → ∀ b, xs.foldl (fun best x => match best with
      | none => some x
      | some b => if pruneScore x > pruneScore b then some x else some b) acc = some b → b ∈ l
  | [], acc, hacc, _, b, h => hacc b h
  | x :: xs, acc, hacc, hxs, b, h => by
    simp only [List.foldl_cons] at h
    refine pickR0_fold_mem xs _ ?_ (fun y hy => hxs y (List.mem_cons_of_mem x hy)) b h
    intro c hc
    split at hc
    · simp only [Option.some.injEq] at hc; subst hc; exact hxs _ List.mem_cons_self
    · split at hc
      · simp only [Option.some.injEq] at hc; subst hc; exact hxs _ List.mem_cons_self
      · rename_i b' _ _; simp only [Option.some.injEq] at hc; subst hc; exact hacc _ rfl

theorem pickR0_spec {pg K : List M3} {R0 : M3} (h : pickR0 pg K = some R0) : R0 ∈ K ∧ R0 ∉ pg := by
  have hm := pickR0_fold_mem (l := K.filter (fun x => !pg.contains x)) _ none (fun _ h => by simp at h)
    (fun x hx => hx) R0 h
  have := List.mem_filter.mp hm
  exact ⟨this.1, by simpa using this.2⟩

def forK (H : List Op) (pg : List M3) (K : List M3) : Option (List (List Op)) :=
  match pickR0 pg K with
  | some R0 => match rorder R0 with
    | some m => tCands H K R0 m
    | none => none
  | none => none

/-- The certificate for the t-supergroups of a structure, relative to the rotations `holo` it is given: H holds the
identity and has one operator per rotation (H written in a primitive basis of its lattice: an H given in a centred
cell, whose centrings repeat the identity rotation, is refused); the closure of H's point group with each rotation
given is a group; for every good candidate point group, every translation passing the pruning test is decided; and the
t-supergroups found equal the engine's list. -/
def tOk (H : List Op) (holo : List M3) (rawT : List (List Op)) : Bool :=
  let pg := rotsOf H
  H.contains Op.one && decide (H.map (·.r)).Nodup && holo.all (fun x => pg.contains x || capOk (x :: pg)) &&
  match allSome (forK H pg) ((kList pg holo).filter (kGood pg holo)) with
  | some lists =>
    let found := lists.flatten
    found.all (fun e => rawT.any (sameO · e)) && rawT.all (fun L => found.any (sameO L ·))
  | none => false

theorem nodup_map_of_inj {l : List Op} (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, a.r = b.r → a = b) :
    (l.map (·.r)).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨fun ⟨y, hy, hyx⟩ => hl.1 ?_, ih hl.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
    rw [← hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hyx]; exact hy

/-- A group list G that keeps H's translations (two operators of G with the same rotation differ by an operator of H
whose rotation is the identity) has one operator per rotation when H has one and holds the identity (both checked by
`tOk` and `tOkP`): the operator of H between them is then the identity. So `tOk_complete`'s one-operator-per-rotation
premise on G follows from acceptance and the definition of a t-supergroup, instead of being assumed. -/
theorem rot_nodup_of_keeps {H G : List Op} (hH1 : Op.one ∈ H) (hHrot : (H.map (·.r)).Nodup) (hnd : G.Nodup)
    (hred : ∀ x ∈ G, x.reduced = true)
    (hkeep : ∀ a ∈ G, ∀ b ∈ G, a.r = b.r → ∃ t ∈ H, t.r = M3.one ∧ a = t.mul b) : (G.map (·.r)).Nodup := by
  refine nodup_map_of_inj hnd fun a ha b hb hab => ?_
  obtain ⟨t, ht, htr, rfl⟩ := hkeep a ha b hb hab
  have h1 : t = Op.one := eq_of_rot hHrot ht hH1 htr
  subst h1
  exact Op.one_mul b (hred b hb)

/-- The heart of `tOk_complete` (and of `tOkP_complete`): when the closure test passes and every candidate point group's translations are
decided, every t-supergroup G of H whose rotations are among those given is, as a set, one of the groups found. -/
theorem tFound_complete {H : List Op} {holo : List M3} {lists : List (List (List Op))}
    (hclos : holo.all (fun x => (rotsOf H).contains x || capOk (x :: rotsOf H)) = true)
    (hlists : allSome (forK H (rotsOf H)) ((kList (rotsOf H) holo).filter (kGood (rotsOf H) holo)) = some lists)
    {G : List Op} (hc : ∀ a ∈ G, ∀ b ∈ G, a.mul b ∈ G) (h1 : Op.one ∈ G) (hnd : G.Nodup)
    (hrot : (G.map (·.r)).Nodup) (hG48 : G.length ≤ 48) (hred : ∀ x ∈ G, x.reduced = true) (hH : ∀ x ∈ H, x ∈ G)
    (hholo : ∀ x ∈ G, x.r ∈ holo) (hnew : ∃ x ∈ G, x.r ∉ rotsOf H)
    (hmax : ∀ K' : List M3, M3.one ∈ K' → (∀ a ∈ K', ∀ b ∈ K', a.mul b ∈ K') → (∀ k ∈ rotsOf H, k ∈ K') →
      (∀ k ∈ K', ∃ x ∈ G, x.r = k) → (∀ k ∈ K', k ∈ rotsOf H) ∨ (∀ x ∈ G, x.r ∈ K')) :
    ∃ e ∈ lists.flatten, ∀ x, x ∈ e ↔ x ∈ G := by
  generalize hpg : rotsOf H = pg at hclos hlists hnew hmax
  -- the rotations of G, as a list closed under the product
  have hKG : ∀ a ∈ G.map (·.r), ∀ b ∈ G.map (·.r), a.mul b ∈ G.map (·.r) := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact List.mem_map.mpr ⟨x.mul y, hc x hx y hy, rfl⟩
  have hpgG : ∀ k ∈ pg, k ∈ G.map (·.r) := by
    intro k hk
    rw [← hpg] at hk
    obtain ⟨x, hx, rfl⟩ := mem_rotsOf.mp hk
    exact List.mem_map.mpr ⟨x, hH x hx, rfl⟩
  -- the closure of pg with any rotation of G outside pg is a group inside G's rotations, hence all of them
  have hlen48 : (G.map (·.r)).length ≤ 48 := by simpa using hG48
  have hall : ∀ R ∈ G.map (·.r), R ∉ pg → (∀ k ∈ rcl (R :: pg), k ∈ G.map (·.r)) ∧
      (∀ x ∈ G, x.r ∈ rcl (R :: pg)) ∧ isSub (rcl (R :: pg)) (rcl (R :: pg)) = true := by
    intro R hR hRp
    have hRh : R ∈ holo := by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hR; exact hholo x hx
    have hRpg : ∀ k ∈ R :: pg, k ∈ G.map (·.r) := fun k hk => by
      rcases List.mem_cons.mp hk with rfl | hk; exact hR; exact hpgG k hk
    obtain ⟨c, hcap⟩ := rcap_some hKG hrot hlen48 7 hRpg
    rw [rcl_of hcap]
    have hsub0 := List.all_eq_true.mp hclos R hRh
    have hpgR : pg.contains R = false := by simpa using hRp
    rw [hpgR, Bool.false_or] at hsub0
    have hsub : isSub c c = true := by simpa only [capOk, hcap] using hsub0
    have hin : ∀ k ∈ c, k ∈ G.map (·.r) := rcap_sub hKG 7 hRpg hcap
    refine ⟨hin, ?_, hsub⟩
    have hs := hsub
    simp only [isSub, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hs
    obtain ⟨⟨hone, hcl⟩, _⟩ := hs
    rcases hmax _ hone hcl (fun k hk => rcap_mem 7 hcap k (List.mem_cons_of_mem R hk))
      (fun k hk => List.mem_map.mp (hin k hk)) with hle | hge
    · exact absurd (hle R (rcap_mem 7 hcap R List.mem_cons_self)) hRp
    · exact hge
  obtain ⟨x0, hx0, hx0p⟩ := hnew
  have hR0G : x0.r ∈ G.map (·.r) := List.mem_map.mpr ⟨x0, hx0, rfl⟩
  obtain ⟨hKcin, hKcall, hKcsub⟩ := hall x0.r hR0G hx0p
  -- a member of kList represents that closure
  have hRf : x0.r ∈ holo.filter (fun R => !pg.contains R) := List.mem_filter.mpr ⟨hholo x0 hx0, by simpa using hx0p⟩
  obtain ⟨K, hKl, hKs⟩ := (kList_fold_cover pg _ []).1 _ hRf
  have hKeq := sameM_iff.mp hKs
  -- K is good
  have hgood : kGood pg holo K = true := by
    simp only [kGood, isSub, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true]
    have hs := hKcsub
    simp only [isSub, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hs
    obtain ⟨⟨hone, hcl⟩, _⟩ := hs
    refine ⟨⟨fun k hk => ?_, ⟨⟨(hKeq _).mpr hone, fun a ha b hb => (hKeq _).mpr (hcl a ((hKeq a).mp ha) b ((hKeq b).mp hb))⟩, fun k hk => hk⟩⟩, fun k hk => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hKcin k ((hKeq k).mp hk)); exact hholo x hx
    · by_cases hkp : k ∈ pg
      · exact Or.inl hkp
      · right
        have hkG := hKcin k ((hKeq k).mp hk)
        obtain ⟨hin', hall', _⟩ := hall k hkG hkp
        refine sameM_iff.mpr fun y => ⟨fun hy => (hKeq y).mpr ?_, fun hy => ?_⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hin' y hy); exact hKcall x hx
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hKcin y ((hKeq y).mp hy)); exact hall' x hx
  have hKf : K ∈ (kList pg holo).filter (kGood pg holo) := List.mem_filter.mpr ⟨hKl, hgood⟩
  -- every rotation of G is in K, and every element of K is a rotation of G
  have hGK : ∀ x ∈ G, x.r ∈ K := fun x hx => (hKeq _).mpr (hKcall x hx)
  have hKG : ∀ k ∈ K, ∃ x ∈ G, x.r = k := fun k hk => List.mem_map.mp (hKcin k ((hKeq k).mp hk))
  obtain ⟨cands, hforK, hcands⟩ := allSome_mem hlists K hKf
  unfold forK at hforK
  split at hforK
  · rename_i R0 hR0
    obtain ⟨hR0K, hR0p⟩ := pickR0_spec hR0
    split at hforK
    · rename_i m hm
      have hpow := rorder_spec hm
      obtain ⟨g, hg, hgr⟩ := hKG R0 hR0K
      have hgred := hred g hg
      simp only [Op.reduced, Bool.and_eq_true, decide_eq_true_eq] at hgred
      have ht : g.t ∈ grid72 := mem_grid72 hgred.1.1.1.1.1 hgred.1.1.1.1.2 hgred.1.1.1.2 hgred.1.1.2 hgred.1.2 hgred.2
      have hprune : (tsum R0 g.t m).red = ⟨0, 0, 0⟩ := by rw [← hgr]; exact prune hc h1 hrot hg (by rw [hgr]; exact hpow)
      have hsurv : g.t ∈ grid72.filter (fun t => (tsum R0 t m).red == ⟨0, 0, 0⟩) :=
        List.mem_filter.mpr ⟨ht, by simp [hprune]⟩
      unfold tCands at hforK
      obtain ⟨steps, hsteps, rfl⟩ := Option.map_eq_some_iff.mp hforK
      obtain ⟨res, hres, hresin⟩ := allSome_mem hsteps g.t hsurv
      have hgeq : (⟨R0, g.t⟩ : Op) = g := by rw [← hgr]
      -- the capped closure of H and g is not abandoned and lies in G
      have hSG : ∀ x ∈ H ++ [⟨R0, g.t⟩], x ∈ G := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hH x hx
        · rw [List.mem_singleton.mp hx, hgeq]; exact hg
      have hGlen : G.length ≤ K.length := by
        have := List.Nodup.length_le_of_subset hrot (fun k hk => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk; exact hGK x hx)
        simpa using this
      obtain ⟨e, he⟩ := ocap_some hc hnd hGlen 7 hSG
      unfold tStep at hres
      rw [he] at hres
      simp only at hres
      have heG := ocap_sub hc 7 hSG he
      have hemem := ocap_mem 7 he
      have hend := ocap_nodup 6 he
      split at hres
      · rename_i hcl
        -- e is closed, holds H and g, lies in G: its rotations cover K, one operator each
        have hemap : (e.map (·.r)).Nodup := by
          exact nodup_map_of_inj hend (fun a ha b hb hab => eq_of_rot hrot (heG a ha) (heG b hb) hab)
        have hcover : K.all (fun k => e.any (fun y => y.r == k)) = true := by
          simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq]
          intro k hk
          have hecl : ∀ a ∈ e.map (·.r), ∀ b ∈ e.map (·.r), a.mul b ∈ e.map (·.r) := by
            simp only [closedO, List.all_eq_true, List.contains_iff_mem] at hcl
            intro a ha b hb
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
            exact List.mem_map.mpr ⟨x.mul y, hcl x hx y hy, rfl⟩
          have hsubR : ∀ k ∈ rcl (R0 :: pg), k ∈ e.map (·.r) := by
            refine rcl_sub (fun k hk => ?_) hecl
            rcases List.mem_cons.mp hk with rfl | hk
            · exact List.mem_map.mpr ⟨⟨k, g.t⟩, hemem _ (List.mem_append.mpr (Or.inr (List.mem_singleton_self _))), rfl⟩
            · rw [← hpg] at hk
              obtain ⟨x, hx, rfl⟩ := mem_rotsOf.mp hk
              exact List.mem_map.mpr ⟨x, hemem x (List.mem_append.mpr (Or.inl hx)), rfl⟩
          have hg2 : K.all (fun x => pg.contains x || sameM (rcl (x :: pg)) K) = true := by
            simp only [kGood, Bool.and_eq_true] at hgood; exact hgood.2
          have hgood' := List.all_eq_true.mp hg2 R0 hR0K
          have hpR : pg.contains R0 = false := by simpa using hR0p
          rw [hpR, Bool.false_or] at hgood'
          obtain ⟨y, hy, hyk⟩ := List.mem_map.mp (hsubR k ((sameM_iff.mp hgood' k).mpr hk))
          exact ⟨y, hy, hyk⟩
        rw [if_pos (by simp [hemap, hcover])] at hres
        simp only [Option.some.injEq] at hres
        subst hres
        have hein : e ∈ lists.flatten := List.mem_flatten.mpr ⟨_, hcands, List.mem_filterMap.mpr ⟨some e, hresin, rfl⟩⟩
        -- e is all of G: each operator of G has its rotation's operator in e, the same one
        have heqG : ∀ x, x ∈ e ↔ x ∈ G := by
          intro x
          refine ⟨fun hx => heG x hx, fun hx => ?_⟩
          have hk := hGK x hx
          simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at hcover
          obtain ⟨y, hy, hyx⟩ := hcover _ hk
          rw [eq_of_rot hrot hx (heG y hy) hyx.symm]; exact hy
        exact ⟨e, hein, heqG⟩
      · simp at hres
    · simp at hforK
  · simp at hforK

/-- `tOk_complete`: when `tOk` accepts, every t-supergroup G of H whose rotations are among those given (a repeat-free group list
of reduced operators keeping H's translations, two of its operators with the same rotation differing by an operator of
H with the identity rotation, at most 48 of them as for every crystallographic point group, holding H, with a rotation
outside H's point group, H's point group maximal among the groups of its rotations) is, as a set, in the engine's
list. That G has one operator per rotation is not assumed: acceptance checks that H has (`tOk`), and it follows
(`rot_nodup_of_keeps`). -/
theorem tOk_complete {H : List Op} {holo : List M3} {rawT : List (List Op)} (h : tOk H holo rawT = true)
    {G : List Op} (hc : ∀ a ∈ G, ∀ b ∈ G, a.mul b ∈ G) (h1 : Op.one ∈ G) (hnd : G.Nodup)
    (hkeep : ∀ a ∈ G, ∀ b ∈ G, a.r = b.r → ∃ t ∈ H, t.r = M3.one ∧ a = t.mul b) (hG48 : G.length ≤ 48)
    (hred : ∀ x ∈ G, x.reduced = true) (hH : ∀ x ∈ H, x ∈ G)
    (hholo : ∀ x ∈ G, x.r ∈ holo) (hnew : ∃ x ∈ G, x.r ∉ rotsOf H)
    (hmax : ∀ K' : List M3, M3.one ∈ K' → (∀ a ∈ K', ∀ b ∈ K', a.mul b ∈ K') → (∀ k ∈ rotsOf H, k ∈ K') →
      (∀ k ∈ K', ∃ x ∈ G, x.r = k) → (∀ k ∈ K', k ∈ rotsOf H) ∨ (∀ x ∈ G, x.r ∈ K')) :
    ∃ L ∈ rawT, ∀ x, x ∈ L ↔ x ∈ G := by
  simp only [tOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hone, hHrot⟩, hclos⟩, hmain⟩ := h
  have hrot := rot_nodup_of_keeps (by simpa using hone) (by simpa using hHrot) hnd hred hkeep
  split at hmain
  · rename_i lists hlists
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hmain
    obtain ⟨e, hein, heqG⟩ := tFound_complete hclos hlists hc h1 hnd hrot hG48 hred hH hholo hnew hmax
    obtain ⟨L, hL, hLe⟩ := hmain.1 e hein
    exact ⟨L, hL, fun x => ((sameO_iff.mp hLe) x).trans (heqG x)⟩
  · simp at hmain

end Antza
