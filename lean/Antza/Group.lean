import Antza.Op
import Std.Data.HashSet

/-!
# Generated groups and the subgroup checker

A certificate says that H is a subgroup of G of index n, each given by generators. The checker does not trust the
program that wrote it: it is handed the lists of elements with a *witness word* for each (element `k` is an earlier
element times a generator), and it checks

* the words (`wordsOk`), so every listed element is a word in the generators (`wordsOk_sound`);
* that the generators are in their list, so with closure the list is exactly the generated group;
* closure, the identity, no repeats, H inside G and |G| = n · |H| (`checkSub`).

The lists are computed by `closureW`, which is ordinary, unproved code: if it were wrong, the checks would refuse,
never accept something false. `checkCert_sound` states what an accepted certificate means.
-/

namespace Antza

/-- `x` is a word in the generators: the identity, or a word times a generator. -/
inductive Generated (gens : List Op) : Op → Prop
  | one : Generated gens Op.one
  | step {a g : Op} : Generated gens a → g ∈ gens → Generated gens (a.mul g)

/-- The witness words of the elements after `pre`: each one is `pre[i] * gens[j]` for an earlier `i`. -/
def wordsOkAux (gens : List Op) : List Op → List Op → List (Nat × Nat) → Bool
  | _, [], [] => true
  | pre, x :: xs, (i, j) :: ws =>
    (match pre[i]?, gens[j]? with
     | some a, some g => x == a.mul g
     | _, _ => false) && wordsOkAux gens (pre ++ [x]) xs ws
  | _, _, _ => false

/-- The list starts with the identity and every later element has a valid witness word. -/
def wordsOk (gens els : List Op) (words : List (Nat × Nat)) : Bool :=
  match els, words with
  | x :: xs, _ :: ws => x == Op.one && wordsOkAux gens [x] xs ws
  | _, _ => false

theorem wordsOkAux_sound (gens : List Op) : ∀ (pre xs : List Op) (ws : List (Nat × Nat)),
    (∀ y ∈ pre, Generated gens y) → wordsOkAux gens pre xs ws = true → ∀ y ∈ xs, Generated gens y
  | _, [], [], _, _ => by simp
  | _, [], _ :: _, _, h => by simp [wordsOkAux] at h
  | _, _ :: _, [], _, h => by simp [wordsOkAux] at h
  | pre, x :: xs, (i, j) :: ws, hpre, h => by
    simp only [wordsOkAux, Bool.and_eq_true] at h
    obtain ⟨hx, hrest⟩ := h
    have gx : Generated gens x := by
      split at hx
      · rename_i a g ha hg
        have hxe : x = a.mul g := beq_iff_eq.mp hx
        subst hxe
        exact Generated.step (hpre a (List.mem_of_getElem? ha)) (List.mem_of_getElem? hg)
      · simp at hx
    intro y hy
    cases hy with
    | head => exact gx
    | tail _ hy =>
      refine wordsOkAux_sound gens (pre ++ [x]) xs ws ?_ hrest y hy
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hpre z hz
      · rw [List.mem_singleton.mp hz]; exact gx

/-- `wordsOk_sound`: if the witness words check, every listed element is a word in the generators. -/
theorem wordsOk_sound {gens els : List Op} {words : List (Nat × Nat)} (h : wordsOk gens els words = true) :
    ∀ y ∈ els, Generated gens y := by
  unfold wordsOk at h
  split at h
  · rename_i x xs _ ws
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hx : x = Op.one := beq_iff_eq.mp h1
    intro y hy
    cases hy with
    | head => rw [hx]; exact Generated.one
    | tail _ hy =>
      exact wordsOkAux_sound gens [x] xs ws (by
        intro z hz; rw [List.mem_singleton.mp hz, hx]; exact Generated.one) h2 y hy
  · simp at h

theorem wordsOk_head {gens els : List Op} {words : List (Nat × Nat)} (h : wordsOk gens els words = true) :
    Op.one ∈ els := by
  unfold wordsOk at h
  split at h
  · rename_i x xs _ ws
    simp only [Bool.and_eq_true] at h
    rw [← (beq_iff_eq.mp h.1 : x = Op.one)]
    exact List.mem_cons_self
  · simp at h

/-- Closed under the product. Membership is looked up in a hash set of the list (quadratic, not cubic);
`closed_iff` says what it means, through Std's `contains_ofList`. -/
def closed (S : List Op) : Bool :=
  let h := Std.HashSet.ofList S
  S.all fun a => S.all fun b => h.contains (a.mul b)

/-- Reduced operators, closed, with the identity, without repeats, every element with an inverse in the list (the
inverse test, so that Lagrange's theorem applies to what is accepted, `Lagrange.lean`). -/
def groupOk (S : List Op) : Bool :=
  S.all Op.reduced && closed S && S.contains Op.one && decide S.Nodup &&
    S.all (fun a => S.any fun b => a.mul b == Op.one && b.mul a == Op.one)

/-- «H is a subgroup of G of index n», on lists of reduced operators modulo the lattice. The cheap tests come
first, so that a false claim is refused before the cubic closure test runs. -/
def checkSub (G H : List Op) (n : Nat) : Bool :=
  G.length == n * H.length && H.all (fun x => G.contains x) && groupOk G && groupOk H

theorem closed_iff {S : List Op} : closed S = true ↔ ∀ a ∈ S, ∀ b ∈ S, a.mul b ∈ S := by
  simp [closed, List.all_eq_true, Std.HashSet.contains_ofList]

/-- `checkSub_sound`, `checkCert_sound` (the checker's half): what `checkSub` accepting means. -/
theorem checkSub_sound {G H : List Op} {n : Nat} (h : checkSub G H n = true) :
    (∀ a ∈ G, ∀ b ∈ G, a.mul b ∈ G) ∧ (∀ a ∈ H, ∀ b ∈ H, a.mul b ∈ H) ∧
    Op.one ∈ H ∧ (∀ x ∈ H, x ∈ G) ∧ G.Nodup ∧ H.Nodup ∧ G.length = n * H.length := by
  simp only [checkSub, groupOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hlen, hsub⟩, ⟨⟨⟨⟨_, hG⟩, _⟩, hGn⟩, _⟩⟩, ⟨⟨⟨⟨_, hH⟩, h1⟩, hHn⟩, _⟩⟩ := h
  refine ⟨closed_iff.mp hG, closed_iff.mp hH, ?_, ?_, hGn, hHn, hlen⟩
  · simpa using h1
  · simpa [List.all_eq_true] using hsub

/-- In a list closed under the product, with the identity and the generators, every word in the generators. -/
theorem generated_mem {gens S : List Op} (hc : ∀ a ∈ S, ∀ b ∈ S, a.mul b ∈ S) (h1 : Op.one ∈ S)
    (hg : ∀ g ∈ gens, g ∈ S) : ∀ x, Generated gens x → x ∈ S := by
  intro x hx
  induction hx with
  | one => exact h1
  | step _ hgm ih => exact hc _ ih _ (hg _ hgm)

/-- A subgroup certificate as the checker reads it: the generators, the claimed index, and the two lists with
their witness words (computed by `closureW`, not trusted). -/
structure Claim where
  gGens : List Op
  hGens : List Op
  index : Nat
  G : List Op
  wG : List (Nat × Nat)
  H : List Op
  wH : List (Nat × Nat)

def checkCert (c : Claim) : Bool :=
  wordsOk c.gGens c.G c.wG && wordsOk c.hGens c.H c.wH &&
  c.gGens.all (fun g => c.G.contains g) && c.hGens.all (fun g => c.H.contains g) && checkSub c.G c.H c.index

/-- `checkSub_sound`, `checkCert_sound`: an accepted certificate means that the group generated by H's generators lies inside the group generated
by G's, both listed exactly and without repeats, and that the first has `index` times as many elements. -/
theorem checkCert_sound {c : Claim} (h : checkCert c = true) :
    (∀ x, Generated c.gGens x ↔ x ∈ c.G) ∧ (∀ x, Generated c.hGens x ↔ x ∈ c.H) ∧
    (∀ x ∈ c.H, x ∈ c.G) ∧ c.G.Nodup ∧ c.H.Nodup ∧ c.G.length = c.index * c.H.length := by
  simp only [checkCert, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hwG, hwH⟩, hgG⟩, hgH⟩, hs⟩ := h
  obtain ⟨cG, cH, _, sub, nG, nH, len⟩ := checkSub_sound hs
  have gG : ∀ g ∈ c.gGens, g ∈ c.G := by simpa [List.all_eq_true] using hgG
  have gH : ∀ g ∈ c.hGens, g ∈ c.H := by simpa [List.all_eq_true] using hgH
  refine ⟨fun x => ⟨generated_mem cG (wordsOk_head hwG) gG x, wordsOk_sound hwG x⟩,
          fun x => ⟨generated_mem cH (wordsOk_head hwH) gH x, wordsOk_sound hwH x⟩, sub, nG, nH, len⟩

/-- The group generated by `gens`, identity first, with the witness word of every element (breadth first).
Ordinary code, not trusted: `checkCert` verifies what it returns. `none` above `limit` elements. -/
def closureW (gens : List Op) (limit : Nat := 1000) : Option (List Op × List (Nat × Nat)) := Id.run do
  let gs := gens.toArray
  let mut els : Array Op := #[Op.one]
  let mut words : Array (Nat × Nat) := #[(0, 0)]
  let mut seen : Std.HashSet Op := (∅ : Std.HashSet Op).insert Op.one
  let mut k := 0
  for _ in [0:limit + 1] do
    if k ≥ els.size then break
    for j in [0:gs.size] do
      let x := els[k]!.mul gs[j]!
      if !seen.contains x then
        seen := seen.insert x
        els := els.push x
        words := words.push (k, j)
    k := k + 1
  if k < els.size || els.size > limit then return none
  return some (els.toList, words.toList)

/-- The claim of a certificate, with the lists computed here. -/
def mkClaim (gGens hGens : List Op) (index : Nat) : Option Claim := do
  let (G, wG) ← closureW gGens
  let (H, wH) ← closureW hGens
  return { gGens, hGens, index, G, wG, H, wH }

end Antza
