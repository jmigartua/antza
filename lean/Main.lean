import Antza
import Lean.Data.Json

/-!
# `antzalean`: the Lean side of the checks

  antzalean groups FILE   differential test 1: for each setting in `pseudo groups`'s JSON, the closure of its
                           generators computed here equals the operators diff-ref-struct lists.
  antzalean certs FILE    every certificate in `pseudo inclusions`'s JSON is checked by `checkCert`
                           (whose meaning is `checkCert_sound`).
  antzalean mutants FILE  every certificate made false three ways (index + 1; G and H swapped; a generator of H
                           replaced by an operator outside G) must be refused.
  antzalean transforms FILE  every transformation certificate of `pseudo transforms` checked by `checkTr` (both
                           ways, generators and lattice translations), and two false variants of each refused (the
                           target replaced by a group whose point group has another order; P halved).
  antzalean normalisers FILE  every normaliser element of `pseudo normalisers` checked by `checkTr` (it carries the
                           group onto itself both ways, `checkTr_sound`), and for each type one false variant refused (an element
                           moved by 1/24 along a direction that is not free).
  antzalean kcerts FILE   every maximal k-subgroup of `pseudo maximal-k`: G's generators and lattice translations
                           conjugated by the class's transformation Q (recomputed here by `conjOp`) must be the listed
                           generators of G in the subgroup lattice's basis; Q is validated (d ≠ 0, and `checkTr` both
                           ways between the parent's group in the old basis and the listed group in the new, CP10,
                           `kcert_sound`); and there `checkCert` must accept H as a subgroup of the stated index. False
                           variants refused: the index + 1, one per class; and Q made false (d = 0, P halved) with the
                           generators recomputed from it, so that only the validation of Q can refuse them.
  antzalean sublattices FILE  every sublattice certificate of `pseudo sublattices` checked by `keptOk` (`keptOk_sound`), and
                           two false variants of each (a witness entry changed; the basis taken out of Hermite form)
                           refused.
  antzalean complete-primitive GROUPS SUBLATTICES_PRIMITIVE  DOM-1 (D43): each setting's primitive basis of its
                           translation lattice L checked by `latticeOk`, then the engine's kept sublattices of L
                           (`antza sublattices-primitive`) against Lean's own enumeration on the rotations P⁻¹ R P
                           (`completePrimOk_sound`); false variants refused, among them the conventional rotations.
  antzalean cross-sublattices GROUPS SUBLATTICES_PRIMITIVE SUBLATTICES  DOM-1 (iii): each conventional list of index m
                           equals, lattice for lattice, Lean's primitive list of index c·m inside Z³ (`crossOk_sound`).

  antzalean supergroups-complete FILE…  for each `antza supergroups-of` output (or any file of that shape), the
                           k- and t-supergroups proved complete (`kOk_complete`, `tOk_complete`, `tOkP_complete`). An H
                           given in a centred cell (repeating a rotation; N130) is checked in a primitive basis of its
                           lattice certified by `latticeOk` (`raw.basis72` or Lean's own), the candidates written there,
                           the verdict carried back to the user's cell (`tOkC_complete`, `tOkPC_complete`, `kOkC_complete`,
                           `kOkC_sound`).

  antzalean closure-mutants GROUPS NORMALISERS TRANSFORMS DOMAINS MAXIMAL_T SUPERGROUPS… [--kcerts MAXIMAL_K]
                           CP1's named test: every family that reads a list closed here, run with two deliberately
                           wrong closure routines (closureW's list without its last element; with an operator outside
                           the group appended), must refuse every item whose verdict reads such a list (kcerts, which
                           closes the parent's generators since CP10, when its file is given).
  antzalean maxt-complete GROUPS MAXIMAL_T  CP3 (T36–T38): the maximal t-subgroups of each of the 230 types are its
                           classes of maximal t-subgroups, each exactly once (`maxtOk_sound`).

Every list closed here is read through `closureBy` (CP1, D43, `Closure.lean`): closureW's list is used only when its
witness words, its generators and the group tests check (`genOk`), so the theorems conclude about the group the stated
generators generate (`closureBy_sound`, `groups_generated`, `normaliser_generated`, `transform_generated`,
`domains_generated`, `kOk_complete`, `kOk_sound`, `maxtOk_sound`, `kcert_sound`), whatever routine closed it.

Exit status 1 when anything disagrees, is refused, or a false mutant is accepted.
-/

open Lean Antza

def opOfJson (j : Json) : Except String Op := do
  let ints ← (← j.getArr?).toList.mapM (fun x => x.getInt?)
  match Op.ofInts ints with
  | some o => pure o
  | none => throw "an operator needs twelve integers"

def opsOfJson (j : Json) : Except String (List Op) := do
  (← j.getArr?).toList.mapM opOfJson

def readJson (path : String) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

def ok {α} (x : Except String α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

/-- The same elements as sets (`sameH_iff`) and as many: with `a` a group list (no repeats), `b` has none either. -/
def sameSet (a b : List Op) : Bool := a.length == b.length && sameH a b

/-- What a runner reports: its exit status, and how many of its items whose verdict reads a closed list it accepted,
out of how many (for CP1's named test). -/
structure Run where
  status : UInt32
  accepted : Nat
  total : Nat

def runGroups (cw : Closer) (say : String → IO Unit) (path : String) : IO Run := do
  let gs ← ok ((← readJson path).getObjValAs? (Array Json) "groups")
  let mut agree := 0
  let mut bad : Array String := #[]
  for g in gs do
    let hall ← ok (g.getObjValAs? String "hall")
    let gens ← ok (opsOfJson (g.getObjValD "gens"))
    let ops ← ok (opsOfJson (g.getObjValD "ops"))
    match closureBy cw gens 1000 with
    | some els => if sameSet els ops then agree := agree + 1 else bad := bad.push hall
    | none => bad := bad.push s!"{hall} (closure refused)"
  say s!"differential test 1: {agree} of {gs.size} settings agree (the group generated by the generators, its closure validated, = diff-ref-struct's operators, `groups_generated`)"
  for b in bad do say s!"  differs: {b}"
  return { status := if bad.isEmpty then 0 else 1, accepted := agree, total := gs.size }

structure Cert where
  id : String
  gGens : List Op
  hGens : List Op
  index : Nat

def readCerts (path : String) : IO (Array Cert) := do
  let cs ← ok ((← readJson path).getObjValAs? (Array Json) "certificates")
  cs.mapM fun c => do
    let id ← ok (c.getObjValAs? String "id")
    let index ← ok (c.getObjValAs? Nat "index")
    let gGens ← ok (opsOfJson ((c.getObjValD "G").getObjValD "gens"))
    let hGens ← ok (opsOfJson ((c.getObjValD "H").getObjValD "gens"))
    pure { id, gGens, hGens, index }

def accepts (gGens hGens : List Op) (index : Nat) : Bool :=
  match mkClaim gGens hGens index with
  | some c => checkCert c
  | none => false

def runCerts (path : String) : IO UInt32 := do
  let cs ← readCerts path
  let refused := cs.filter (fun c => !accepts c.gGens c.hGens c.index)
  IO.println s!"certificates: {cs.size - refused.size} of {cs.size} accepted by checkCert (`checkCert_sound`)"
  for c in refused do IO.println s!"  refused: {c.id}"
  return if refused.isEmpty then 0 else 1

/-- An operator outside G: a generator of H moved by 1/72 along a, then along b, until it leaves G. -/
def outside (G : List Op) (h : Op) : Option Op :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)].findSome? fun (dx, dy, dz) =>
    let x : Op := ⟨h.r, (V3.mk (h.t.x + dx) (h.t.y + dy) (h.t.z + dz)).red⟩
    if G.contains x then none else some x

def runMutants (path : String) : IO UInt32 := do
  let cs ← readCerts path
  let mut made := 0
  let mut wrong : Array String := #[]
  for c in cs do
    -- 1. the index changed
    made := made + 1
    if accepts c.gGens c.hGens (c.index + 1) then wrong := wrong.push s!"{c.id} index+1"
    -- 2. G and H swapped (false for an index above 1)
    made := made + 1
    if accepts c.hGens c.gGens c.index then wrong := wrong.push s!"{c.id} swapped"
    -- 3. a generator of H replaced by an operator outside G, so H is no longer inside G
    match closureBy closureRoutine c.gGens 1000, c.hGens with
    | some G, h :: rest =>
      match outside G h with
      | some x =>
        made := made + 1
        if accepts c.gGens (x :: rest) c.index then wrong := wrong.push s!"{c.id} outside"
      | none => pure ()
    | _, _ => pure ()
  IO.println s!"mutation test: {made - wrong.size} of {made} false certificates refused"
  for w in wrong do IO.println s!"  accepted although false: {w}"
  return if wrong.isEmpty then 0 else 1

def m3OfJson (j : Json) : Except String M3 := do
  match ← (← j.getArr?).toList.mapM (fun x => x.getInt?) with
  | [a, b, c, d, e, f, g, h, i] => pure ⟨a, b, c, d, e, f, g, h, i⟩
  | _ => throw "a matrix needs nine integers"

def runSublattices (path : String) : IO UInt32 := do
  let cs ← ok ((← readJson path).getObjValAs? (Array Json) "certificates")
  let mut accepted := 0
  let mut mutants := 0
  let mut bad : Array String := #[]
  for c in cs do
    let H ← ok (m3OfJson (c.getObjValD "H"))
    let hn ← ok (c.getObjValAs? Nat "hall_number")
    let n ← ok (c.getObjValAs? Int "index")
    let pairs ← ok (c.getObjValAs? (Array Json) "kept")
    let rx ← pairs.toList.mapM fun p => do
      let a ← ok p.getArr?
      pure (← ok (m3OfJson a[0]!), ← ok (m3OfJson a[1]!))
    let good := H.isHNF && H.det == n && rx.all (fun (R, X) => keptOk H R X)
    if good then accepted := accepted + 1 else bad := bad.push s!"{hn} index {n}"
    -- false variants: a witness entry changed, and the basis out of Hermite form
    match rx with
    | (R, X) :: _ =>
      mutants := mutants + 1
      if keptOk H R { X with a11 := X.a11 + 1 } then bad := bad.push s!"{hn} index {n}: wrong witness accepted"
    | [] => pure ()
    mutants := mutants + 1
    if ({ H with a12 := H.a12 + H.a11 } : M3).isHNF then bad := bad.push s!"{hn} index {n}: basis out of Hermite form accepted"
  IO.println s!"sublattices: {accepted} of {cs.size} certificates accepted by keptOk (`keptOk_sound`); {mutants} false variants refused unless listed"
  for b in bad do IO.println s!"  {b}"
  return if bad.isEmpty then 0 else 1

/-- for each of the 530 settings and each index 1..4, the engine's list of kept sublattices (data/
sublattices.json) equals Lean's own (`hnfList` filtered by `keptBy` under the setting's rotations, from data/groups.json,
itself checked by differential test 1): `completeOk`, whose meaning is `completeOk_sound`. False variants: a sublattice dropped from a
list, and one not kept added; both must be refused. -/
def runComplete (groupsPath subPath : String) : IO UInt32 := do
  let gs ← ok ((← readJson groupsPath).getObjValAs? (Array Json) "groups")
  let cs ← ok ((← readJson subPath).getObjValAs? (Array Json) "certificates")
  let maxIndex ← ok ((← readJson subPath).getObjValAs? Nat "max_index")
  let mut listed : Std.HashMap (Nat × Nat) (List M3) := {}
  for c in cs do
    let hn ← ok (c.getObjValAs? Nat "hall_number")
    let n ← ok (c.getObjValAs? Nat "index")
    let H ← ok (m3OfJson (c.getObjValD "H"))
    listed := listed.insert (hn, n) (H :: (listed.getD (hn, n) []))
  let mut accepted := 0
  let mut total := 0
  let mut mutants := 0
  let mut bad : Array String := #[]
  for g in gs do
    let hn ← ok (g.getObjValAs? Nat "hall_number")
    let ops ← ok (opsOfJson (g.getObjValD "ops"))
    let rots := (ops.map (·.r)).eraseDups
    for n in (List.range (maxIndex + 1)).drop 1 do
      total := total + 1
      let E := listed.getD (hn, n) []
      if completeOk rots E n then accepted := accepted + 1 else bad := bad.push s!"{hn} index {n}"
      -- false variant 1: a listed sublattice dropped
      match E with
      | _ :: rest =>
        mutants := mutants + 1
        if completeOk rots rest n then bad := bad.push s!"{hn} index {n}: a list with one missing accepted"
      | [] => pure ()
      -- false variant 2: a Hermite form of this index that some rotation does not keep, added
      match (hnfList n).find? (fun S => !(rots.all (keptBy S))) with
      | some S =>
        mutants := mutants + 1
        if completeOk rots (S :: E) n then bad := bad.push s!"{hn} index {n}: a sublattice not kept accepted"
      | none => pure ()
  IO.println s!"complete: {accepted} of {total} lists of kept sublattices (530 settings, index 1..{maxIndex}) equal Lean's own enumeration (`hnfList_complete`–`completeOk_sound`); {mutants} false variants refused unless listed"
  for b in bad do IO.println s!"  {b}"
  return if bad.isEmpty then 0 else 1

/-- DOM-1 (D43): the primitive bases of `antza sublattices-primitive` (`antza-sublattices/2`): Hall number ↦ (72 P,
the centring c the engine states). -/
def primSettings (j : Json) : IO (Std.HashMap Nat (M3 × Nat)) := do
  let mut m : Std.HashMap Nat (M3 × Nat) := {}
  for s in ← ok (j.getObjValAs? (Array Json) "settings") do
    let hn ← ok (s.getObjValAs? Nat "hall_number")
    let B ← ok (m3OfJson (s.getObjValD "basis72"))
    let c ← ok (s.getObjValAs? Nat "centring")
    m := m.insert hn (B, c)
  return m

/-- The certificates of a sublattice file, by (Hall number, index), and how many. -/
def listedSublattices (j : Json) : IO (Std.HashMap (Nat × Nat) (List M3) × Nat) := do
  let cs ← ok (j.getObjValAs? (Array Json) "certificates")
  let mut listed : Std.HashMap (Nat × Nat) (List M3) := {}
  for c in cs do
    let hn ← ok (c.getObjValAs? Nat "hall_number")
    let n ← ok (c.getObjValAs? Nat "index")
    let H ← ok (m3OfJson (c.getObjValD "H"))
    listed := listed.insert (hn, n) (H :: listed.getD (hn, n) [])
  return (listed, cs.size)

/-- c = [L : ℤ³] = 72³ / det M, recomputed here (literal 72, D16). -/
def centringOf (M : M3) : Option Nat :=
  if 0 < M.det ∧ (72 * 72 * 72) % M.det = 0 then some ((72 * 72 * 72) / M.det).toNat else none

/-- The centring translations of a setting: its operators with the identity rotation and a nonzero translation. -/
def centrings (ops : List Op) : List V3 :=
  (ops.filter (fun o => o.r == M3.one && o.t != ⟨0, 0, 0⟩)).map (·.t)

def sameM3 (a b : List M3) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

/-- DOM-1 (ii): for each of the 530 settings, the engine's primitive basis checked by `latticeOk` (72 P spans 72 L)
and the centring c recomputed; then for each index 1..4 the engine's list of kept sublattices of L (data/
sublattices-primitive.json) equals Lean's own, `completeOk` unchanged on the rotations written as P⁻¹ R P
(`completePrimOk`, whose meaning is `completePrimOk_sound`). False variants: for each centred setting the conventional
basis 72 I given as L's; for every setting the basis with a column doubled; per list a sublattice dropped and one not
kept added; and, where they select another list, the conventional rotations given in place of P⁻¹ R P. -/
def runCompletePrimitive (groupsPath primPath : String) : IO UInt32 := do
  let gs ← ok ((← readJson groupsPath).getObjValAs? (Array Json) "groups")
  let pj ← readJson primPath
  let fmt ← ok (pj.getObjValAs? String "format")
  let maxIndex ← ok (pj.getObjValAs? Nat "max_index")
  let settings ← primSettings pj
  let (listed, certs) ← listedSublattices pj
  let mut accepted := 0
  let mut total := 0
  let mut bases := 0
  let mut centred := 0
  let mut mutants := 0
  let mut convMutants := 0
  let mut bad : Array String := #[]
  if fmt != "antza-sublattices/2" then bad := bad.push s!"{primPath}: format {fmt}, not antza-sublattices/2"
  for g in gs do
    let hn ← ok (g.getObjValAs? Nat "hall_number")
    let ops ← ok (opsOfJson (g.getObjValD "ops"))
    let rots := (ops.map (·.r)).eraseDups
    let cents := centrings ops
    match settings.get? hn with
    | none => bad := bad.push s!"{hn}: no primitive basis"
    | some (M, c) =>
      if latticeOk M cents && rots.all (keptBy M) && centringOf M == some c then bases := bases + 1
      else bad := bad.push s!"{hn}: the primitive basis refused (latticeOk, kept by the rotations, or the centring {c})"
      if c > 1 then
        centred := centred + 1
        mutants := mutants + 1
        if latticeOk (M3.smul 72 M3.one) cents then bad := bad.push s!"{hn}: the conventional basis accepted as one of L"
      mutants := mutants + 1
      if latticeOk { M with a11 := 2 * M.a11, a21 := 2 * M.a21, a31 := 2 * M.a31 } cents then
        bad := bad.push s!"{hn}: a basis with a column doubled accepted"
      let rotsP := primRots M rots
      for n in (List.range (maxIndex + 1)).drop 1 do
        total := total + 1
        let E := listed.getD (hn, n) []
        if completePrimOk M cents rots E n then accepted := accepted + 1 else bad := bad.push s!"{hn} index {n}"
        match E with
        | _ :: rest =>
          mutants := mutants + 1
          if completePrimOk M cents rots rest n then bad := bad.push s!"{hn} index {n}: a list with one missing accepted"
        | [] => pure ()
        match (hnfList n).find? (fun S => !(rotsP.all (keptBy S))) with
        | some S =>
          mutants := mutants + 1
          if completePrimOk M cents rots (S :: E) n then bad := bad.push s!"{hn} index {n}: a sublattice not kept accepted"
        | none => pure ()
        let own := (hnfList n).filter (fun S => rotsP.all (keptBy S))
        let conv := (hnfList n).filter (fun S => rots.all (keptBy S))
        if !(sameM3 own conv) then
          mutants := mutants + 1
          convMutants := convMutants + 1
          if completeOk rots E n then bad := bad.push s!"{hn} index {n}: the conventional rotations accepted in place of P⁻¹RP"
  IO.println s!"complete-primitive: {accepted} of {total} lists of kept sublattices of the translation lattice L ({certs} certificates; 530 settings, {centred} centred; index 1..{maxIndex}), each setting's basis of L accepted by latticeOk ({bases} of {gs.size}), equal Lean's own enumeration (`latticeOk_sound`, `kept_transfer`, `completePrimOk_sound`); {mutants} false variants refused unless listed ({convMutants} of them the conventional rotations given in place of P⁻¹RP)"
  for b in bad do IO.println s!"  {b}"
  return if bad.isEmpty then 0 else 1

/-- DOM-1 (iii): for each setting and each index m = 1..4, the conventional list (data/sublattices.json, unchanged,
D37) equals as lattices Lean's own primitive enumeration of index c·m restricted to P S integral, written in the
conventional basis (`crossOk`, whose meaning is `crossOk_sound`); the basis is checked first (`latticeOk`). So the
12 431 conventional certificates corroborate the primitive pipeline. False variants: per list a conventional lattice
dropped, and a Hermite form of index m not listed added. -/
def runCrossSublattices (groupsPath primPath convPath : String) : IO UInt32 := do
  let gs ← ok ((← readJson groupsPath).getObjValAs? (Array Json) "groups")
  let settings ← primSettings (← readJson primPath)
  let cj ← readJson convPath
  let maxIndex ← ok (cj.getObjValAs? Nat "max_index")
  let (conv, certs) ← listedSublattices cj
  let mut agree := 0
  let mut total := 0
  let mut mutants := 0
  let mut bad : Array String := #[]
  for g in gs do
    let hn ← ok (g.getObjValAs? Nat "hall_number")
    let ops ← ok (opsOfJson (g.getObjValD "ops"))
    let rots := (ops.map (·.r)).eraseDups
    let cents := centrings ops
    match settings.get? hn with
    | none => bad := bad.push s!"{hn}: no primitive basis"
    | some (M, c) =>
      if !(latticeOk M cents && rots.all (keptBy M) && centringOf M == some c) then
        bad := bad.push s!"{hn}: the primitive basis refused"
      else
        let rotsP := primRots M rots
        for m in (List.range (maxIndex + 1)).drop 1 do
          total := total + 1
          let C := conv.getD (hn, m) []
          if crossOk M rotsP C (c * m) then agree := agree + 1 else bad := bad.push s!"{hn} index {m} (primitive {c * m})"
          match C with
          | _ :: rest =>
            mutants := mutants + 1
            if crossOk M rotsP rest (c * m) then bad := bad.push s!"{hn} index {m}: a list with one missing accepted"
          | [] => pure ()
          match (hnfList m).find? (fun A => !(C.contains A)) with
          | some A =>
            mutants := mutants + 1
            if crossOk M rotsP (A :: C) (c * m) then bad := bad.push s!"{hn} index {m}: a lattice not kept accepted"
          | none => pure ()
  IO.println s!"cross-sublattices: {agree} of {total} conventional lists ({certs} certificates; 530 settings, index m = 1..{maxIndex}) are, lattice for lattice, Lean's own primitive lists of index c·m inside Z3 (`crossOk_sound`, `latticeOk_sound`); {mutants} false variants refused unless listed"
  for b in bad do IO.println s!"  {b}"
  return if bad.isEmpty then 0 else 1

/-- for each of the 230 types (its reference setting), Lean lists the subgroups of its point group itself
(`subgroupsOf`) and checks the engine's maximal t-subgroups (data/maximal_t.json) with `maxtOk`: `maxOk` on the
rotations (`subsOk_complete`, `maxOk_complete`, `maxOk_sound`), each listed t-subgroup the full preimage of its
rotations in G, G and every H validated closures. With the lift (CP3, `maxtOk_sound`): the listed t-subgroups are the
classes of maximal t-subgroups of G, each exactly once. False variants: a class dropped, a class listed twice (the
completeness half); the parent listed, a non-maximal subgroup listed, two conjugate t-subgroups listed, an operator
dropped (the soundness half); all must be refused. -/
def runMaxtComplete (cw : Closer) (say : String → IO Unit) (groupsPath certsPath : String) : IO Run := do
  let gs ← ok ((← readJson groupsPath).getObjValAs? (Array Json) "groups")
  let cs ← ok ((← readJson certsPath).getObjValAs? (Array Json) "certificates")
  let mut listedBy : Std.HashMap Nat (List (List Op)) := {}
  -- the settings some H of which the closure check refused (CP1): their types are refused
  let mut refusedH : Std.HashSet Nat := {}
  for c in cs do
    let g := c.getObjValD "G"
    let hn ← ok (g.getObjValAs? Nat "hall_number")
    let hgens ← ok (opsOfJson ((c.getObjValD "H").getObjValD "gens"))
    match closureBy cw hgens 1000 with
    | some els => listedBy := listedBy.insert hn (els :: listedBy.getD hn [])
    | none => refusedH := refusedH.insert hn
  let mut seen : Std.HashSet Nat := {}
  let mut types := 0
  let mut accepted := 0
  let mut classes := 0
  let mut mutants := 0
  let mut sound := 0
  let mut soundBy : Array Nat := #[0, 0, 0, 0]
  let mut bad : Array String := #[]
  for g in gs do
    let num ← ok (g.getObjValAs? Nat "number")
    if seen.contains num then continue
    seen := seen.insert num
    types := types + 1
    let hn ← ok (g.getObjValAs? Nat "hall_number")
    let ops ← ok (opsOfJson (g.getObjValD "ops"))
    let gensG ← ok (opsOfJson (g.getObjValD "gens"))
    -- G is the group its generators generate, validated (`closureBy_sound`), and equal to the listed operators
    -- (`groups_generated`); every H's list was validated too. G is read from here on as that validated list.
    let some lG := closureBy cw gensG 1000 | do
      bad := bad.push s!"type {num} (setting {hn}): a closure list refused"
      continue
    if !sameSet lG ops || refusedH.contains hn then
      bad := bad.push s!"type {num} (setting {hn}): a closure list refused"
      continue
    let P := rotsOf lG
    let subs := subgroupsOf P
    let Hs := listedBy.getD hn []
    let listed := Hs.map rotsOf
    classes := classes + listed.length
    -- CP3 (T36–T38): `maxtOk` = `maxOk` on the rotations and each listed t-subgroup the full preimage of its rotations
    -- in G; with G validated, `maxtOk_sound`: the listed t-subgroups are the classes of maximal t-subgroups of G, each
    -- exactly once
    if maxtOk lG subs Hs then accepted := accepted + 1 else bad := bad.push s!"type {num} (setting {hn})"
    match listed with
    | L :: rest =>
      mutants := mutants + 2
      -- the subgroup list is the same: only the part that reads the classes is run again
      if maxRest P subs rest then bad := bad.push s!"type {num}: a class dropped accepted"
      if maxRest P subs (L :: L :: rest) then bad := bad.push s!"type {num}: a class listed twice accepted"
    | [] => pure ()
    -- CP3's soundness variants: each keeps every class listed (the completeness half still holds), so only the
    -- soundness direction (`maxOk_sound`, `maxtOk_sound`) refuses it; `subsOk` is unchanged, so `maxtRest` is `maxtOk`
    -- without it
    let maxtRest := fun (Hs' : List (List Op)) =>
      maxRest P subs (Hs'.map rotsOf) && Hs'.all fun H => sameH H (lG.filter fun o => (rotsOf H).contains o.r)
    let preOf := fun (s : List M3) => lG.filter fun o => s.contains o.r
    -- 1. the parent itself listed (not proper)
    sound := sound + 1; soundBy := soundBy.modify 0 (· + 1)
    if maxtRest (Hs ++ [lG]) then bad := bad.push s!"type {num}: the parent listed accepted"
    -- 2. the full preimage of a proper subgroup that is not maximal listed
    match subs.find? (fun s => !isMax P subs s && !sameM s P) with
    | some s =>
      sound := sound + 1; soundBy := soundBy.modify 1 (· + 1)
      if maxtRest (Hs ++ [preOf s]) then bad := bad.push s!"type {num}: a non-maximal subgroup listed accepted"
    | none => pure ()
    -- 3. a conjugate (in G) of a listed t-subgroup, other than it, listed beside it (two of one class)
    let conjs := Hs.flatMap fun H => lG.filterMap fun o =>
      match lG.find? (fun x => o.mul x == Op.one) with
      | some oi => let K := H.map fun h => (o.mul h).mul oi; if sameH K H then none else some K
      | none => none
    match conjs with
    | K :: _ =>
      sound := sound + 1; soundBy := soundBy.modify 2 (· + 1)
      if maxtRest (Hs ++ [K]) then bad := bad.push s!"type {num}: two conjugate t-subgroups listed accepted"
    | [] => pure ()
    -- 4. a listed t-subgroup with its last operator dropped (no longer a full preimage, or its rotations no subgroup)
    match Hs with
    | H :: rest =>
      sound := sound + 1; soundBy := soundBy.modify 3 (· + 1)
      if maxtRest (H.dropLast :: rest) then bad := bad.push s!"type {num}: a t-subgroup with an operator dropped accepted"
    | [] => pure ()
  say s!"maxt-complete: {accepted} of {types} types: their {classes} maximal t-subgroup classes are all of them, one per class, each a full preimage, G and every H the groups their generators generate (`subsOk_complete`, `maxOk_complete`, `closureBy_sound`); {mutants} false variants refused unless listed; the listed t-subgroups are the classes of maximal t-subgroups of G, each exactly once (`maxOk_sound`, `maxtOk_sound`): {sound} soundness variants (the parent listed {soundBy[0]!}, a non-maximal subgroup listed {soundBy[1]!}, two conjugate t-subgroups listed {soundBy[2]!}, an operator dropped {soundBy[3]!}) refused unless listed"
  for b in bad do say s!"  {b}"
  return { status := if bad.isEmpty then 0 else 1, accepted, total := types }

/-- N130: the basis of H's lattice for an H given in a centred cell: the file's `raw.basis72` (72 P, row by row) when
given, otherwise Lean's own (`latticeBasis`, ordinary code); either way certified by `latticeOk` inside the checks. -/
def basisOf (raw : Json) (H : List Op) : Except String (Option M3 × Bool) :=
  match raw.getObjVal? "basis72" with
  | .ok b => do pure (some (← m3OfJson b), true)
  | .error _ => pure (latticeBasis (centsOf H), false)

/-- Why a centred-cell t-check refused: the base (basis, H a group, a candidate not a closed list holding H), or the
lists, with the count of Lean's own t-supergroups (in P) against the candidates'. Ordinary code, for the message. -/
def centredWhy (M : M3) (H : List Op) (holo : List M3) (rawT : List (List Op)) (polar : Bool) : String :=
  if !latticeOk M (centsOf H) then "the basis is not one of H's lattice (`latticeOk`)"
  else if !primBase M H rawT then "H is not a group, or a candidate is not a closed list of reduced operators holding H"
  else
    let Hp := conjL M H
    let pg := rotsOf Hp
    match allSome (forK Hp pg) ((kList pg (primRots M holo)).filter (kGood pg (primRots M holo))) with
    | none => "a candidate point group's translations could not be decided"
    | some ls =>
      let found := ls.flatten
      let given := rawT.map (conjL M)
      let missing := (found.filter (fun e => !given.any (sameO · e))).length
      let extra := (given.filter (fun L => !found.any (sameO L ·))).length
      if polar then s!"Lean finds {found.length} in the primitive basis, the list gives {given.length} (matched up to an origin shift)"
      else s!"Lean finds {found.length} in the primitive basis, the list gives {given.length}: {missing} of Lean's missing from the list, {extra} listed that Lean does not find"

/-- for each `antza supergroups-of` output, the engine's unmerged k-supergroups of each index n are
exactly H closed with each group of n translations of the grid that H keeps, none kept in between (`kOk`, `kOk_complete`), Lean
listing those groups itself. False variant: one candidate dropped. -/
def runSupergroupsComplete (cw : Closer) (say : String → IO Unit) (paths : List String) : IO Run := do
  let mut files := 0
  let mut lists := 0
  let mut accepted := 0
  let mut candidates := 0
  let mut mutants := 0
  let mut bad : Array String := #[]
  let mut grids : Std.HashMap Nat (List (List Op) × Bool) := {}
  let mut kClosing := 0
  let mut kClosingAccepted := 0
  -- N130: the structures whose H repeats a rotation (given in a centred cell) are checked in a certified primitive
  -- basis of H's lattice (`kOkC`, `tOkC`, `tOkPC`) and counted apart
  let mut cKLists := 0
  let mut cKAccepted := 0
  let mut cKCands := 0
  let mut cKMutants := 0
  let mut cBadK : List String := []
  for path in paths do
    let j ← readJson path
    let raw := j.getObjValD "raw"
    let H ← ok (opsOfJson (raw.getObjValD "h_ops"))
    let maxK ← ok (j.getObjValAs? Nat "max_k")
    let cs ← ok (raw.getObjValAs? (Array Json) "candidates")
    let centred := !decide (H.map (·.r)).Nodup
    let (basis, _) ← ok (basisOf raw H)
    if !centred then files := files + 1
    for n in (List.range (maxK + 1)).drop 2 do
      let mut rawK : List (List Op) := []
      for c in cs do
        if (← ok (c.getObjValAs? String "kind")) == "k" && (← ok (c.getObjValAs? Nat "index")) == n then
          rawK := (← ok (opsOfJson (c.getObjValD "ops"))) :: rawK
      -- the grid's subgroups and their certificate part (`kBase`) are the same for every structure: once per index
      let (subs, base) ← match grids.get? n with
        | some s => pure s
        | none => do
          let s := subgroupsOfO (gridT n)
          let b := kBase n s
          grids := grids.insert n (s, b)
          pure (s, b)
      if centred then
        -- `kOkC` = primBase && kOk on H and the candidates written in P (kOk = kBase && kRest, the base once per index)
        cKLists := cKLists + 1
        cKCands := cKCands + rawK.length
        let kc := fun (M : M3) (rk : List (List Op)) => base && primBase M H rk && kRest (conjL M H) n subs (rk.map (conjL M)) cw
        match basis with
        | some M =>
          let closes := !(subs.filter (kValid (conjL M H) subs n)).isEmpty
          if closes then kClosing := kClosing + 1
          if kc M rawK then
            cKAccepted := cKAccepted + 1
            if closes then kClosingAccepted := kClosingAccepted + 1
          else
            bad := bad.push s!"{path}: given in a centred cell, k-supergroups of index {n} refused (`kOkC`)"
            cBadK := path :: cBadK
          match rawK with
          | _ :: rest =>
            cKMutants := cKMutants + 1
            if kc M rest then bad := bad.push s!"{path}: centred cell, index {n}, a candidate dropped accepted"
          | [] => pure ()
        | none =>
          bad := bad.push s!"{path}: given in a centred cell, no basis of H's lattice found"
          cBadK := path :: cBadK
        continue
      lists := lists + 1
      candidates := candidates + rawK.length
      -- the lists whose verdict reads a closed list (some valid T): CP1's named test counts these
      let closes := !(subs.filter (kValid H subs n)).isEmpty
      if closes then kClosing := kClosing + 1
      -- kOk = kBase && kRest (by definition): the base once per index, the rest per structure
      if base && kRest H n subs rawK cw then
        accepted := accepted + 1
        if closes then kClosingAccepted := kClosingAccepted + 1
      else bad := bad.push s!"{path}: index {n}"
      match rawK with
      | _ :: rest =>
        mutants := mutants + 1
        if base && kRest H n subs rest cw then bad := bad.push s!"{path}: index {n}, a candidate dropped accepted"
      | [] => pure ()
  say s!"supergroups-complete: {accepted} of {lists} lists of k-supergroups ({files} structures, {candidates} candidates) are all of them, Lean listing the groups of translations itself, each the group generated by H and T (`kOk_complete`, `kOk_sound`); {mutants} false variants refused unless listed"
  -- the t-supergroups, relative to the rotations each structure was given (`tOk_complete`)
  let mut tAccepted := 0
  let mut tCount := 0
  let mut tMutants := 0
  let mut tFiles := 0
  let mut tPolar := 0
  let mut tPAccepted := 0
  let mut tPCount := 0
  let mut tCentred := 0
  let mut cFiles := 0
  let mut cAccepted := 0
  let mut cNonpolar := 0
  let mut cPolar := 0
  let mut cTCount := 0
  let mut cOwn := 0
  let mut cGiven := 0
  let mut cMutants := 0
  for path in paths do
    let j ← readJson path
    let raw := j.getObjValD "raw"
    let H ← ok (opsOfJson (raw.getObjValD "h_ops"))
    let holo ← (← ok (raw.getObjValAs? (Array Json) "holohedry")).toList.mapM fun r => ok (m3OfJson r)
    let cs ← ok (raw.getObjValAs? (Array Json) "candidates")
    let mut rawT : List (List Op) := []
    for c in cs do
      if (← ok (c.getObjValAs? String "kind")) == "t" then
        rawT := (← ok (opsOfJson (c.getObjValD "ops"))) :: rawT
    -- a polar H (some direction every rotation fixes: the sum of its rotations, the projector onto them, is not zero):
    -- the engine counts embeddings that differ by an origin shift along it once, so its list is complete only up to
    -- those shifts, which `tOk_complete` does not yet cover; such structures are counted apart
    let pg := rotsOf H
    let sumR := fun (f : M3 → Int) => (pg.map f).foldl (· + ·) 0
    let polar := [sumR (·.a11), sumR (·.a12), sumR (·.a13), sumR (·.a21), sumR (·.a22), sumR (·.a23), sumR (·.a31), sumR (·.a32), sumR (·.a33)].any (· != 0)
    -- false variant: H given a centring (each operator again, shifted by (1/2,1/2,1/2)) and an empty t-list, which
    -- `tOk` and `tOkP` refuse whatever the candidates: they ask one operator per rotation of H (L265)
    let hC := H ++ H.map (fun o => ({ r := o.r, t := (V3.add o.t ⟨36, 36, 36⟩).red } : Op))
    tCentred := tCentred + 1
    if (if polar then tOkP hC holo [] else tOk hC holo []) then bad := bad.push s!"{path}: H given a centring accepted"
    -- N130: an H that repeats a rotation (given in a centred cell) is checked in a primitive basis of its lattice that
    -- Lean certifies (`latticeOk`), the candidates written there, and the verdict carried back (`tOkC_complete`,
    -- `tOkPC_complete`); false variants: a wrong basis (a column doubled; the conventional 72 I), a candidate dropped
    if !decide (H.map (·.r)).Nodup then
      cFiles := cFiles + 1
      let (basis, given) ← ok (basisOf raw H)
      match basis with
      | none => bad := bad.push s!"{path}: given in a centred cell, no basis of H's lattice found"
      | some M =>
        if given then cGiven := cGiven + 1 else cOwn := cOwn + 1
        let chk := fun (M' : M3) (rt : List (List Op)) => if polar then tOkPC M' H holo rt else tOkC M' H holo rt
        if polar then cPolar := cPolar + 1 else cNonpolar := cNonpolar + 1
        cTCount := cTCount + rawT.length
        if chk M rawT then
          if !cBadK.contains path then cAccepted := cAccepted + 1
        else bad := bad.push s!"{path}: given in a centred cell, t-supergroups refused: {centredWhy M H holo rawT polar}"
        for (what, M') in [("a basis column doubled", { M with a11 := 2 * M.a11, a21 := 2 * M.a21, a31 := 2 * M.a31 }),
            ("the conventional basis 72 I", M3.smul 72 M3.one)] do
          cMutants := cMutants + 1
          if chk M' rawT then bad := bad.push s!"{path}: centred cell, {what} accepted"
        match rawT with
        | L0 :: rest =>
          cMutants := cMutants + 1
          let rest' := if polar then rawT.filter (fun L => !sameM (L.map (·.r)) (L0.map (·.r))) else rest
          if chk M rest' then bad := bad.push s!"{path}: centred cell, a t-candidate dropped accepted"
        | [] => pure ()
      continue
    if polar then
      tPolar := tPolar + 1
      tPCount := tPCount + rawT.length
      if tOkP H holo rawT then tPAccepted := tPAccepted + 1 else bad := bad.push s!"{path}: t-supergroups (polar)"
      -- false variant: every candidate with the first one's rotations dropped (one candidate alone may have a
      -- shifted twin in the list, which the normaliser merges later)
      match rawT with
      | L0 :: _ =>
        tMutants := tMutants + 1
        let rest := rawT.filter (fun L => !sameM (L.map (·.r)) (L0.map (·.r)))
        if tOkP H holo rest then bad := bad.push s!"{path}: a point group's t-candidates dropped accepted (polar)"
      | [] => pure ()
      continue
    tFiles := tFiles + 1
    tCount := tCount + rawT.length
    if tOk H holo rawT then tAccepted := tAccepted + 1 else bad := bad.push s!"{path}: t-supergroups"
    match rawT with
    | _ :: rest =>
      tMutants := tMutants + 1
      if tOk H holo rest then bad := bad.push s!"{path}: a t-candidate dropped accepted"
    | [] => pure ()
  say s!"supergroups-complete (t): {tAccepted} of {tFiles} non-polar structures: their {tCount} t-supergroups are all of those whose rotations are among the ones given (`tOk_complete`); {tMutants} false variants refused unless listed; {tPAccepted} of {tPolar} polar structures: their {tPCount} t-supergroups are all of those, up to an origin shift that fixes H (`tOkP_complete`); {tCentred} copies of H given a centring, with an empty t-list, refused unless listed (`tOk`, `tOkP`: one operator per rotation of H)"
  if cFiles > 0 then
    say s!"supergroups-complete (centred cells): {cAccepted} of {cFiles} structures given in a centred cell (H repeating a rotation) checked in a primitive basis of H's lattice that Lean certifies ({cOwn} found by Lean, {cGiven} given; `latticeOk_sound`): {cNonpolar} non-polar and {cPolar} polar, their {cTCount} t-supergroups are all of those whose rotations are among the ones given, as sets of the user's cell (`tOkC_complete`; polar up to an origin shift, `tOkPC_complete`), and {cKAccepted} of {cKLists} lists of k-supergroups ({cKCands} candidates) each the preimage of H·T, T over the grid of the primitive basis (`kOkC_complete`, `kOkC_sound`); {cMutants + cKMutants} false variants refused unless listed (a wrong basis: a column doubled, the conventional 72 I; a candidate dropped)"
  for b in bad do say s!"  {b}"
  return { status := if bad.isEmpty then 0 else 1, accepted := kClosingAccepted, total := kClosing }

def runDomains (cw : Closer) (say : String → IO Unit) (path : String) : IO Run := do
  let items ← ok ((← readJson path).getObjValAs? (Array Json) "items")
  let mut accepted := 0
  let mut groups := 0
  let mut mutants := 0
  let mut bad : Array String := #[]
  for it in items do
    let num ← ok (it.getObjValAs? Nat "number")
    let kind ← ok (it.getObjValAs? String "kind")
    let cls ← ok (it.getObjValAs? Nat "class")
    let gG ← ok (opsOfJson (it.getObjValD "G"))
    let gH ← ok (opsOfJson (it.getObjValD "H"))
    let reps ← ok (opsOfJson (it.getObjValD "reps"))
    let name := s!"{num} {kind} class {cls}"
    match closureBy cw gG 100000, closureBy cw gH 100000 with
    | some lG, some lH =>
      -- both lists the groups their generators generate, so group lists (`closureBy_sound`), and H inside G
      -- (`domains_generated`)
      let sub := lH.all (lG.contains ·)
      if sub then groups := groups + 1 else bad := bad.push s!"{name}: H is not a subgroup"
      if sub && cosetsOk lG lH reps then accepted := accepted + 1 else bad := bad.push s!"{name}: cosets refused"
      -- false variants: a representative repeated, a representative dropped
      match reps with
      | r :: rest =>
        mutants := mutants + 2
        if cosetsOk lG lH (r :: r :: rest) then bad := bad.push s!"{name}: a repeated representative accepted"
        if cosetsOk lG lH rest then bad := bad.push s!"{name}: a dropped representative accepted"
      | [] => bad := bad.push s!"{name}: no representative"
    | _, _ => bad := bad.push s!"{name}: a closure list refused"
  say s!"domains: {accepted} of {items.size} coset decompositions accepted by cosetsOk (`cosetsOk_sound`, `domains_generated`: the domain states of the generated groups, as many as the index), {groups} with H a subgroup of G, both lists the groups their generators generate; {mutants} false variants refused unless listed"
  for b in bad do say s!"  {b}"
  return { status := if bad.isEmpty then 0 else 1, accepted, total := items.size }

def runTransforms (cw : Closer) (say : String → IO Unit) (path : String) : IO Run := do
  let ts ← ok ((← readJson path).getObjValAs? (Array Json) "transforms")
  let mut items : Array (Nat × Nat × Tr × List Op × List Op × List Op × List Op) := #[]
  let mut bad : Array String := #[]
  for t in ts do
    let hn ← ok (t.getObjValAs? Nat "hall_number")
    let num ← ok (t.getObjValAs? Nat "number")
    let m ← ok (m3OfJson (t.getObjValD "M"))
    let d ← ok (t.getObjValAs? Int "d")
    let u ← ok ((t.getObjValD "u24").getArr?)
    let uv : V3 := ⟨← ok (u[0]!.getInt?), ← ok (u[1]!.getInt?), ← ok (u[2]!.getInt?)⟩
    let gS ← ok (opsOfJson (t.getObjValD "gens"))
    let gR ← ok (opsOfJson (t.getObjValD "ref_gens"))
    match closureBy cw gS 1000, closureBy cw gR 1000 with
    | some lS, some lR => items := items.push (hn, num, ⟨m, d, uv⟩, gS, lS, gR, lR)
    | _, _ => bad := bad.push s!"{hn}: a closure list refused"
  let mut accepted := 0
  let mut mutants := 0
  let rotCount (l : List Op) : Nat := (l.map (·.r)).eraseDups.length
  let mut groups := 0
  let mut affine := 0
  for (hn, num, q, gS, lS, gR, lR) in items do
    -- both lists are groups (`groupOk`; already implied by `closureBy_sound`), so that `checkTr_groups` lifts the
    -- certificate from the generators to every element, and `transform_generated` to the generated groups
    if groupOk lS && groupOk lR then groups := groups + 1 else bad := bad.push s!"{hn}: a list is not a group"
    if checkTr q gS lS gR lR then accepted := accepted + 1 else bad := bad.push s!"{hn} refused"
    -- `checkTr_affine`, `checkTr_self_affine`: the whole lists as generators, so that `checkTr_self_affine` gives Q⁻¹SQ = S₀ for the affine groups
    if checkTr q lS lS lR lR then affine := affine + 1 else bad := bad.push s!"{hn}: the whole lists refused"
    -- false variant 1: the target replaced by a group whose point group has another order
    match items.find? (fun (_, n2, _, _, _, _, l2) => n2 != num && rotCount l2 != rotCount lR) with
    | some (_, _, _, _, _, g2, l2) =>
      mutants := mutants + 1
      if checkTr q gS lS g2 l2 then bad := bad.push s!"{hn}: a target of another point-group order accepted"
    | none => pure ()
    -- false variant 2: P halved
    mutants := mutants + 1
    if checkTr { q with d := 2 * q.d } gS lS gR lR then bad := bad.push s!"{hn}: P halved accepted"
  say s!"transforms: {accepted} of {ts.size} certificates accepted by checkTr, {groups} with both lists groups (`checkTr_groups`: every element carried), {affine} with the whole lists carried both ways (`checkTr_affine`, `checkTr_self_affine`: Q⁻¹SQ = S₀, every representative), both lists the groups their generators generate (`transform_generated`); {mutants} false variants refused unless listed"
  for b in bad do say s!"  {b}"
  return { status := if bad.isEmpty then 0 else 1, accepted, total := ts.size }

def runNormalisers (cw : Closer) (say : String → IO Unit) (path : String) : IO Run := do
  let ns ← ok ((← readJson path).getObjValAs? (Array Json) "normalisers")
  let mut elements := 0
  let mut accepted := 0
  let mut mutants := 0
  let mut bad : Array String := #[]
  let mut groups := 0
  for n in ns do
    let num ← ok (n.getObjValAs? Nat "number")
    let gens ← ok (opsOfJson (n.getObjValD "gens"))
    let free ← ok (n.getObjValAs? (Array Bool) "free")
    let els ← ok (n.getObjValAs? (Array Json) "elements")
    let qs ← els.mapM fun e => do
      match ← ok ((← ok e.getArr?).toList.mapM (fun x => x.getInt?)) with
      | [a, b, c, d, e, f, g, h, i, x, y, z] => pure ({ m := ⟨a, b, c, d, e, f, g, h, i⟩, d := 1, u := ⟨x, y, z⟩ } : Tr)
      | _ => throw (IO.userError "an element needs twelve integers")
    -- the list is the group the generators generate, validated (`closureBy_sound`); refused, every element is refused
    let some list := closureBy cw gens 1000 | do
      elements := elements + qs.size
      bad := bad.push s!"type {num}: the closure list refused"
      continue
    if groupOk list then groups := groups + 1 else bad := bad.push s!"type {num}: the list is not a group"
    for q in qs do
      elements := elements + 1
      if checkTr q gens list gens list then accepted := accepted + 1 else bad := bad.push s!"type {num}: an element refused"
    -- false variant: the first element moved by 1/24 along the first direction that is not free
    match qs[0]?, (List.range 3).find? (fun i => !free[i]!) with
    | some q, some i =>
      mutants := mutants + 1
      let u := if i == 0 then { q.u with x := q.u.x + 1 } else if i == 1 then { q.u with y := q.u.y + 1 } else { q.u with z := q.u.z + 1 }
      if checkTr { q with u := u } gens list gens list then bad := bad.push s!"type {num}: a moved element accepted"
    | _, _ => pure ()
  say s!"normalisers: {accepted} of {elements} elements accepted by checkTr over {ns.size} types (`checkTr_sound`), {groups} lists the groups their generators generate (`normaliser_generated`: the generated group mapped onto itself, every representative); {mutants} false variants refused unless listed"
  for b in bad do say s!"  {b}"
  return { status := if bad.isEmpty then 0 else 1, accepted, total := elements }

/-- CP10 / K13 (T39): one k-certificate's verdict, `kcert_sound`'s hypotheses: the parent's generators closed and
validated in the old basis (`closureBy`), the claim built from the new basis's generators and H's (`mkClaim`), the
change of basis checked (`kBasisOk`: `d ≠ 0`, the generators recomputed, `checkTr` both ways between the two groups),
then `checkCert`. -/
def kcertOk (cw : Closer) (q : Tr) (g0 gNew hGens : List Op) (index : Nat) : Bool :=
  match closureBy cw g0 1000, mkClaim gNew hGens index with
  | some l0, some cl => kBasisOk q g0 l0 gNew cl.G && checkCert cl
  | _, _ => false

def runKcerts (cw : Closer) (say : String → IO Unit) (path : String) : IO Run := do
  let cs ← ok ((← readJson path).getObjValAs? (Array Json) "classes")
  let mut accepted := 0
  let mut mutants := 0
  let mut basisVariants := 0
  let mut earlier := 0
  let mut earlierZero := 0
  let mut earlierHalf := 0
  let mut earlierIdx : List Nat := []
  let mut bad : Array String := #[]
  for c in cs do
    let num ← ok (c.getObjValAs? Nat "number")
    let index ← ok (c.getObjValAs? Nat "index")
    let qj := c.getObjValD "Q"
    let m ← ok (m3OfJson (qj.getObjValD "M"))
    let d ← ok (qj.getObjValAs? Int "d")
    let u ← ok ((qj.getObjValD "u24").getArr?)
    let q : Tr := ⟨m, d, ⟨← ok (u[0]!.getInt?), ← ok (u[1]!.getInt?), ← ok (u[2]!.getInt?)⟩⟩
    let g0 ← ok (opsOfJson (c.getObjValD "G0"))
    let gNew ← ok (opsOfJson (c.getObjValD "G"))
    let hGens ← ok (opsOfJson (c.getObjValD "H"))
    -- the change of basis, recomputed (G's generators then its lattice translations, conjugated by Q) and validated
    -- (`kBasisOk`), then the subgroup certificate in the new basis (`kcert_sound`)
    let basisOk := (g0 ++ unitTranslations).map (conjOp q) == gNew.map some
    if kcertOk cw q g0 gNew hGens index then accepted := accepted + 1
    else bad := bad.push s!"type {num}, index {index}: refused (generators recomputed {basisOk})"
    mutants := mutants + 1
    if accepts gNew hGens (index + 1) then bad := bad.push s!"type {num}: index + 1 accepted"
    -- the change-of-basis variants (CP10): Q made false and the generators recomputed with it, so that the comparison
    -- of the generators alone still passes; `kBasisOk` must refuse each (`checkTr_nondegenerate`, `kcert_sound`).
    -- How many of them the earlier check (generators recomputed, then checkCert) accepted is counted apart.
    for (what, q') in [("d = 0", { q with d := 0 }), ("P halved", { q with d := 2 * q.d })] do
      match (g0 ++ unitTranslations).mapM (conjOp q') with
      | some gNew' =>
        basisVariants := basisVariants + 1
        if kcertOk cw q' g0 gNew' hGens index then bad := bad.push s!"type {num}, index {index}: {what} accepted"
        if accepts gNew' hGens index then
          earlier := earlier + 1
          if what == "d = 0" then earlierZero := earlierZero + 1 else earlierHalf := earlierHalf + 1
          unless earlierIdx.contains index do earlierIdx := earlierIdx ++ [index]
      | none => pure ()
  say s!"kcerts: {accepted} of {cs.size} maximal k-subgroup certificates accepted (change of basis recomputed and validated, d ≠ 0 and checkTr both ways, checkCert; `kcert_sound`, `checkCert_sound`); {mutants} false variants refused unless listed; {basisVariants} change-of-basis variants (d = 0, P halved, the generators recomputed with them) refused unless listed, {earlier} of them accepted by the earlier check ({earlierZero} with d = 0, {earlierHalf} with P halved; indices {earlierIdx})"
  for b in bad do say s!"  {b}"
  return { status := if bad.isEmpty then 0 else 1, accepted, total := cs.size }

/-- CP1's wrong closure routines: closureW's list without its last element (and its word), and with an operator outside
the group appended (word (0, 0)). Neither list is the generated group, so `closureBy` must refuse both. -/
def dropLastCloser : Closer := fun gens lim => (closureW gens lim).map fun (L, w) => (L.dropLast, w.dropLast)

def addOutsideCloser : Closer := fun gens lim => (closureW gens lim).map fun (L, w) =>
  match outside L Op.one with
  | some x => (L ++ [x], w ++ [(0, 0)])
  | none => (L, w)

/-- CP1's named test (`closure-mutants`): each family that reads a closed list, run with each wrong routine, must
refuse every item whose verdict reads such a list (exit status 1, none of them accepted), and must have some. -/
def runClosureMutants (groups normalisers transforms domains maxt : String) (supergroups : List String)
    (kcerts : Option String := none) : IO UInt32 := do
  let quiet : String → IO Unit := fun _ => pure ()
  let paths : List (String × (Closer → IO Run)) := [
    ("groups", fun cw => runGroups cw quiet groups),
    ("normalisers", fun cw => runNormalisers cw quiet normalisers),
    ("transforms", fun cw => runTransforms cw quiet transforms),
    ("domains", fun cw => runDomains cw quiet domains),
    ("maxt-complete", fun cw => runMaxtComplete cw quiet groups maxt),
    ("supergroups-complete (k)", fun cw => runSupergroupsComplete cw quiet supergroups)] ++
    -- since CP10 (T39) kcerts closes the parent's generators in the old basis: its path, when its file is given
    (match kcerts with
     | some k => [("kcerts", fun cw => runKcerts cw quiet k)]
     | none => [])
  let closers : List (String × Closer) := [("the last element dropped", dropLastCloser),
    ("an operator outside the group added", addOutsideCloser)]
  let mut runs := 0
  let mut refused := 0
  let mut wrong : Array String := #[]
  for (name, run) in paths do
    for (how, cw) in closers do
      runs := runs + 1
      let r ← run cw
      if r.status == 1 && r.accepted == 0 && r.total > 0 then refused := refused + 1
      else wrong := wrong.push s!"{name}, {how}: {r.accepted} of {r.total} accepted (status {r.status})"
      IO.println s!"  {name}, closure list with {how}: {r.accepted} of {r.total} items accepted"
  IO.println s!"closure-mutants: {refused} of {runs} runs with a wrong closure list refused every item that reads one (`closureBy_sound`)"
  for w in wrong do IO.println s!"  not refused: {w}"
  return if wrong.isEmpty then 0 else 1

def main (args : List String) : IO UInt32 := do
  let say : String → IO Unit := IO.println
  match args with
  | ["groups", f] => (·.status) <$> runGroups closureRoutine say f
  | ["certs", f] => runCerts f
  | ["mutants", f] => runMutants f
  | ["sublattices", f] => runSublattices f
  | ["transforms", f] => (·.status) <$> runTransforms closureRoutine say f
  | ["domains", f] => (·.status) <$> runDomains closureRoutine say f
  | ["normalisers", f] => (·.status) <$> runNormalisers closureRoutine say f
  | ["kcerts", f] => (·.status) <$> runKcerts closureRoutine say f
  | ["complete", g, f] => runComplete g f
  | ["complete-primitive", g, f] => runCompletePrimitive g f
  | ["cross-sublattices", g, p, c] => runCrossSublattices g p c
  | ["maxt-complete", g, f] => (·.status) <$> runMaxtComplete closureRoutine say g f
  | "supergroups-complete" :: fs => (·.status) <$> runSupergroupsComplete closureRoutine say fs
  | "closure-mutants" :: g :: n :: t :: d :: m :: rest =>
    -- `--kcerts MAXIMAL_K` at the end adds the kcerts path (CP10); the supergroup files come before it
    let (fs, k) := match rest.reverse with
      | kf :: "--kcerts" :: fsr => (fsr.reverse, some kf)
      | _ => (rest, none)
    if fs.isEmpty then
      IO.eprintln "closure-mutants: at least one supergroups file"
      return 2
    runClosureMutants g n t d m fs k
  | _ =>
    IO.eprintln "usage: antzalean groups FILE | certs FILE | mutants FILE | sublattices FILE | transforms FILE | domains FILE | normalisers FILE | kcerts FILE | complete GROUPS SUBLATTICES | complete-primitive GROUPS SUBLATTICES_PRIMITIVE | cross-sublattices GROUPS SUBLATTICES_PRIMITIVE SUBLATTICES | maxt-complete GROUPS MAXIMAL_T | supergroups-complete FILE… | closure-mutants GROUPS NORMALISERS TRANSFORMS DOMAINS MAXIMAL_T SUPERGROUPS… [--kcerts MAXIMAL_K]"
    return 2
