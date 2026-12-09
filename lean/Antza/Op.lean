/-!
# Space-group operators modulo the lattice

A Seitz operator `{R|t}`: an integer matrix `R` acting on fractional coordinates and a translation `t`
kept exactly in seventy-seconds of a lattice vector, reduced modulo 1 (each component in `0..71`), as the Rust
engine keeps it (`crates/group`, `DEN = 72`), so that the two hold the same integers. Seventy-seconds since D16
(24 November 2026): 72 = lcm(8, 9) holds the eighths, ninths and eighteenths the subgroups of the screw-axis groups
need. diff-ref-struct keeps twelfths; its operators are multiplied by 6 when read.

The product `a.mul b` is "first `b`, then `a`": `{R₁|t₁}{R₂|t₂} = {R₁R₂ | R₁t₂ + t₁}`, the translation reduced
modulo 1. Proved below: the product is associative, and the identity is neutral on reduced operators, so the
reduced operators form a monoid; a finite set of them closed under the product and containing the identity is
a group (each element has finite order).
-/

namespace Antza

-- Translations are stored in units of 1/72 of a lattice vector, written as the literal `72` below so that
-- `omega` and `grind` see it.

/-- A column vector of three integers. -/
structure V3 where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Hashable, Repr, Inhabited

/-- A 3 × 3 integer matrix, row by row. -/
structure M3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int
deriving DecidableEq, Hashable, Repr, Inhabited

namespace M3

def one : M3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def mul (a b : M3) : M3 :=
  ⟨a.a11 * b.a11 + a.a12 * b.a21 + a.a13 * b.a31,
   a.a11 * b.a12 + a.a12 * b.a22 + a.a13 * b.a32,
   a.a11 * b.a13 + a.a12 * b.a23 + a.a13 * b.a33,
   a.a21 * b.a11 + a.a22 * b.a21 + a.a23 * b.a31,
   a.a21 * b.a12 + a.a22 * b.a22 + a.a23 * b.a32,
   a.a21 * b.a13 + a.a22 * b.a23 + a.a23 * b.a33,
   a.a31 * b.a11 + a.a32 * b.a21 + a.a33 * b.a31,
   a.a31 * b.a12 + a.a32 * b.a22 + a.a33 * b.a32,
   a.a31 * b.a13 + a.a32 * b.a23 + a.a33 * b.a33⟩

/-- The matrix acting on a column vector. -/
def app (a : M3) (v : V3) : V3 :=
  ⟨a.a11 * v.x + a.a12 * v.y + a.a13 * v.z,
   a.a21 * v.x + a.a22 * v.y + a.a23 * v.z,
   a.a31 * v.x + a.a32 * v.y + a.a33 * v.z⟩

def det (a : M3) : Int :=
  a.a11 * (a.a22 * a.a33 - a.a23 * a.a32)
  - a.a12 * (a.a21 * a.a33 - a.a23 * a.a31)
  + a.a13 * (a.a21 * a.a32 - a.a22 * a.a31)

theorem mul_assoc (a b c : M3) : (a.mul b).mul c = a.mul (b.mul c) := by
  simp only [mul, mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem one_mul (a : M3) : one.mul a = a := by
  cases a; simp only [one, mul, mk.injEq]; omega

theorem mul_one (a : M3) : a.mul one = a := by
  cases a; simp only [one, mul, mk.injEq]; omega

end M3

namespace V3

def add (u v : V3) : V3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

/-- Reduced modulo 1: each component in `0..71`. -/
def red (v : V3) : V3 := ⟨v.x % 72, v.y % 72, v.z % 72⟩

end V3

/-- A space-group operator `{R|t}`, `t` in seventy-seconds. -/
structure Op where
  r : M3
  t : V3
deriving DecidableEq, Hashable, Repr, Inhabited

namespace Op

def one : Op := ⟨M3.one, ⟨0, 0, 0⟩⟩

/-- `a.mul b`: first `b`, then `a`; the translation reduced modulo 1. -/
def mul (a b : Op) : Op := ⟨a.r.mul b.r, (V3.add (a.r.app b.t) a.t).red⟩

/-- The translation lies in `0..71` on each axis: the canonical representative modulo the lattice. -/
def reduced (o : Op) : Bool :=
  0 ≤ o.t.x && o.t.x < 72 && 0 ≤ o.t.y && o.t.y < 72 && 0 ≤ o.t.z && o.t.z < 72

/-- `R` is invertible over the integers: a lattice automorphism. -/
def unimodular (o : Op) : Bool := o.r.det == 1 || o.r.det == -1

/-- A translation reduced inside a product: reducing first changes nothing modulo 1. -/
theorem emod_lin (p q r u v w s : Int) :
    (p * (u % 72) + q * (v % 72) + r * (w % 72) + s) % 72 = (p * u + q * v + r * w + s) % 72 := by
  have h : p * (u % 72) + q * (v % 72) + r * (w % 72) + s
      = (p * u + q * v + r * w + s) + 72 * (-(p * (u / 72)) - q * (v / 72) - r * (w / 72)) := by
    simp only [Int.emod_def, Int.mul_neg, Int.sub_eq_add_neg, Int.mul_add]
    grind
  rw [h, Int.add_mul_emod_self_left]

theorem mul_assoc (a b c : Op) : (a.mul b).mul c = a.mul (b.mul c) := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨ax, ay, az⟩⟩ := a
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, ⟨bx, by_, bz⟩⟩ := b
  obtain ⟨c_r, ⟨cx, cy, cz⟩⟩ := c
  simp only [mul, Op.mk.injEq, M3.mul_assoc, true_and]
  simp only [M3.mul, M3.app, V3.add, V3.red, V3.mk.injEq, emod_lin, Int.add_emod_emod]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> grind

theorem one_mul (a : Op) (h : a.reduced = true) : one.mul a = a := by
  obtain ⟨r, ⟨x, y, z⟩⟩ := a
  simp only [reduced, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [one, mul, M3.one_mul, Op.mk.injEq, true_and]
  simp only [M3.app, M3.one, V3.add, V3.red, V3.mk.injEq, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem mul_one (a : Op) (h : a.reduced = true) : a.mul one = a := by
  obtain ⟨r, ⟨x, y, z⟩⟩ := a
  simp only [reduced, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [one, mul, M3.mul_one, M3.app, V3.add, V3.red, Op.mk.injEq, V3.mk.injEq, true_and,
    Int.mul_zero, Int.zero_add, Int.add_zero]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem mul_reduced (a b : Op) : (a.mul b).reduced = true := by
  simp [reduced, mul, V3.red, Int.emod_nonneg, Int.emod_lt_of_pos]

/-- From the twelve integers `r11 … r33 tx ty tz` (translation in seventy-seconds), reduced modulo 1. -/
def ofInts : List Int → Option Op
  | [a11, a12, a13, a21, a22, a23, a31, a32, a33, x, y, z] =>
    some ⟨⟨a11, a12, a13, a21, a22, a23, a31, a32, a33⟩, (V3.mk x y z).red⟩
  | _ => none

def toInts (o : Op) : List Int :=
  [o.r.a11, o.r.a12, o.r.a13, o.r.a21, o.r.a22, o.r.a23, o.r.a31, o.r.a32, o.r.a33, o.t.x, o.t.y, o.t.z]

end Op

end Antza
