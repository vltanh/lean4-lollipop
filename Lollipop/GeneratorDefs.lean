module

public import Mathlib

@[expose] public section

/-!
# Exact rational model of the lollipop generator

An intersection record represents the point `offset + multiplier * √radicand`.
The branch tests use rational comparisons. An execution records the
denominators accepted by the search, with the most recently accepted copy
at index zero.
-/

-- BEGIN GENERATOR DEFINITIONS

namespace Lollipop.Generator

/-- The sign of an ordered scalar, represented by the integers used by GMP. -/
def scalarSign {F : Type*} [LinearOrder F] [Zero F] (x : F) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- The exact signed comparison in the C++ radical predicate. -/
def radicalSign (a b d : ℚ) : ℤ :=
  if b = 0 ∨ d = 0 then scalarSign a
  else if a = 0 ∨ scalarSign a = scalarSign b then scalarSign b
  else scalarSign a * scalarSign (a ^ 2 - b ^ 2 * d)

abbrev RationalPoint := ℚ × ℚ

def dot {F : Type*} [Mul F] [Add F] (p q : F × F) : F :=
  p.1 * q.1 + p.2 * q.2

def det {F : Type*} [Mul F] [Sub F] (p q : F × F) : F :=
  p.1 * q.2 - p.2 * q.1

/-- A point with both coordinates in the same quadratic extension. -/
structure RadicalPoint where
  offset : RationalPoint
  multiplier : RationalPoint
  radicand : ℚ

/-- The geometric fields of the rational C++ lollipop record. -/
structure RationalLollipop where
  center : RationalPoint
  radius : ℚ
  direction : RationalPoint
  radius_pos : 0 < radius
  direction_unit : direction.1 ^ 2 + direction.2 ^ 2 = 1

/-- The circle equation and the determinant and projection tests for the ray. -/
def contains (A : RationalLollipop) (p : RadicalPoint) : Bool :=
  let relative := (p.offset.1 - A.center.1, p.offset.2 - A.center.2)
  let b := p.multiplier
  let d := p.radicand
  let constant := dot relative relative + dot b b * d - A.radius ^ 2
  if radicalSign constant (2 * dot relative b) d = 0 then true
  else decide (radicalSign (det relative A.direction) (det b A.direction) d = 0 ∧
    0 ≤ radicalSign (dot relative A.direction - A.radius) (dot b A.direction) d)

def squaredCenterDistance (A B : RationalLollipop) : ℚ :=
  dot (B.center.1 - A.center.1, B.center.2 - A.center.2)
    (B.center.1 - A.center.1, B.center.2 - A.center.2)

def stemProjection (A B : RationalLollipop) : ℚ :=
  dot (B.center.1 - A.center.1, B.center.2 - A.center.2) A.direction

def stemDiscriminant (A B : RationalLollipop) : ℚ :=
  stemProjection A B ^ 2 - squaredCenterDistance A B + B.radius ^ 2

def stemDeterminant (A B : RationalLollipop) : ℚ := det A.direction B.direction

def stemParameter (A B : RationalLollipop) : ℚ :=
  det (B.center.1 - A.center.1, B.center.2 - A.center.2) B.direction / stemDeterminant A B

/-- The stem condition uses the vertex and discriminant of its intersection quadratic. -/
def strictStemCircle (away : Bool) (A B : RationalLollipop) : Bool :=
  let delta := stemProjection A B - A.radius
  if away then decide (delta < 0 ∧ stemDiscriminant A B < delta ^ 2)
  else decide (0 < delta ∧ 0 < stemDiscriminant A B ∧ stemDiscriminant A B < delta ^ 2)

/-- The strict cross-cluster guard evaluates the tests in rational arithmetic. -/
def strictCrossPair (i j : Fin 4) (A B : RationalLollipop) : Bool :=
  decide ((A.radius - B.radius) ^ 2 < squaredCenterDistance A B ∧
    squaredCenterDistance A B < (A.radius + B.radius) ^ 2 ∧
    stemDeterminant A B ≠ 0 ∧ A.radius < stemParameter A B ∧ B.radius < stemParameter B A) &&
    strictStemCircle (decide (i = 1 ∧ j = 0)) A B &&
    strictStemCircle (decide (j = 1 ∧ i = 0)) B A

def rationalCircleProjection (A B : RationalLollipop) : ℚ :=
  (squaredCenterDistance A B + A.radius ^ 2 - B.radius ^ 2) /
    (2 * squaredCenterDistance A B)

def circleFoot (A B : RationalLollipop) : RationalPoint :=
  (rationalCircleProjection A B * (B.center.1 - A.center.1),
    rationalCircleProjection A B * (B.center.2 - A.center.2))

def rationalCircleRadicand (A B : RationalLollipop) : ℚ :=
  (A.radius ^ 2 - dot (circleFoot A B) (circleFoot A B)) / squaredCenterDistance A B

def circleRecord (A B : RationalLollipop) (sign : ℚ) : RadicalPoint :=
  ⟨(A.center.1 + (circleFoot A B).1, A.center.2 + (circleFoot A B).2),
    (sign * -(B.center.2 - A.center.2), sign * (B.center.1 - A.center.1)),
    rationalCircleRadicand A B⟩

def circleRecords (A B : RationalLollipop) : List RadicalPoint :=
  [circleRecord A B 1, circleRecord A B (-1)]

def stemCircleSigns (d : ℚ) : List ℚ :=
  if d < 0 then [] else if d = 0 then [-1] else [-1, 1]

def stemCircleRecord (A B : RationalLollipop) (sign : ℚ) : RadicalPoint :=
  ⟨(A.center.1 + A.direction.1 * stemProjection A B,
      A.center.2 + A.direction.2 * stemProjection A B),
    (A.direction.1 * sign, A.direction.2 * sign), stemDiscriminant A B⟩

def stemCircleRecords (A B : RationalLollipop) : List RadicalPoint :=
  ((stemCircleSigns (stemDiscriminant A B)).filter fun sign =>
      decide (0 ≤ radicalSign (stemProjection A B - A.radius) sign (stemDiscriminant A B))).map
    (stemCircleRecord A B)

def stemRecord (A B : RationalLollipop) : RadicalPoint :=
  ⟨(A.center.1 + A.direction.1 * stemParameter A B,
      A.center.2 + A.direction.2 * stemParameter A B), (0, 0), 0⟩

def stemRecords (A B : RationalLollipop) : List RadicalPoint :=
  if A.radius ≤ stemParameter A B ∧ B.radius ≤ stemParameter B A
  then [stemRecord A B] else []

/-- The rational records appended by the pair intersection routine. -/
def pairRecords (A B : RationalLollipop) : List RadicalPoint :=
  circleRecords A B ++ stemCircleRecords A B ++ stemCircleRecords B A ++ stemRecords A B

/-- The denominator loop returns a denominator at which both guards hold.
A failed crossing guard doubles the denominator. A failed clearance guard
increments it after the crossing guard succeeds. -/
inductive Search (cross clear : ℕ → Prop) : ℕ → ℕ → Prop
  | found {k : ℕ} (hcross : cross k) (hclear : clear k) : Search cross clear k k
  | double {k l : ℕ} (hcross : ¬cross k) (next : Search cross clear (2 * k) l) :
      Search cross clear k l
  | skip {k l : ℕ} (hcross : cross k) (hclear : ¬clear k)
      (next : Search cross clear (k + 1) l) : Search cross clear k l

/-- The seed data used by the C++ generator, in rational arithmetic. -/
def rationalBase : Fin 4 → RationalLollipop :=
  ![{ center := (-109 / 10, 11 / 25)
      radius := 10
      direction := (1, 0)
      radius_pos := by norm_num
      direction_unit := by norm_num },
    { center := (0, 0)
      radius := 1
      direction := (12 / 13, 5 / 13)
      radius_pos := by norm_num
      direction_unit := by norm_num },
    { center := (141 / 20, -31 / 4)
      radius := 10
      direction := (-3 / 5, 4 / 5)
      radius_pos := by norm_num
      direction_unit := by norm_num },
    { center := (7, 423 / 50)
      radius := 10
      direction := (-3 / 5, -4 / 5)
      radius_pos := by norm_num
      direction_unit := by norm_num }]

def rationalRotate (u : RationalPoint) (t : ℚ) : RationalPoint :=
  let cosine := (1 - t ^ 2) / (1 + t ^ 2)
  let sine := 2 * t / (1 + t ^ 2)
  (u.1 * cosine - u.2 * sine, u.2 * cosine + u.1 * sine)

theorem rationalRotate_unit (u : RationalPoint) (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (t : ℚ) : (rationalRotate u t).1 ^ 2 + (rationalRotate u t).2 ^ 2 = 1 := by
  let cosine := (1 - t ^ 2) / (1 + t ^ 2)
  let sine := 2 * t / (1 + t ^ 2)
  have hnorm : cosine ^ 2 + sine ^ 2 = 1 := by
    dsimp [cosine, sine]
    field_simp
    ring
  change (u.1 * cosine - u.2 * sine) ^ 2 + (u.2 * cosine + u.1 * sine) ^ 2 = 1
  calc
    _ = (u.1 ^ 2 + u.2 ^ 2) * (cosine ^ 2 + sine ^ 2) := by ring
    _ = 1 := by rw [hu, hnorm, one_mul]

/-- The executable copy at half-angle tangent `1 / k`. -/
def rationalCopy (i : Fin 4) (k : ℕ) : RationalLollipop :=
  let A := rationalBase i
  let v := rationalRotate A.direction (1 / (k : ℚ))
  { center := (A.center.1 + (A.direction.1 - v.1) * (A.radius / 2),
      A.center.2 + (A.direction.2 - v.2) * (A.radius / 2))
    radius := A.radius
    direction := v
    radius_pos := A.radius_pos
    direction_unit := rationalRotate_unit _ A.direction_unit _ }

def rationalFamily {n : ℕ} (c : Fin n → Fin 4) (d : Fin n → ℕ) :
    Fin n → RationalLollipop := fun j => rationalCopy (c j) (d j)

def rationalCompatible {n : ℕ} (c : Fin n → Fin 4) (d : Fin n → ℕ) (i : Fin 4)
    (k : ℕ) : Bool :=
  (List.finRange 4).all (fun j => decide (i = j) || strictCrossPair i j
    (rationalCopy i k) (rationalBase j)) &&
  (List.finRange n).all (fun j => decide (i = c j) || strictCrossPair i (c j)
    (rationalCopy i k) (rationalFamily c d j))

/-- The pair records stored after accepting a prefix, enumerated by unordered carrier pair. -/
def pairCache {n : ℕ} (A : Fin n → RationalLollipop) : List RadicalPoint :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j => if i < j then pairRecords (A i) (A j) else []

def rationalClears {n : ℕ} (c : Fin n → Fin 4) (d : Fin n → ℕ) (i : Fin 4) (k : ℕ) : Bool :=
  !(pairCache (rationalFamily c d)).any (contains (rationalCopy i k))

/-- Executions of the placement loop using the rational branch tests and intersection records. -/
inductive RationalRun : {n : ℕ} → (Fin n → Fin 4) → (Fin n → ℕ) → ℕ → Prop
  | empty (c : Fin 0 → Fin 4) (d : Fin 0 → ℕ) : RationalRun c d 16
  | push {n : ℕ} {c : Fin n → Fin 4} {d : Fin n → ℕ} {next k : ℕ} {i : Fin 4}
      (earlier : RationalRun c d next)
      (chosen : Search (fun k => rationalCompatible c d i k = true)
        (fun k => rationalClears c d i k = true) next k) :
      RationalRun (Fin.cons i c) (Fin.cons k d) (k + 1)

def reportedRegions {n : ℕ} (c : Fin n → Fin 4) (d : Fin n → ℕ) : ℕ :=
  n + 1 + (pairCache (rationalFamily c d)).length

end Lollipop.Generator

-- END GENERATOR DEFINITIONS
