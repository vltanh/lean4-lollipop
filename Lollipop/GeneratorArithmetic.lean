module

public import Lollipop.GeometryClusterNeighborhood

@[expose] public section

namespace Lollipop.Generator

open _root_.Lollipop.Geometry

/-- The sign of an ordered scalar, represented by the integers used by GMP. -/
def scalarSign {F : Type*} [LinearOrder F] [Zero F] (x : F) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem scalarSign_pos {F : Type*} [LinearOrder F] [Zero F] {x : F} (h : 0 < x) :
    scalarSign x = 1 := by simp [scalarSign, h]

theorem scalarSign_neg {F : Type*} [LinearOrder F] [Zero F] {x : F} (h : x < 0) :
    scalarSign x = -1 := by simp [scalarSign, h, not_lt_of_gt h]

@[simp] theorem scalarSign_zero {F : Type*} [LinearOrder F] [Zero F] :
    scalarSign (0 : F) = 0 := by simp [scalarSign]

@[simp] theorem scalarSign_eq_zero_iff {F : Type*} [LinearOrder F] [Zero F] {x : F} :
    scalarSign x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [scalarSign_neg h, h.ne]
  · simp
  · simp [scalarSign_pos h, h.ne']

theorem scalarSign_nonneg_iff {F : Type*} [LinearOrder F] [Zero F] {x : F} :
    0 ≤ scalarSign x ↔ 0 ≤ x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [scalarSign_neg h, not_le_of_gt h]
  · simp
  · simp [scalarSign_pos h, h.le]

private theorem scalarSign_mul (a b : ℝ) :
    scalarSign (a * b) = scalarSign a * scalarSign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · simp [scalarSign_pos (mul_pos_of_neg_of_neg ha hb), scalarSign_neg ha, scalarSign_neg hb]
    · simp
    · simp [scalarSign_neg (mul_neg_of_neg_of_pos ha hb), scalarSign_neg ha, scalarSign_pos hb]
  · simp
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · simp [scalarSign_neg (mul_neg_of_pos_of_neg ha hb), scalarSign_pos ha, scalarSign_neg hb]
    · simp
    · simp [scalarSign_pos (mul_pos ha hb), scalarSign_pos ha, scalarSign_pos hb]

@[simp] theorem scalarSign_ratCast (a : ℚ) : scalarSign (a : ℝ) = scalarSign a := by
  unfold scalarSign
  norm_cast

/-- The exact signed comparison in the C++ radical predicate. -/
def radicalSign (a b d : ℚ) : ℤ :=
  if b = 0 ∨ d = 0 then scalarSign a
  else if a = 0 ∨ scalarSign a = scalarSign b then scalarSign b
  else scalarSign a * scalarSign (a ^ 2 - b ^ 2 * d)

private theorem radicalSign_real (a b d : ℝ) (hd : 0 ≤ d) :
    (if b = 0 ∨ d = 0 then scalarSign a
      else if a = 0 ∨ scalarSign a = scalarSign b then scalarSign b
      else scalarSign a * scalarSign (a ^ 2 - b ^ 2 * d)) =
      scalarSign (a + b * Real.sqrt d) := by
  by_cases hz : b = 0 ∨ d = 0
  · rcases hz with rfl | rfl <;> simp
  rw [ite_eq_right hz]
  have hb : b ≠ 0 := fun h => hz (Or.inl h)
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (lt_of_le_of_ne hd (fun h => hz (Or.inr h.symm)))
  have hf : a ^ 2 - b ^ 2 * d = (a + b * Real.sqrt d) * (a - b * Real.sqrt d) := by
    linear_combination b ^ 2 * Real.sq_sqrt hd
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_or_gt_of_ne hb with hb' | hb'
    · have hab := add_neg ha (mul_neg_of_neg_of_pos hb' hs)
      simp [scalarSign_neg ha, scalarSign_neg hb', scalarSign_neg hab]
    · have hab := sub_neg.mpr (ha.trans (mul_pos hb' hs))
      rw [hf, scalarSign_mul]
      simp [ha.ne, scalarSign_neg ha, scalarSign_pos hb', scalarSign_neg hab]
  · simp [scalarSign_mul, scalarSign_pos hs]
  · rcases lt_or_gt_of_ne hb with hb' | hb'
    · have hab := sub_pos.mpr ((mul_neg_of_neg_of_pos hb' hs).trans ha)
      rw [hf, scalarSign_mul]
      simp [ha.ne', scalarSign_pos ha, scalarSign_neg hb', scalarSign_pos hab]
    · have hab := add_pos ha (mul_pos hb' hs)
      simp [scalarSign_pos ha, scalarSign_pos hb', scalarSign_pos hab]

/-- The rational comparison gives the sign of the interpreted real number. -/
theorem radicalSign_eq_sign (a b d : ℚ) (hd : 0 ≤ d) :
    radicalSign a b d = scalarSign ((a : ℝ) + (b : ℝ) * Real.sqrt (d : ℝ)) := by
  have h := radicalSign_real (a : ℝ) (b : ℝ) (d : ℝ) (by exact_mod_cast hd)
  simp only [Rat.cast_eq_zero, scalarSign_ratCast, ← Rat.cast_pow, ← Rat.cast_mul, ← Rat.cast_sub] at h
  exact h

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

noncomputable def RadicalPoint.realize (p : RadicalPoint) : Point :=
  ((p.offset.1 : ℝ) + (p.multiplier.1 : ℝ) * Real.sqrt (p.radicand : ℝ),
    (p.offset.2 : ℝ) + (p.multiplier.2 : ℝ) * Real.sqrt (p.radicand : ℝ))

/-- The geometric fields of the rational C++ lollipop record. -/
structure RationalLollipop where
  center : RationalPoint
  radius : ℚ
  direction : RationalPoint
  radius_pos : 0 < radius
  direction_unit : direction.1 ^ 2 + direction.2 ^ 2 = 1

noncomputable def RationalLollipop.realize (A : RationalLollipop) : Geometry.Lollipop where
  center := ((A.center.1 : ℝ), (A.center.2 : ℝ))
  radius := A.radius
  direction := ((A.direction.1 : ℝ), (A.direction.2 : ℝ))
  radius_pos := by exact_mod_cast A.radius_pos
  direction_unit := by
    dsimp
    exact_mod_cast A.direction_unit

/-- The circle equation and the determinant and projection tests for the ray. -/
def contains (A : RationalLollipop) (p : RadicalPoint) : Bool :=
  let relative := (p.offset.1 - A.center.1, p.offset.2 - A.center.2)
  let b := p.multiplier
  let d := p.radicand
  let constant := dot relative relative + dot b b * d - A.radius ^ 2
  if radicalSign constant (2 * dot relative b) d = 0 then true
  else decide (radicalSign (det relative A.direction) (det b A.direction) d = 0 ∧
    0 ≤ radicalSign (dot relative A.direction - A.radius) (dot b A.direction) d)

private theorem mem_stem_iff_det_dot (A : Geometry.Lollipop) (p : Point) :
    p ∈ stem A ↔
      det (p.1 - A.center.1, p.2 - A.center.2) A.direction = 0 ∧
        A.radius ≤ dot (p.1 - A.center.1, p.2 - A.center.2) A.direction := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    constructor
    · simp only [radialPoint, det, add_sub_cancel_left]
      ring
    · have hdot :
          dot ((radialPoint A t).1 - A.center.1, (radialPoint A t).2 - A.center.2)
            A.direction = t := by
        simp only [radialPoint, dot, add_sub_cancel_left]
        linear_combination t * A.direction_unit
      rwa [hdot]
  · rintro ⟨hdet, hbound⟩
    refine ⟨_, hbound, Prod.ext ?_ ?_⟩
    · dsimp [radialPoint, dot, det] at *
      linear_combination A.direction.2 * hdet - (p.1 - A.center.1) * A.direction_unit
    · dsimp [radialPoint, dot, det] at *
      linear_combination -A.direction.1 * hdet - (p.2 - A.center.2) * A.direction_unit

/-- The executable membership test recognizes the actual Euclidean carrier. -/
theorem contains_eq_true_iff (A : RationalLollipop) (p : RadicalPoint) (hd : 0 ≤ p.radicand) :
    contains A p = true ↔ p.realize ∈ carrier A.realize := by
  let relative : RationalPoint := (p.offset.1 - A.center.1, p.offset.2 - A.center.2)
  let b := p.multiplier
  let d := p.radicand
  have hd' : 0 ≤ d := hd
  have hsqrt : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd)
  have hcircle :
      ((dot relative relative + dot b b * d - A.radius ^ 2 : ℚ) : ℝ) +
        (↑(2 * dot relative b) : ℝ) * Real.sqrt (d : ℝ) =
          sqDist p.realize A.realize.center - A.realize.radius ^ 2 := by
    dsimp [relative, b, dot, sqDist, RadicalPoint.realize, RationalLollipop.realize] at *
    push_cast
    linear_combination -((p.multiplier.1 : ℝ) ^ 2 + (p.multiplier.2 : ℝ) ^ 2) * hsqrt
  have hdet : (↑(det relative A.direction : ℚ) : ℝ) +
        (↑(det b A.direction : ℚ) : ℝ) * Real.sqrt (d : ℝ) =
      det (p.realize.1 - A.realize.center.1, p.realize.2 - A.realize.center.2)
        A.realize.direction := by
    dsimp [relative, b, det, RadicalPoint.realize, RationalLollipop.realize]
    push_cast
    ring
  have hdot : ((dot relative A.direction - A.radius : ℚ) : ℝ) +
        (↑(dot b A.direction : ℚ) : ℝ) * Real.sqrt (d : ℝ) =
      dot (p.realize.1 - A.realize.center.1, p.realize.2 - A.realize.center.2)
        A.realize.direction - A.realize.radius := by
    dsimp [relative, b, dot, RadicalPoint.realize, RationalLollipop.realize]
    push_cast
    ring
  change (if radicalSign (dot relative relative + dot b b * d - A.radius ^ 2)
      (2 * dot relative b) d = 0 then true else
      decide (radicalSign (det relative A.direction) (det b A.direction) d = 0 ∧
        0 ≤ radicalSign (dot relative A.direction - A.radius) (dot b A.direction) d)) = true ↔
    p.realize ∈ carrier A.realize
  simp only [radicalSign_eq_sign _ _ d hd', hcircle, hdet, hdot, scalarSign_eq_zero_iff,
    scalarSign_nonneg_iff, sub_eq_zero, sub_nonneg]
  change _ ↔ sqDist p.realize A.realize.center = A.realize.radius ^ 2 ∨
    p.realize ∈ stem A.realize
  rw [mem_stem_iff_det_dot]
  split_ifs <;> simp_all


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

@[simp] theorem cast_squaredCenterDistance (A B : RationalLollipop) :
    (squaredCenterDistance A B : ℝ) = sqDist A.realize.center B.realize.center := by
  dsimp [squaredCenterDistance, dot, sqDist, RationalLollipop.realize]
  push_cast
  ring

@[simp] theorem cast_stemProjection (A B : RationalLollipop) :
    (stemProjection A B : ℝ) = projectedCenter A.realize B.realize := by
  dsimp [stemProjection, dot, projectedCenter, RationalLollipop.realize]
  push_cast
  rfl

@[simp] theorem cast_stemDiscriminant (A B : RationalLollipop) :
    (stemDiscriminant A B : ℝ) = rayDiscriminant A.realize B.realize := by
  simp [stemDiscriminant, rayDiscriminant, RationalLollipop.realize]

@[simp] theorem cast_stemDeterminant (A B : RationalLollipop) :
    (stemDeterminant A B : ℝ) = stemDet A.realize B.realize := by
  dsimp [stemDeterminant, det, stemDet, RationalLollipop.realize]
  push_cast
  rfl

@[simp] theorem cast_stemParameter (A B : RationalLollipop) :
    (stemParameter A B : ℝ) = stemRayParameter A.realize B.realize := by
  dsimp [stemParameter, det, stemDeterminant, stemRayParameter, stemNumerator,
    stemDet, RationalLollipop.realize]
  push_cast
  rfl

/-- Swapping the carriers negates both determinants in the second ray parameter. -/
theorem stemParameter_swap_formula (A B : RationalLollipop) :
    stemParameter B A =
      det (B.center.1 - A.center.1, B.center.2 - A.center.2) A.direction /
        stemDeterminant A B := by
  have hd : stemDeterminant B A = -stemDeterminant A B := by
    dsimp [stemDeterminant, det]
    ring
  have hn :
      det (A.center.1 - B.center.1, A.center.2 - B.center.2) A.direction =
      -det (B.center.1 - A.center.1, B.center.2 - A.center.2) A.direction := by
    dsimp [det]
    ring
  simp only [stemParameter, hd, hn, neg_div_neg_eq]

/-- The stem condition uses the vertex and discriminant of its intersection quadratic. -/
def strictStemCircle (away : Bool) (A B : RationalLollipop) : Bool :=
  let delta := stemProjection A B - A.radius
  if away then decide (delta < 0 ∧ stemDiscriminant A B < delta ^ 2)
  else decide (0 < delta ∧ 0 < stemDiscriminant A B ∧ stemDiscriminant A B < delta ^ 2)

private theorem stem_discriminant_lt_anchor_iff (A B : RationalLollipop) :
    stemDiscriminant A B < (stemProjection A B - A.radius) ^ 2 ↔
      B.realize.radius ^ 2 < sqDist (radialPoint A.realize A.realize.radius) B.realize.center := by
  have h := ray_circle_completed_square A.realize B.realize A.realize.radius
  constructor
  · intro hq
    have hs :
        (stemDiscriminant A B : ℝ) < ((stemProjection A B : ℝ) - (A.radius : ℝ)) ^ 2 := by
      exact_mod_cast hq
    rw [cast_stemDiscriminant, cast_stemProjection] at hs
    change _ < (_ - A.realize.radius) ^ 2 at hs
    nlinarith only [hs, h]
  · intro hq
    have hs : rayDiscriminant A.realize B.realize <
        (projectedCenter A.realize B.realize - A.realize.radius) ^ 2 := by
      nlinarith only [hq, h]
    rw [← cast_stemDiscriminant, ← cast_stemProjection] at hs
    change _ < (_ - (A.radius : ℝ)) ^ 2 at hs
    exact_mod_cast hs

theorem strictStemCircle_away_true_iff (A B : RationalLollipop) :
    strictStemCircle true A B = true ↔ RayAwayCondition A.realize B.realize := by
  simp only [strictStemCircle, ite_true, decide_eq_true_eq, sub_neg,
    stem_discriminant_lt_anchor_iff, RayAwayCondition]
  rw [← cast_stemProjection]
  change (_ ∧ _) ↔ (((stemProjection A B : ℝ) < (A.radius : ℝ)) ∧ _)
  norm_cast

theorem strictStemCircle_two_true_iff (A B : RationalLollipop) :
    strictStemCircle false A B = true ↔ RayTwoHitCondition A.realize B.realize := by
  simp only [strictStemCircle, Bool.false_eq_true, ite_false, decide_eq_true_eq, sub_pos,
    stem_discriminant_lt_anchor_iff, RayTwoHitCondition]
  rw [← cast_stemProjection, ← cast_stemDiscriminant]
  change (_ ∧ _ ∧ _) ↔ (((A.radius : ℝ) < (stemProjection A B : ℝ)) ∧
    _ ∧ (0 < (stemDiscriminant A B : ℝ)))
  norm_cast
  tauto

/-- The strict cross-cluster guard evaluates the tests in rational arithmetic. -/
def strictCrossPair (i j : Fin 4) (A B : RationalLollipop) : Bool :=
  decide ((A.radius - B.radius) ^ 2 < squaredCenterDistance A B ∧
    squaredCenterDistance A B < (A.radius + B.radius) ^ 2 ∧
    stemDeterminant A B ≠ 0 ∧ A.radius < stemParameter A B ∧ B.radius < stemParameter B A) &&
    strictStemCircle (decide (i = 1 ∧ j = 0)) A B &&
    strictStemCircle (decide (j = 1 ∧ i = 0)) B A

private theorem strictStemCrossing_iff_parameters (A B : Geometry.Lollipop) :
    StrictStemCrossing A B ↔
      stemDet A B ≠ 0 ∧ A.radius < stemRayParameter A B ∧ B.radius < stemRayParameter B A := by
  constructor
  · intro h
    exact ⟨h.det_ne, h.parameter_gt, h.symm.parameter_gt⟩
  · rintro ⟨hd, hA, hB⟩
    have positive (X Y : Geometry.Lollipop) (hdet : stemDet X Y ≠ 0)
        (hparam : X.radius < stemRayParameter X Y) :
        0 < (stemNumerator X Y - X.radius * stemDet X Y) * stemDet X Y := by
      calc
        0 < (stemRayParameter X Y - X.radius) * stemDet X Y ^ 2 :=
          mul_pos (sub_pos.mpr hparam) (sq_pos_of_ne_zero hdet)
        _ = _ := by
          unfold stemRayParameter
          field_simp [hdet]
    refine ⟨positive A B hd hA, positive B A ?_ hB⟩
    rw [stemDet_swap]
    exact neg_ne_zero.mpr hd

private theorem strictCircleCrossing_symm (A B : Geometry.Lollipop) :
    StrictCircleCrossing A B ↔ StrictCircleCrossing B A := by
  have hr : (A.radius - B.radius) ^ 2 = (B.radius - A.radius) ^ 2 := by ring
  unfold StrictCircleCrossing
  rw [hr, sqDist_comm, add_comm]

private theorem strictCross_geometry_tests (A B : RationalLollipop) :
    ((A.radius - B.radius) ^ 2 < squaredCenterDistance A B ∧
      squaredCenterDistance A B < (A.radius + B.radius) ^ 2 ∧
      stemDeterminant A B ≠ 0 ∧ A.radius < stemParameter A B ∧ B.radius < stemParameter B A) ↔
    StrictCircleCrossing A.realize B.realize ∧ StrictStemCrossing A.realize B.realize := by
  rw [strictStemCrossing_iff_parameters]
  unfold StrictCircleCrossing
  rw [← cast_squaredCenterDistance, ← cast_stemDeterminant, ← cast_stemParameter,
    ← cast_stemParameter]
  change _ ↔
    (((A.radius : ℝ) - (B.radius : ℝ)) ^ 2 < (squaredCenterDistance A B : ℝ) ∧
      (squaredCenterDistance A B : ℝ) < ((A.radius : ℝ) + (B.radius : ℝ)) ^ 2) ∧
      (stemDeterminant A B : ℝ) ≠ 0 ∧
      (A.radius : ℝ) < (stemParameter A B : ℝ) ∧ (B.radius : ℝ) < (stemParameter B A : ℝ)
  norm_cast
  tauto

/-- The C++ cross-cluster guard recognizes the existing five and seven pair conditions. -/
theorem strictCrossPair_eq_true_iff (i j : Fin 4) (A B : RationalLollipop) :
    strictCrossPair i j A B = true ↔ BasePairCondition i j A.realize B.realize := by
  have swapped : (j = 1 ∧ i = 0) ↔ (i = 0 ∧ j = 1) := and_comm
  simp only [strictCrossPair, Bool.and_eq_true, decide_eq_true_eq, strictCross_geometry_tests,
    BasePairCondition, swapped]
  by_cases h01 : i = 0 ∧ j = 1
  · have h10 : ¬(i = 1 ∧ j = 0) := by
      rcases h01 with ⟨rfl, rfl⟩
      decide
    rw [decide_eq_false h10, decide_eq_true h01, ite_eq_left h01, strictStemCircle_two_true_iff,
      strictStemCircle_away_true_iff, FivePairCondition]
    tauto
  · by_cases h10 : i = 1 ∧ j = 0
    · rw [decide_eq_true h10, decide_eq_false h01, ite_eq_right h01, ite_eq_left h10,
        strictStemCircle_two_true_iff, strictStemCircle_away_true_iff, FivePairCondition]
      rw [← strictCircleCrossing_symm A.realize B.realize]
      constructor
      · rintro ⟨⟨⟨hc, hs⟩, ha⟩, hb⟩
        exact ⟨hc, hs.symm, hb, ha⟩
      · rintro ⟨hc, hs, hb, ha⟩
        exact ⟨⟨⟨hc, hs.symm⟩, ha⟩, hb⟩
    · rw [decide_eq_false h10, decide_eq_false h01, ite_eq_right h01, ite_eq_right h10,
        strictStemCircle_two_true_iff, strictStemCircle_two_true_iff, SevenPairCondition]
      tauto

end Lollipop.Generator
