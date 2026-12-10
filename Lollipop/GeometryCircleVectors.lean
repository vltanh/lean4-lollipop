module

public import Lollipop.GeometryStatement

@[expose] public section

/-!
# The four-dimensional circle representation

A circle of positive radius is represented by a vector in `ℝ⁴`.  A fixed
symmetric bilinear form takes value one on each such vector.  For two
crossing circles with center-distance squared greater than the sum of
their squared radii, its value lies strictly between minus one and zero.

These are the exact geometric inputs to Paulsen's five-circle obstruction.
They depend only on the circles; the stem directions are unrestricted.
-/

namespace Lollipop.Geometry

abbrev CircleSpace := Fin 4 → ℝ

theorem circleSpace_finrank : Module.finrank ℝ CircleSpace = 4 := by
  simpa only [CircleSpace] using (Module.finrank_fin_fun ℝ (n := 4))

/-- The normalized circle vector `(1, r² - |c|², c) / r`. -/
noncomputable def circleVector (A : Lollipop) : CircleSpace :=
  ![1 / A.radius,
    (A.radius ^ 2 - A.center.1 ^ 2 - A.center.2 ^ 2) / A.radius,
    A.center.1 / A.radius,
    A.center.2 / A.radius]

/-- The positive first coordinate of a normalized circle vector. -/
def circleFunctional : CircleSpace →ₗ[ℝ] ℝ where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The symmetric bilinear form
`(v₀ w₁ + v₁ w₀)/2 + v₂ w₂ + v₃ w₃`. -/
noncomputable def circleBilinear : CircleSpace →ₗ[ℝ] CircleSpace →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun w =>
        (v 0 * w 1 + v 1 * w 0) / 2 + v 2 * w 2 + v 3 * w 3
      map_add' := by
        intro w z
        dsimp
        ring
      map_smul' := by
        intro r w
        dsimp
        ring }
  map_add' := by
    intro v z
    ext w
    dsimp
    ring
  map_smul' := by
    intro r v
    ext w
    dsimp
    ring

@[simp] theorem circleFunctional_apply (v : CircleSpace) :
    circleFunctional v = v 0 := rfl

@[simp] theorem circleBilinear_apply (v w : CircleSpace) :
    circleBilinear v w =
      (v 0 * w 1 + v 1 * w 0) / 2 + v 2 * w 2 + v 3 * w 3 := rfl

theorem circleBilinear_symmetric (v w : CircleSpace) :
    circleBilinear v w = circleBilinear w v := by
  simp only [circleBilinear_apply]
  ring

theorem circleFunctional_circleVector_pos (A : Lollipop) :
    0 < circleFunctional (circleVector A) := by
  change 0 < 1 / A.radius
  exact one_div_pos.mpr A.radius_pos

/-- The bilinear pairing records the ordinary squared Euclidean distance
between the circle centers. -/
theorem circleBilinear_circleVector (A B : Lollipop) :
    circleBilinear (circleVector A) (circleVector B) =
      (A.radius ^ 2 + B.radius ^ 2 - sqDist A.center B.center) /
        (2 * A.radius * B.radius) := by
  have ha : A.radius ≠ 0 := ne_of_gt A.radius_pos
  have hb : B.radius ≠ 0 := ne_of_gt B.radius_pos
  rw [circleBilinear_apply]
  dsimp [circleVector, sqDist]
  field_simp [ha, hb] <;> ring

theorem circleBilinear_circleVector_self (A : Lollipop) :
    circleBilinear (circleVector A) (circleVector A) = 1 := by
  rw [circleBilinear_circleVector]
  dsimp [sqDist]
  field_simp [ne_of_gt A.radius_pos] <;> ring

/-- Crossing circles at an obtuse consistently oriented angle have pairing
strictly between minus one and zero. -/
theorem circleVector_pair_bounds (A B : Lollipop)
    (hsep : A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center)
    (hcross : sqDist A.center B.center < (A.radius + B.radius) ^ 2) :
    -1 < circleBilinear (circleVector A) (circleVector B) ∧
      circleBilinear (circleVector A) (circleVector B) < 0 := by
  have hden : 0 < 2 * A.radius * B.radius :=
    mul_pos (mul_pos (by norm_num) A.radius_pos) B.radius_pos
  rw [circleBilinear_circleVector]
  constructor
  · apply (lt_div_iff₀ hden).mpr
    nlinarith only [hcross]
  · exact div_neg_of_neg_of_pos (sub_neg.mpr hsep) hden

end Lollipop.Geometry
