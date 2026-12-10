module

public import Lollipop.GeometryLowerBounds
public import Lollipop.GeometryCrossingAdditivity

@[expose] public section

noncomputable section

/-!
# An exact four-lollipop construction

The four centers, radii and unit directions are rational. They realize the
classical crossing table with five crossings for the first pair and seven
for every other pair. The verification uses strict inequalities and the
geometric intersection lemmas, not numerical approximation or an oracle.
-/

namespace Lollipop.Geometry

def baseLollipop : Fin 4 → Lollipop :=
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

/-- Exact center-based parameters of the six stem intersections. -/
def baseStemParameter : Fin 4 → Fin 4 → ℝ :=
  ![![0, 2989 / 250, 4723 / 400, 2377 / 200],
    ![143 / 125, 0, 143 / 140, 1703 / 1650],
    ![819 / 80, 285 / 28, 0, 4883 / 480],
    ![401 / 40, 1663 / 165, 4843 / 480, 0]]

theorem base_circles_cross (i j : Fin 4) (hij : i ≠ j) :
    ((baseLollipop i).radius - (baseLollipop j).radius) ^ 2 <
        sqDist (baseLollipop i).center (baseLollipop j).center ∧
      sqDist (baseLollipop i).center (baseLollipop j).center <
        ((baseLollipop i).radius + (baseLollipop j).radius) ^ 2 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [baseLollipop, sqDist] at *

theorem base_direction_determinant_ne (i j : Fin 4) (hij : i ≠ j) :
    (baseLollipop i).direction.1 * (baseLollipop j).direction.2 -
      (baseLollipop i).direction.2 * (baseLollipop j).direction.1 ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [baseLollipop] at *

theorem base_stem_parameter_gt (i j : Fin 4) (hij : i ≠ j) :
    (baseLollipop i).radius < baseStemParameter i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [baseLollipop, baseStemParameter] at *

theorem base_stems_meet (i j : Fin 4) (hij : i ≠ j) :
    radialPoint (baseLollipop i) (baseStemParameter i j) =
      radialPoint (baseLollipop j) (baseStemParameter j i) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [baseLollipop, baseStemParameter, radialPoint, Prod.ext_iff] at *

theorem base_anchors_avoid (i j : Fin 4) (hij : i ≠ j) :
    radialPoint (baseLollipop i) (baseLollipop i).radius ∉
      carrier (baseLollipop j) := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals
    rintro (hc | ⟨t, ht, hp⟩)
    · norm_num [baseLollipop, radialPoint, sqDist] at hc
    · have hx := congrArg Prod.fst hp
      have hy := congrArg Prod.snd hp
      norm_num [baseLollipop, radialPoint] at hx <;>
        norm_num [baseLollipop, radialPoint] at hy <;>
        norm_num [baseLollipop, radialPoint] at ht <;> linarith

theorem base_rayCircle_two (i j : Fin 4) (hij : i ≠ j)
    (hexception : ¬ (i = 1 ∧ j = 0)) :
    (stem (baseLollipop i) ∩ circle (baseLollipop j)).encard = 2 := by
  apply rayCircle_encard_eq_two
  all_goals
    fin_cases i <;> fin_cases j <;>
      norm_num [baseLollipop, radialPoint, sqDist, projectedCenter,
        rayDiscriminant] at *

theorem base_rayCircle_exception :
    stem (baseLollipop 1) ∩ circle (baseLollipop 0) = ∅ := by
  apply rayCircle_eq_empty_of_away
  · norm_num [baseLollipop, projectedCenter]
  · norm_num [baseLollipop, sqDist, radialPoint]

theorem base_circleCircle_two (i j : Fin 4) (hij : i ≠ j) :
    (circle (baseLollipop i) ∩ circle (baseLollipop j)).encard = 2 :=
  circleCircle_encard_eq_two _ _ (base_circles_cross i j hij).1
    (base_circles_cross i j hij).2

theorem base_stemStem_one (i j : Fin 4) (hij : i ≠ j) :
    (stem (baseLollipop i) ∩ stem (baseLollipop j)).encard = 1 :=
  stemStem_encard_eq_one _ _ (base_direction_determinant_ne i j hij)
    (baseStemParameter i j) (baseStemParameter j i)
    (base_stem_parameter_gt i j hij).le (base_stem_parameter_gt j i hij.symm).le
    (base_stems_meet i j hij)

theorem base_pair_zero_one :
    (carrier (baseLollipop 0) ∩ carrier (baseLollipop 1)).encard = 5 := by
  rw [carrier_intersection_encard_eq_sum _ _
    (base_anchors_avoid 0 1 (by decide)) (base_anchors_avoid 1 0 (by decide))]
  rw [base_circleCircle_two 0 1 (by decide),
    Set.inter_comm (circle (baseLollipop 0)) (stem (baseLollipop 1)),
    base_rayCircle_exception, Set.encard_empty,
    base_rayCircle_two 0 1 (by decide) (by decide),
    base_stemStem_one 0 1 (by decide)]
  norm_num

/-- The actual five/seven crossing table, for all twelve ordered distinct
pairs of the concrete Euclidean lollipops. -/
theorem base_pair_crossings (i j : Fin 4) (hij : i ≠ j) :
    (carrier (baseLollipop i) ∩ carrier (baseLollipop j)).encard =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 5 else 7 := by
  by_cases h01 : i = 0 ∧ j = 1
  · rcases h01 with ⟨rfl, rfl⟩
    simpa using base_pair_zero_one
  by_cases h10 : i = 1 ∧ j = 0
  · rcases h10 with ⟨rfl, rfl⟩
    rw [if_pos (Or.inr ⟨rfl, rfl⟩), Set.inter_comm]
    exact base_pair_zero_one
  rw [if_neg (not_or.mpr ⟨h01, h10⟩)]
  rw [carrier_intersection_encard_eq_sum _ _
    (base_anchors_avoid i j hij) (base_anchors_avoid j i hij.symm)]
  rw [base_circleCircle_two i j hij,
    Set.inter_comm (circle (baseLollipop i)) (stem (baseLollipop j)),
    base_rayCircle_two i j hij h10,
    base_rayCircle_two j i hij.symm (by simpa only [and_comm] using h01),
    base_stemStem_one i j hij]
  norm_num

end Lollipop.Geometry
