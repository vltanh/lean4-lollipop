module

public import Lollipop.GeometryArcPaths
public import Lollipop.GeometryCrossingAdditivity

@[expose] public section

noncomputable section

/-! # The endpoint intersections of the three lollipop arcs -/

namespace Lollipop.Geometry

open Set Function
open scoped Classical unitInterval

theorem normalCoordinate_semicirclePoint (A : Lollipop) (sign : ℝ) (t : unitInterval) :
    normalCoordinate A (semicirclePoint A sign t) =
      sign * (2 * A.radius * Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))) := by
  dsimp [normalCoordinate, semicirclePoint]
  linear_combination
    sign * (2 * A.radius * Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))) * A.direction_unit

theorem semicircle_ranges_inter_subset (A : Lollipop) :
    range (semicirclePoint A 1) ∩ range (semicirclePoint A (-1)) ⊆
      {radialPoint A A.radius, radialPoint A (-A.radius)} := by
  rintro z ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
  have hst : semicirclePoint A 1 s = semicirclePoint A (-1) t := hs.trans ht.symm
  have hcoord := congrArg (stemCoordinate A) hst
  rw [stemCoordinate_semicirclePoint, stemCoordinate_semicirclePoint] at hcoord
  have hparam : s = t := by
    apply Subtype.ext
    nlinarith only [hcoord, A.radius_pos]
  subst t
  have hn := congrArg (normalCoordinate A) hst
  rw [normalCoordinate_semicirclePoint, normalCoordinate_semicirclePoint] at hn
  have hzero : Real.sqrt ((s : ℝ) * (1 - (s : ℝ))) = 0 := by
    have hp : 2 * A.radius * Real.sqrt ((s : ℝ) * (1 - (s : ℝ))) = 0 := by
      linarith only [hn]
    exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) A.radius_pos.ne')
  have hnonneg : 0 ≤ (s : ℝ) * (1 - (s : ℝ)) :=
    mul_nonneg s.property.1 (sub_nonneg.mpr s.property.2)
  have hsqrt := Real.sq_sqrt hnonneg
  rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsqrt
  have hor : (s : ℝ) = 0 ∨ (s : ℝ) = 1 := by
    rcases mul_eq_zero.mp hsqrt.symm with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hor with h | h
  · have hs₀ : s = 0 := Subtype.ext h
    left
    rw [← hs, hs₀, semicirclePoint_zero]
  · have hs₁ : s = 1 := Subtype.ext h
    right
    change z = radialPoint A (-A.radius)
    rw [← hs, hs₁, semicirclePoint_one]

theorem semicircle_ranges_inter_finite (A : Lollipop) :
    (range (semicirclePoint A 1) ∩ range (semicirclePoint A (-1))).Finite :=
  ((Set.finite_singleton (radialPoint A (-A.radius))).insert
    (radialPoint A A.radius)).subset
    (semicircle_ranges_inter_subset A)

theorem semicircle_ranges_inter (A : Lollipop) :
    range (semicirclePoint A 1) ∩ range (semicirclePoint A (-1)) =
      {radialPoint A A.radius, radialPoint A (-A.radius)} := by
  apply Subset.antisymm (semicircle_ranges_inter_subset A)
  rintro z (hz | hz)
  · subst z
    exact ⟨⟨0, semicirclePoint_zero A 1⟩, ⟨0, semicirclePoint_zero A (-1)⟩⟩
  · subst z
    exact ⟨⟨1, semicirclePoint_one A 1⟩, ⟨1, semicirclePoint_one A (-1)⟩⟩

theorem circle_inter_stem (A : Lollipop) :
    circle A ∩ stem A = {radialPoint A A.radius} := by
  ext q
  constructor
  · intro h
    exact circle_stem_point_eq_anchor A q h.1 h.2
  · intro h
    change q = radialPoint A A.radius at h
    subst q
    constructor
    · exact sqDist_radialPoint_self A A.radius
    · exact ⟨A.radius, le_rfl, rfl⟩

end Lollipop.Geometry
