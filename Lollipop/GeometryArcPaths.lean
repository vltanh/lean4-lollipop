module

public import Lollipop.PlaneCompactification
public import Lollipop.GeometryPairCrossings

@[expose] public section

noncomputable section

/-!
# Actual arcs for a compactified lollipop

Each circle is split at its radial anchor and antipode. The two semicircles
and the outward ray are explicit injective paths after inversion. Thus the
finite-network Euler theorem can be applied to actual geometric curves.
-/

namespace Lollipop.Geometry

open Set Function
open scoped unitInterval

def pointComplex : Point ≃ₜ ℂ := Complex.equivRealProdCLM.toHomeomorph.symm

def normalCoordinate (A : Lollipop) (p : Point) : ℝ :=
  -(p.1 - A.center.1) * A.direction.2 + (p.2 - A.center.2) * A.direction.1

theorem coordinates_sq (A : Lollipop) (p : Point) :
    stemCoordinate A p ^ 2 + normalCoordinate A p ^ 2 = sqDist p A.center := by
  dsimp [stemCoordinate, normalCoordinate, sqDist]
  linear_combination ((p.1 - A.center.1) ^ 2 + (p.2 - A.center.2) ^ 2) * A.direction_unit

theorem point_eq_coordinates (A : Lollipop) (p : Point) :
    p = (A.center.1 + stemCoordinate A p * A.direction.1 -
        normalCoordinate A p * A.direction.2,
      A.center.2 + stemCoordinate A p * A.direction.2 +
        normalCoordinate A p * A.direction.1) := by
  apply Prod.ext
  · dsimp [stemCoordinate, normalCoordinate]
    linear_combination -(p.1 - A.center.1) * A.direction_unit
  · dsimp [stemCoordinate, normalCoordinate]
    linear_combination -(p.2 - A.center.2) * A.direction_unit

def semicirclePoint (A : Lollipop) (sign : ℝ) (t : unitInterval) : Point :=
  (A.center.1 + A.radius * (1 - 2 * (t : ℝ)) * A.direction.1 -
    sign * (2 * A.radius * Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))) * A.direction.2,
   A.center.2 + A.radius * (1 - 2 * (t : ℝ)) * A.direction.2 +
    sign * (2 * A.radius * Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))) * A.direction.1)

theorem semicirclePoint_zero (A : Lollipop) (sign : ℝ) :
    semicirclePoint A sign 0 = radialPoint A A.radius := by
  ext <;> simp [semicirclePoint, radialPoint]

theorem semicirclePoint_one (A : Lollipop) (sign : ℝ) :
    semicirclePoint A sign 1 = radialPoint A (-A.radius) := by
  ext <;> simp [semicirclePoint, radialPoint] <;> ring

theorem continuous_semicirclePoint (A : Lollipop) (sign : ℝ) :
    Continuous (semicirclePoint A sign) := by
  unfold semicirclePoint
  fun_prop

theorem stemCoordinate_semicirclePoint (A : Lollipop) (sign : ℝ) (t : unitInterval) :
    stemCoordinate A (semicirclePoint A sign t) = A.radius * (1 - 2 * (t : ℝ)) := by
  dsimp [stemCoordinate, semicirclePoint]
  linear_combination A.radius * (1 - 2 * (t : ℝ)) * A.direction_unit

theorem semicirclePoint_injective (A : Lollipop) (sign : ℝ) :
    Injective (semicirclePoint A sign) := by
  intro s t h
  have h' := congrArg (stemCoordinate A) h
  rw [stemCoordinate_semicirclePoint, stemCoordinate_semicirclePoint] at h'
  have h'' := mul_left_cancel₀ (ne_of_gt A.radius_pos) h'
  apply Subtype.ext
  linarith only [h'']

theorem semicirclePoint_mem_circle (A : Lollipop) {sign : ℝ} (hsign : sign ^ 2 = 1)
    (t : unitInterval) : semicirclePoint A sign t ∈ circle A := by
  have ht : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) :=
    mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
  have hsqrt := Real.sq_sqrt ht
  change sqDist (semicirclePoint A sign t) A.center = A.radius ^ 2
  dsimp [sqDist, semicirclePoint]
  linear_combination
    (A.radius ^ 2 * (1 - 2 * (t : ℝ)) ^ 2 +
      sign ^ 2 * (2 * A.radius * Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))) ^ 2) *
      A.direction_unit +
    4 * A.radius ^ 2 * sign ^ 2 * hsqrt +
    4 * A.radius ^ 2 * (t : ℝ) * (1 - (t : ℝ)) * hsign

def semicirclePath (A : Lollipop) (sign : ℝ) :
    Path (pointComplex (radialPoint A A.radius))
      (pointComplex (radialPoint A (-A.radius))) where
  toFun t := pointComplex (semicirclePoint A sign t)
  continuous_toFun := pointComplex.continuous.comp (continuous_semicirclePoint A sign)
  source' := congrArg pointComplex (semicirclePoint_zero A sign)
  target' := congrArg pointComplex (semicirclePoint_one A sign)

theorem semicirclePath_injective (A : Lollipop) (sign : ℝ) :
    Injective (semicirclePath A sign) :=
  pointComplex.injective.comp (semicirclePoint_injective A sign)

/-- The two explicit semicircles cover exactly the original circle. -/
theorem circle_eq_semicircle_ranges (A : Lollipop) :
    circle A = range (semicirclePoint A 1) ∪ range (semicirclePoint A (-1)) := by
  apply Subset.antisymm
  · intro p hp
    have hp' : sqDist p A.center = A.radius ^ 2 := hp
    let a := stemCoordinate A p
    let b := normalCoordinate A p
    have hab : a ^ 2 + b ^ 2 = A.radius ^ 2 := (coordinates_sq A p).trans hp'
    have ha0 : -A.radius ≤ a := by nlinarith only [hab, sq_nonneg b, A.radius_pos]
    have ha1 : a ≤ A.radius := by nlinarith only [hab, sq_nonneg b, A.radius_pos]
    have hr := A.radius_pos
    have hr0 : A.radius ≠ 0 := ne_of_gt hr
    let t : unitInterval := ⟨(1 - a / A.radius) / 2, by
      constructor
      · apply div_nonneg
        · exact sub_nonneg.mpr ((div_le_one hr).mpr ha1)
        · norm_num
      · have hdiv : -1 ≤ a / A.radius := (le_div_iff₀ hr).mpr (by simpa using ha0)
        linarith⟩
    have hat : A.radius * (1 - 2 * (t : ℝ)) = a := by
      dsimp [t]
      field_simp
      ring
    have htpos : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) :=
      mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
    let h := 2 * A.radius * Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))
    have hh : 0 ≤ h := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    have hhsq : h ^ 2 = b ^ 2 := by
      have hsqrt := Real.sq_sqrt htpos
      dsimp [h]
      linear_combination 4 * A.radius ^ 2 * hsqrt - hab -
        (a + A.radius * (1 - 2 * (t : ℝ))) * hat
    have hpoint (sign : ℝ) (hsgn : sign * h = b) : semicirclePoint A sign t = p := by
      rw [point_eq_coordinates A p]
      apply Prod.ext <;> dsimp [semicirclePoint]
      · change _ = A.center.1 + a * A.direction.1 - b * A.direction.2
        rw [hat]
        change _ = _
        rw [show sign * (2 * A.radius * Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))) = b from hsgn]
      · change _ = A.center.2 + a * A.direction.2 + b * A.direction.1
        rw [hat]
        rw [show sign * (2 * A.radius * Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))) = b from hsgn]
    by_cases hb : 0 ≤ b
    · left
      refine ⟨t, hpoint 1 ?_⟩
      nlinarith only [hh, hb, hhsq]
    · right
      refine ⟨t, hpoint (-1) ?_⟩
      have hb' : b ≤ 0 := le_of_not_ge hb
      nlinarith only [hh, hb', hhsq]
  · rintro p (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact semicirclePoint_mem_circle A (by norm_num) t
    · exact semicirclePoint_mem_circle A (by norm_num) t

def complexCarrier (A : Lollipop) : Set ℂ := pointComplex '' carrier A

theorem isClosed_complexCarrier (A : Lollipop) : IsClosed (complexCarrier A) :=
  pointComplex.isClosedMap _ (isClosed_carrier A)

def invertedSemicirclePath (A : Lollipop) (p : ℂ) (hp : p ∉ complexCarrier A)
    (sign : ℝ) (hsign : sign ^ 2 = 1) :
    Path ((pointComplex (radialPoint A A.radius) - p)⁻¹)
      ((pointComplex (radialPoint A (-A.radius)) - p)⁻¹) where
  toFun t := (semicirclePath A sign t - p)⁻¹
  continuous_toFun := by
    apply ((semicirclePath A sign).continuous.sub continuous_const).inv₀
    intro t ht
    apply hp
    exact ⟨semicirclePoint A sign t,
      Or.inl (semicirclePoint_mem_circle A hsign t), sub_eq_zero.mp ht⟩
  source' := by rw [Path.source]
  target' := by rw [Path.target]

theorem invertedSemicirclePath_injective (A : Lollipop) (p : ℂ)
    (hp : p ∉ complexCarrier A) (sign : ℝ) (hsign : sign ^ 2 = 1) :
    Injective (invertedSemicirclePath A p hp sign hsign) := by
  intro s t h
  apply semicirclePath_injective A sign
  exact sub_left_injective (inv_injective h)

theorem direction_complex_ne_zero (A : Lollipop) : pointComplex A.direction ≠ 0 := by
  intro h
  have hre : A.direction.1 = 0 := by
    simpa [pointComplex] using congrArg Complex.re h
  have him : A.direction.2 = 0 := by
    simpa [pointComplex] using congrArg Complex.im h
  have hu := A.direction_unit
  rw [hre, him] at hu
  norm_num at hu

def rayDenominator (A : Lollipop) (p : ℂ) (s : unitInterval) : ℂ :=
  (s : ℝ) * (pointComplex (radialPoint A A.radius) - p) +
    (1 - (s : ℝ)) * pointComplex A.direction

theorem pointComplex_radialPoint (A : Lollipop) (t : ℝ) :
    pointComplex (radialPoint A t) = pointComplex A.center + t * pointComplex A.direction := by
  apply Complex.ext <;> simp [pointComplex, radialPoint] <;> ring

theorem rayDenominator_ne_zero (A : Lollipop) (p : ℂ) (hp : p ∉ complexCarrier A)
    (s : unitInterval) : rayDenominator A p s ≠ 0 := by
  by_cases hs : (s : ℝ) = 0
  · simpa [rayDenominator, hs] using direction_complex_ne_zero A
  have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs)
  have hsc : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  intro hd
  have heq : p = pointComplex (radialPoint A
      (A.radius + (1 - (s : ℝ)) / (s : ℝ))) := by
    rw [pointComplex_radialPoint]
    dsimp [rayDenominator] at hd
    rw [pointComplex_radialPoint] at hd
    push_cast
    field_simp [hsc]
    linear_combination -hd
  apply hp
  refine ⟨radialPoint A (A.radius + (1 - (s : ℝ)) / (s : ℝ)), ?_, heq.symm⟩
  right
  exact ⟨_, le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr s.property.2) hspos.le), rfl⟩

def invertedRayPoint (A : Lollipop) (p : ℂ) (s : unitInterval) : ℂ :=
  (s : ℝ) / rayDenominator A p s

theorem continuous_invertedRayPoint (A : Lollipop) (p : ℂ) (hp : p ∉ complexCarrier A) :
    Continuous (invertedRayPoint A p) := by
  apply Continuous.div
  · fun_prop
  · unfold rayDenominator
    fun_prop
  · exact rayDenominator_ne_zero A p hp

theorem invertedRayPoint_zero (A : Lollipop) (p : ℂ) : invertedRayPoint A p 0 = 0 := by
  simp [invertedRayPoint]

theorem invertedRayPoint_one (A : Lollipop) (p : ℂ) :
    invertedRayPoint A p 1 = (pointComplex (radialPoint A A.radius) - p)⁻¹ := by
  simp [invertedRayPoint, rayDenominator, one_div]

def invertedRayPath (A : Lollipop) (p : ℂ) (hp : p ∉ complexCarrier A) :
    Path 0 ((pointComplex (radialPoint A A.radius) - p)⁻¹) where
  toFun := invertedRayPoint A p
  continuous_toFun := continuous_invertedRayPoint A p hp
  source' := invertedRayPoint_zero A p
  target' := invertedRayPoint_one A p

theorem invertedRayPath_injective (A : Lollipop) (p : ℂ) (hp : p ∉ complexCarrier A) :
    Injective (invertedRayPath A p hp) := by
  intro s t h
  have hc := (div_eq_div_iff (rayDenominator_ne_zero A p hp s)
    (rayDenominator_ne_zero A p hp t)).mp h
  have hd : (((s : ℝ) : ℂ) - (t : ℝ)) * pointComplex A.direction = 0 := by
    dsimp [rayDenominator] at hc
    linear_combination hc
  have hst := (mul_eq_zero.mp hd).resolve_right (direction_complex_ne_zero A)
  apply Subtype.ext
  exact_mod_cast sub_eq_zero.mp hst

/-- The compactified ray has exactly the original ray image plus its new
endpoint at infinity. -/
theorem invertedRayPath_range (A : Lollipop) (p : ℂ) (hp : p ∉ complexCarrier A) :
    range (invertedRayPath A p hp) =
      insert 0 ((fun z => (pointComplex z - p)⁻¹) '' stem A) := by
  have hu := direction_complex_ne_zero A
  apply Subset.antisymm
  · rintro z ⟨s, rfl⟩
    by_cases hs : (s : ℝ) = 0
    · left
      simp [invertedRayPath, invertedRayPoint, hs]
    · right
      have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs)
      have hsc : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
      refine ⟨radialPoint A (A.radius + (1 - (s : ℝ)) / (s : ℝ)), ?_, ?_⟩
      · exact ⟨_, le_add_of_nonneg_right
          (div_nonneg (sub_nonneg.mpr s.property.2) hspos.le), rfl⟩
      · change (pointComplex (radialPoint A (A.radius + (1 - (s : ℝ)) / (s : ℝ))) - p)⁻¹ =
          (s : ℝ) / rayDenominator A p s
        have hpoint : pointComplex
            (radialPoint A (A.radius + (1 - (s : ℝ)) / (s : ℝ))) - p ≠ 0 := by
          intro hz
          apply hp
          refine ⟨_, Or.inr ⟨_, ?_, rfl⟩, sub_eq_zero.mp hz⟩
          exact le_add_of_nonneg_right
            (div_nonneg (sub_nonneg.mpr s.property.2) hspos.le)
        rw [← one_div]
        apply (div_eq_div_iff hpoint (rayDenominator_ne_zero A p hp s)).2
        rw [pointComplex_radialPoint]
        dsimp [rayDenominator]
        rw [pointComplex_radialPoint]
        push_cast
        field_simp [hsc]
        ring
  · rintro z (hz | ⟨q, ⟨t, ht, hqt⟩, hqz⟩)
    · subst z
      exact ⟨0, invertedRayPoint_zero A p⟩
    · subst q
      subst z
      have hpos : 0 < 1 + t - A.radius := by linarith
      have hnonzero : 1 + t - A.radius ≠ 0 := ne_of_gt hpos
      let s : unitInterval := ⟨1 / (1 + t - A.radius), by
        constructor
        · exact (one_div_pos.mpr hpos).le
        · exact (div_le_one hpos).mpr (by linarith)⟩
      have hs : (s : ℝ) ≠ 0 := ne_of_gt (one_div_pos.mpr hpos)
      have hsc : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
      have hparam : A.radius + (1 - (s : ℝ)) / (s : ℝ) = t := by
        dsimp [s]
        field_simp [hnonzero]
        ring
      refine ⟨s, ?_⟩
      change (s : ℝ) / rayDenominator A p s = (pointComplex (radialPoint A t) - p)⁻¹
      rw [← hparam, pointComplex_radialPoint]
      have hden := rayDenominator_ne_zero A p hp s
      dsimp [rayDenominator] at hden ⊢
      rw [pointComplex_radialPoint] at hden ⊢
      push_cast
      field_simp [hsc, hden]
      ring

end Lollipop.Geometry
