module

public import Lollipop.GeometryPairCrossings

@[expose] public section

noncomputable section

/-!
# Strict algebraic criteria for geometric lower bounds

These lemmas count intersections of the actual circles and outward rays.
Square roots provide explicit witnesses; all conclusions use extended set
cardinality, so no infinite set can masquerade as a finite intersection set.
-/

namespace Lollipop.Geometry

/-- The discriminant of the monic equation for a radial line and a circle. -/
def rayDiscriminant (A B : Lollipop) : ℝ :=
  projectedCenter A B ^ 2 - sqDist A.center B.center + B.radius ^ 2

theorem ray_circle_completed_square (A B : Lollipop) (t : ℝ) :
    sqDist (radialPoint A t) B.center - B.radius ^ 2 =
      (t - projectedCenter A B) ^ 2 - rayDiscriminant A B := by
  rw [ray_circle_polynomial]
  dsimp [rayDiscriminant]
  ring

/-- Two transverse circle intersections, certified by the strict triangle
inequalities for their center distance. -/
theorem circleCircle_encard_eq_two (A B : Lollipop)
    (hlower : (A.radius - B.radius) ^ 2 < sqDist A.center B.center)
    (hupper : sqDist A.center B.center < (A.radius + B.radius) ^ 2) :
    (circle A ∩ circle B).encard = 2 := by
  let dx := B.center.1 - A.center.1
  let dy := B.center.2 - A.center.2
  let d := sqDist A.center B.center
  let k := (d + A.radius ^ 2 - B.radius ^ 2) / 2
  have hk : 2 * k = d + A.radius ^ 2 - B.radius ^ 2 := by
    dsimp [k]
    ring
  have hd : 0 < d := lt_of_le_of_lt (sq_nonneg _) hlower
  have hdn : d ≠ 0 := ne_of_gt hd
  have hdxy : d = dx ^ 2 + dy ^ 2 := by
    dsimp [d, dx, dy, sqDist]
    ring
  have hrad : 0 < d * A.radius ^ 2 - k ^ 2 := by
    have hp := mul_pos (sub_pos.mpr hupper) (sub_pos.mpr hlower)
    dsimp [k, d] at *
    nlinarith only [hp]
  let z := Real.sqrt (d * A.radius ^ 2 - k ^ 2)
  have hz : 0 < z := Real.sqrt_pos.2 hrad
  have hzsq : z ^ 2 = d * A.radius ^ 2 - k ^ 2 :=
    Real.sq_sqrt (le_of_lt hrad)
  let p : Point :=
    (A.center.1 + (k * dx - z * dy) / d,
      A.center.2 + (k * dy + z * dx) / d)
  let q : Point :=
    (A.center.1 + (k * dx + z * dy) / d,
      A.center.2 + (k * dy - z * dx) / d)
  have hpA : p ∈ circle A := by
    change sqDist p A.center = A.radius ^ 2
    dsimp [p, sqDist]
    field_simp [hdn]
    linear_combination d * hzsq - (k ^ 2 + z ^ 2) * hdxy
  have hqA : q ∈ circle A := by
    change sqDist q A.center = A.radius ^ 2
    dsimp [q, sqDist]
    field_simp [hdn]
    linear_combination d * hzsq - (k ^ 2 + z ^ 2) * hdxy
  have hpB : p ∈ circle B := by
    have ha : sqDist p A.center = A.radius ^ 2 := hpA
    change sqDist p B.center = B.radius ^ 2
    have hx : p.1 - B.center.1 = (k * dx - z * dy) / d - dx := by
      dsimp [p, dx]
      ring
    have hy : p.2 - B.center.2 = (k * dy + z * dx) / d - dy := by
      dsimp [p, dy]
      ring
    rw [sqDist, hx, hy]
    field_simp [hdn]
    linear_combination d * hzsq - ((k - d) ^ 2 + z ^ 2) * hdxy - d ^ 2 * hk
  have hqB : q ∈ circle B := by
    change sqDist q B.center = B.radius ^ 2
    have hx : q.1 - B.center.1 = (k * dx + z * dy) / d - dx := by
      dsimp [q, dx]
      ring
    have hy : q.2 - B.center.2 = (k * dy - z * dx) / d - dy := by
      dsimp [q, dy]
      ring
    rw [sqDist, hx, hy]
    field_simp [hdn]
    linear_combination d * hzsq - ((k - d) ^ 2 + z ^ 2) * hdxy - d ^ 2 * hk
  have hpq : p ≠ q := by
    intro heq
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    change A.center.1 + (k * dx - z * dy) / d =
      A.center.1 + (k * dx + z * dy) / d at hx
    change A.center.2 + (k * dy + z * dx) / d =
      A.center.2 + (k * dy - z * dx) / d at hy
    have hzy : z * dy = 0 := by
      field_simp [hdn] at hx
      nlinarith only [hx]
    have hzx : z * dx = 0 := by
      field_simp [hdn] at hy
      nlinarith only [hy]
    have hdx : dx = 0 := (mul_eq_zero.mp hzx).resolve_left (ne_of_gt hz)
    have hdy : dy = 0 := (mul_eq_zero.mp hzy).resolve_left (ne_of_gt hz)
    rw [hdx, hdy] at hdxy
    nlinarith only [hdxy, hd]
  have hc : A.center ≠ B.center := by
    intro heq
    have : d = 0 := by simp [d, heq, sqDist]
    exact hdn this
  apply le_antisymm (circleCircle_encard_le_two A B hc)
  have hs : ({p, q} : Set Point) ⊆ circle A ∩ circle B := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · subst x
      exact ⟨hpA, hpB⟩
    · have : x = q := Set.mem_singleton_iff.mp hx
      subst x
      exact ⟨hqA, hqB⟩
  simpa only [Set.encard_pair hpq] using Set.encard_le_encard hs

/-- If the vertex of the ray's circle equation is beyond its anchor, the
anchor is outside the other circle, and the discriminant is positive, both
roots lie strictly beyond the anchor. -/
theorem rayCircle_encard_eq_two (A B : Lollipop)
    (hvertex : A.radius < projectedCenter A B)
    (hanchor : B.radius ^ 2 < sqDist (radialPoint A A.radius) B.center)
    (hdisc : 0 < rayDiscriminant A B) :
    (stem A ∩ circle B).encard = 2 := by
  let b := projectedCenter A B
  let z := Real.sqrt (rayDiscriminant A B)
  have hz : 0 < z := Real.sqrt_pos.2 hdisc
  have hzsq : z ^ 2 = rayDiscriminant A B :=
    Real.sq_sqrt (le_of_lt hdisc)
  have hanc := ray_circle_completed_square A B A.radius
  have hleft : A.radius < b - z := by
    change A.radius < b at hvertex
    change _ = (A.radius - b) ^ 2 - rayDiscriminant A B at hanc
    nlinarith only [hvertex, hanchor, hanc, hzsq, hz]
  have hright : A.radius < b + z := by linarith
  have hroot (s : ℝ) (hs : (s - b) ^ 2 = rayDiscriminant A B) :
      sqDist (radialPoint A s) B.center = B.radius ^ 2 := by
    have h := ray_circle_completed_square A B s
    change _ = (s - b) ^ 2 - rayDiscriminant A B at h
    linarith
  have hx : b - z ∈ rayCircleParameters A B :=
    ⟨le_of_lt hleft, hroot _ (by nlinarith only [hzsq])⟩
  have hy : b + z ∈ rayCircleParameters A B :=
    ⟨le_of_lt hright, hroot _ (by nlinarith only [hzsq])⟩
  have hne : b - z ≠ b + z := by linarith
  apply le_antisymm (rayCircle_encard_le_two A B)
  rw [rayCircle_encard_eq_parameters]
  have hs : ({b - z, b + z} : Set ℝ) ⊆ rayCircleParameters A B := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with ht | ht
    · simpa only [ht] using hx
    · simpa only [Set.mem_singleton_iff.mp ht] using hy
  simpa only [Set.encard_pair hne] using Set.encard_le_encard hs

/-- A ray whose anchor lies strictly inside a circle exits it exactly once. -/
theorem rayCircle_encard_eq_one_of_anchor_inside (A B : Lollipop)
    (hanchor : sqDist (radialPoint A A.radius) B.center < B.radius ^ 2) :
    (stem A ∩ circle B).encard = 1 := by
  let b := projectedCenter A B
  let z := Real.sqrt (rayDiscriminant A B)
  have hanc := ray_circle_completed_square A B A.radius
  have hdisc : 0 < rayDiscriminant A B := by
    nlinarith only [hanchor, hanc, sq_nonneg (A.radius - projectedCenter A B)]
  have hz : 0 < z := Real.sqrt_pos.2 hdisc
  have hzsq : z ^ 2 = rayDiscriminant A B :=
    Real.sq_sqrt (le_of_lt hdisc)
  have hleft : b - z < A.radius := by
    change _ = (A.radius - b) ^ 2 - rayDiscriminant A B at hanc
    nlinarith only [hanchor, hanc, hzsq, hz]
  have hright : A.radius < b + z := by
    change _ = (A.radius - b) ^ 2 - rayDiscriminant A B at hanc
    nlinarith only [hanchor, hanc, hzsq, hz]
  have heq : rayCircleParameters A B = {b + z} := by
    ext t
    constructor
    · rintro ⟨ht, hc⟩
      have hp := ray_circle_completed_square A B t
      rw [hc] at hp
      change _ = (t - b) ^ 2 - rayDiscriminant A B at hp
      have hf : (t - (b - z)) * (t - (b + z)) = 0 := by
        nlinarith only [hp, hzsq]
      rcases mul_eq_zero.mp hf with hf | hf
      · have := sub_eq_zero.mp hf
        linarith
      · exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp hf)
    · intro ht
      have ht' := Set.mem_singleton_iff.mp ht
      subst t
      refine ⟨le_of_lt hright, ?_⟩
      have hp := ray_circle_completed_square A B (b + z)
      change _ = (b + z - b) ^ 2 - rayDiscriminant A B at hp
      nlinarith only [hp, hzsq]
  rw [rayCircle_encard_eq_parameters, heq, Set.encard_singleton]

/-- An outside anchor followed by a nondecreasing squared-distance
polynomial cannot meet the other circle. -/
theorem rayCircle_eq_empty_of_away (A B : Lollipop)
    (hvertex : projectedCenter A B ≤ A.radius)
    (hanchor : B.radius ^ 2 < sqDist (radialPoint A A.radius) B.center) :
    stem A ∩ circle B = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨⟨t, ht, hp⟩, hc⟩
  have hcircle : sqDist (radialPoint A t) B.center = B.radius ^ 2 := by
    change sqDist p B.center = B.radius ^ 2 at hc
    simpa only [hp] using hc
  have h1 := ray_circle_polynomial A B t
  have h0 := ray_circle_polynomial A B A.radius
  have hproduct : 0 ≤ (t - A.radius) *
      (t + A.radius - 2 * projectedCenter A B) :=
    mul_nonneg (sub_nonneg.mpr ht) (by linarith)
  nlinarith only [h1, h0, hcircle, hanchor, hproduct]

theorem stemStem_encard_eq_one (A B : Lollipop)
    (hdet : A.direction.1 * B.direction.2 - A.direction.2 * B.direction.1 ≠ 0)
    (t s : ℝ) (ht : A.radius ≤ t) (hs : B.radius ≤ s)
    (hpoint : radialPoint A t = radialPoint B s) :
    (stem A ∩ stem B).encard = 1 := by
  apply le_antisymm (stemStem_encard_le_one A B hdet)
  apply Set.one_le_encard_iff_nonempty.mpr
  exact ⟨radialPoint A t, ⟨t, ht, rfl⟩, ⟨s, hs, hpoint⟩⟩

end Lollipop.Geometry
