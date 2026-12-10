module

public import Lollipop.GeometryLowerBounds
public import Lollipop.GeometryCrossingAdditivity
public import Lollipop.GeometryParameterTopology

@[expose] public section

noncomputable section

/-!
# Arbitrarily many nearby copies with four pair intersections

A useful cloning motion fixes a point halfway from the circle center to its
anchor. Rotating about that point keeps every new anchor inside every other
circle. Consequently each distinct pair has two circle intersections and
one crossing in each ray--circle direction; its two outward stems are
disjoint. This supplies an explicit simultaneous cluster construction.
-/

namespace Lollipop.Geometry

def clonePivot (A : Lollipop) : Point :=
  (A.center.1 + A.radius / 2 * A.direction.1,
    A.center.2 + A.radius / 2 * A.direction.2)

def pivotCopy (A : Lollipop) (v : Point) (hv : v.1 ^ 2 + v.2 ^ 2 = 1) : Lollipop where
  center := ( (clonePivot A).1 - A.radius / 2 * v.1,
    (clonePivot A).2 - A.radius / 2 * v.2 )
  radius := A.radius
  direction := v
  radius_pos := A.radius_pos
  direction_unit := hv

theorem pivotCopy_original (A : Lollipop) :
    pivotCopy A A.direction A.direction_unit = A := by
  cases A
  simp [pivotCopy, clonePivot]

theorem pivotCopy_centers_ne (A : Lollipop) (v w : Point)
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) (hw : w.1 ^ 2 + w.2 ^ 2 = 1)
    (hne : v ≠ w) : (pivotCopy A v hv).center ≠ (pivotCopy A w hw).center := by
  intro heq
  apply hne
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  dsimp [pivotCopy] at hx hy
  apply Prod.ext
  · nlinarith only [hx, A.radius_pos]
  · nlinarith only [hy, A.radius_pos]

/-- The squared anchor distance and squared center distance add to the
common squared radius. -/
theorem pivotCopy_distance_identity (A : Lollipop) (v w : Point)
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) :
    sqDist (radialPoint (pivotCopy A v hv) A.radius) (pivotCopy A w hw).center +
      sqDist (pivotCopy A v hv).center (pivotCopy A w hw).center = A.radius ^ 2 := by
  dsimp [sqDist, radialPoint, pivotCopy]
  linear_combination A.radius ^ 2 / 2 * hv + A.radius ^ 2 / 2 * hw

theorem pivotCopy_anchor_inside (A : Lollipop) (v w : Point)
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) (hw : w.1 ^ 2 + w.2 ^ 2 = 1)
    (hne : v ≠ w) :
    sqDist (radialPoint (pivotCopy A v hv) A.radius) (pivotCopy A w hw).center <
      A.radius ^ 2 := by
  have hd := sqDist_pos_of_ne _ _ (pivotCopy_centers_ne A v w hv hw hne)
  have heq := pivotCopy_distance_identity A v w hv hw
  linarith

theorem pivotCopy_circleCircle_two (A : Lollipop) (v w : Point)
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) (hw : w.1 ^ 2 + w.2 ^ 2 = 1)
    (hne : v ≠ w) :
    (circle (pivotCopy A v hv) ∩ circle (pivotCopy A w hw)).encard = 2 := by
  have hd := sqDist_pos_of_ne _ _ (pivotCopy_centers_ne A v w hv hw hne)
  have heq := pivotCopy_distance_identity A v w hv hw
  have hnonneg : 0 ≤
      sqDist (radialPoint (pivotCopy A v hv) A.radius) (pivotCopy A w hw).center := by
    dsimp [sqDist]
    positivity
  apply circleCircle_encard_eq_two
  · change (A.radius - A.radius) ^ 2 < _
    simpa using hd
  · change _ < (A.radius + A.radius) ^ 2
    nlinarith only [heq, hnonneg, A.radius_pos]

theorem pivotCopy_stems_disjoint (A : Lollipop) (v w : Point)
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) (hw : w.1 ^ 2 + w.2 ^ 2 = 1)
    (hne : v ≠ w) : stem (pivotCopy A v hv) ∩ stem (pivotCopy A w hw) = ∅ :=
  mutually_inside_stems_disjoint _ _ (pivotCopy_anchor_inside A v w hv hw hne)
    (pivotCopy_anchor_inside A w v hw hv hne.symm)

theorem pivotCopy_anchor_avoids (A : Lollipop) (v w : Point)
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) (hw : w.1 ^ 2 + w.2 ^ 2 = 1)
    (hne : v ≠ w) :
    radialPoint (pivotCopy A v hv) A.radius ∉ carrier (pivotCopy A w hw) := by
  intro hp
  rcases hp with hp | hp
  · have hlt := pivotCopy_anchor_inside A v w hv hw hne
    exact ne_of_lt hlt hp
  · have hs : radialPoint (pivotCopy A v hv) A.radius ∈
        stem (pivotCopy A v hv) ∩ stem (pivotCopy A w hw) :=
      ⟨⟨A.radius, le_rfl, rfl⟩, hp⟩
    rw [pivotCopy_stems_disjoint A v w hv hw hne] at hs
    exact hs

/-- Every pair of distinct copies in a pivot cluster has exactly four
intersections as points of the real plane. -/
theorem pivotCopy_pair_crossings (A : Lollipop) (v w : Point)
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) (hw : w.1 ^ 2 + w.2 ^ 2 = 1)
    (hne : v ≠ w) :
    (carrier (pivotCopy A v hv) ∩ carrier (pivotCopy A w hw)).encard = 4 := by
  rw [carrier_intersection_encard_eq_sum _ _
    (pivotCopy_anchor_avoids A v w hv hw hne)
    (pivotCopy_anchor_avoids A w v hw hv hne.symm)]
  rw [pivotCopy_circleCircle_two A v w hv hw hne,
    Set.inter_comm (circle (pivotCopy A v hv)) (stem (pivotCopy A w hw)),
    rayCircle_encard_eq_one_of_anchor_inside _ _
      (pivotCopy_anchor_inside A w v hw hv hne.symm),
    rayCircle_encard_eq_one_of_anchor_inside _ _
      (pivotCopy_anchor_inside A v w hv hw hne),
    pivotCopy_stems_disjoint A v w hv hw hne, Set.encard_empty]
  norm_num

def tiltDirection (v : Point) (t : ℝ) : Point :=
  ((v.1 - t * v.2) / Real.sqrt (1 + t ^ 2),
    (v.2 + t * v.1) / Real.sqrt (1 + t ^ 2))

theorem tiltDirection_unit (v : Point) (hv : v.1 ^ 2 + v.2 ^ 2 = 1) (t : ℝ) :
    (tiltDirection v t).1 ^ 2 + (tiltDirection v t).2 ^ 2 = 1 := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  have hsquare := Real.sq_sqrt hpos.le
  dsimp [tiltDirection]
  field_simp [hsqrt]
  linear_combination (1 + t ^ 2) * hv - hsquare

theorem tiltDirection_dot (v : Point) (hv : v.1 ^ 2 + v.2 ^ 2 = 1) (t : ℝ) :
    v.1 * (tiltDirection v t).1 + v.2 * (tiltDirection v t).2 =
      1 / Real.sqrt (1 + t ^ 2) := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  dsimp [tiltDirection]
  field_simp [hsqrt]
  nlinarith only [hv]

theorem tiltDirection_cross (v : Point) (hv : v.1 ^ 2 + v.2 ^ 2 = 1) (t : ℝ) :
    v.1 * (tiltDirection v t).2 - v.2 * (tiltDirection v t).1 =
      t / Real.sqrt (1 + t ^ 2) := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  dsimp [tiltDirection]
  field_simp [hsqrt]
  linear_combination t * hv

theorem tiltDirection_injective (v : Point) (hv : v.1 ^ 2 + v.2 ^ 2 = 1) :
    Function.Injective (tiltDirection v) := by
  intro s t hst
  have hdot := tiltDirection_dot v hv s
  have hdot' := tiltDirection_dot v hv t
  rw [hst] at hdot
  have hsqrt : Real.sqrt (1 + s ^ 2) = Real.sqrt (1 + t ^ 2) := by
    apply inv_injective
    simpa only [one_div] using hdot.symm.trans hdot'
  have hcross := tiltDirection_cross v hv s
  have hcross' := tiltDirection_cross v hv t
  rw [hst, hsqrt] at hcross
  have ht : Real.sqrt (1 + t ^ 2) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.2
    positivity
  exact (div_left_inj₀ ht).mp (hcross.symm.trans hcross')

def tiltedCopy (A : Lollipop) (t : ℝ) : Lollipop :=
  pivotCopy A (tiltDirection A.direction t) (tiltDirection_unit A.direction A.direction_unit t)

theorem tiltedCopy_zero (A : Lollipop) : tiltedCopy A 0 = A := by
  have hv : tiltDirection A.direction 0 = A.direction := by
    simp [tiltDirection]
  unfold tiltedCopy
  simp only [hv]
  exact pivotCopy_original A

theorem tiltedCopy_pair_crossings (A : Lollipop) (s t : ℝ) (hne : s ≠ t) :
    (carrier (tiltedCopy A s) ∩ carrier (tiltedCopy A t)).encard = 4 := by
  apply pivotCopy_pair_crossings
  exact fun h => hne (tiltDirection_injective A.direction A.direction_unit h)

@[fun_prop]
theorem continuous_tiltDirection (v : Point) : Continuous (tiltDirection v) := by
  have hden (t : ℝ) : Real.sqrt (1 + t ^ 2) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.2
    positivity
  unfold tiltDirection
  fun_prop

@[fun_prop]
theorem continuous_tiltedCopy (A : Lollipop) : Continuous (tiltedCopy A) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun t : ℝ =>
    ((tiltedCopy A t).center, (tiltedCopy A t).radius, (tiltedCopy A t).direction))
  dsimp [tiltedCopy, pivotCopy]
  fun_prop

theorem tiltedCopy_centers_injective (A : Lollipop) :
    Function.Injective (fun t : ℝ => (tiltedCopy A t).center) := by
  intro s t hst
  apply tiltDirection_injective A.direction A.direction_unit
  by_contra hne
  exact pivotCopy_centers_ne A _ _ _ _ hne hst

def pivotCircle (A : Lollipop) : Lollipop where
  center := clonePivot A
  radius := A.radius / 2
  direction := A.direction
  radius_pos := by linarith [A.radius_pos]
  direction_unit := A.direction_unit

def circleAtPoint (A : Lollipop) (p : Point) : Lollipop where
  center := p
  radius := A.radius
  direction := A.direction
  radius_pos := A.radius_pos
  direction_unit := A.direction_unit

theorem tiltedCopy_center_on_pivot_circle (A : Lollipop) (t : ℝ) :
    (tiltedCopy A t).center ∈ circle (pivotCircle A) := by
  have hv := tiltDirection_unit A.direction A.direction_unit t
  change sqDist (tiltedCopy A t).center (clonePivot A) = (A.radius / 2) ^ 2
  dsimp [sqDist, tiltedCopy, pivotCopy]
  linear_combination A.radius ^ 2 / 4 * hv

/-- Only finitely many members of a pivot family can have their circle
through a prescribed point. This turns triple-crossing avoidance into a
finite exclusion, rather than a genericity assumption. -/
theorem finite_circle_hit_parameters (A : Lollipop) (p : Point) :
    {t : ℝ | p ∈ circle (tiltedCopy A t)}.Finite := by
  by_cases hp : p = clonePivot A
  · have hempty : {t : ℝ | p ∈ circle (tiltedCopy A t)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hcenter := tiltedCopy_center_on_pivot_circle A t
      change sqDist (tiltedCopy A t).center (clonePivot A) = (A.radius / 2) ^ 2 at hcenter
      change sqDist p (tiltedCopy A t).center = A.radius ^ 2 at ht
      rw [hp, sqDist_comm] at ht
      nlinarith only [hcenter, ht, A.radius_pos]
    rw [hempty]
    exact Set.finite_empty
  · have hfinite : (circle (pivotCircle A) ∩ circle (circleAtPoint A p)).Finite :=
      circleCircle_finite _ _ (by exact Ne.symm hp)
    have hmap : Set.MapsTo (fun t : ℝ => (tiltedCopy A t).center)
        {t : ℝ | p ∈ circle (tiltedCopy A t)}
        (circle (pivotCircle A) ∩ circle (circleAtPoint A p)) := by
      intro t ht
      refine ⟨tiltedCopy_center_on_pivot_circle A t, ?_⟩
      change sqDist (tiltedCopy A t).center p = A.radius ^ 2
      change sqDist p (tiltedCopy A t).center = A.radius ^ 2 at ht
      simpa only [sqDist_comm] using ht
    exact hfinite.of_injOn hmap (tiltedCopy_centers_injective A).injOn

theorem finite_stem_hit_parameters (A : Lollipop) (p : Point) :
    {t : ℝ | p ∈ stem (tiltedCopy A t)}.Finite := by
  apply Set.finite_of_encard_le_coe (k := 1)
  apply Set.encard_le_one_iff.mpr
  intro s t hs ht
  by_contra hne
  have hdisj := pivotCopy_stems_disjoint A
    (tiltDirection A.direction s) (tiltDirection A.direction t)
    (tiltDirection_unit A.direction A.direction_unit s)
    (tiltDirection_unit A.direction A.direction_unit t)
    (fun h => hne (tiltDirection_injective A.direction A.direction_unit h))
  have hm : p ∈ stem (tiltedCopy A s) ∩ stem (tiltedCopy A t) := ⟨hs, ht⟩
  rw [show stem (tiltedCopy A s) ∩ stem (tiltedCopy A t) = ∅ from hdisj] at hm
  exact hm

theorem finite_carrier_hit_parameters (A : Lollipop) (p : Point) :
    {t : ℝ | p ∈ carrier (tiltedCopy A t)}.Finite :=
  (finite_circle_hit_parameters A p).union (finite_stem_hit_parameters A p)

/-- Any nonempty open parameter interval contains a copy avoiding any
prescribed finite collection of points and any finite collection of old
parameter values. In particular, existing pair crossings can all be avoided. -/
theorem exists_tiltedCopy_avoiding_finite (A : Lollipop) (S : Set Point)
    (hS : S.Finite) (T : Set ℝ) (hT : T.Finite) (a b : ℝ) (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, t ∉ T ∧ ∀ p ∈ S, p ∉ carrier (tiltedCopy A t) := by
  let bad : Set ℝ := ⋃ p ∈ S, {t | p ∈ carrier (tiltedCopy A t)}
  have hbad : bad.Finite := hS.biUnion (fun p _ => finite_carrier_hit_parameters A p)
  obtain ⟨t, ht, havoid⟩ := (Set.Ioo_infinite hab).exists_notMem_finite (hT.union hbad)
  refine ⟨t, ht, fun h => havoid (Or.inl h), ?_⟩
  intro p hp hc
  apply havoid
  exact Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, hc⟩⟩)

def antipode (A : Lollipop) : Point := radialPoint A (-A.radius)

def antipodeCircle (A : Lollipop) : Lollipop where
  center := clonePivot A
  radius := 3 * A.radius / 2
  direction := A.direction
  radius_pos := by linarith [A.radius_pos]
  direction_unit := A.direction_unit

theorem tiltedCopy_antipode_injective (A : Lollipop) :
    Function.Injective (fun t : ℝ => antipode (tiltedCopy A t)) := by
  intro s t hst
  apply tiltDirection_injective A.direction A.direction_unit
  have hx := congrArg Prod.fst hst
  have hy := congrArg Prod.snd hst
  dsimp [antipode, radialPoint, tiltedCopy, pivotCopy] at hx hy
  apply Prod.ext
  · nlinarith only [hx, A.radius_pos]
  · nlinarith only [hy, A.radius_pos]

theorem tiltedCopy_antipode_on_circle (A : Lollipop) (t : ℝ) :
    antipode (tiltedCopy A t) ∈ circle (antipodeCircle A) := by
  have hv := tiltDirection_unit A.direction A.direction_unit t
  change sqDist (antipode (tiltedCopy A t)) (clonePivot A) = (3 * A.radius / 2) ^ 2
  dsimp [sqDist, antipode, radialPoint, tiltedCopy, pivotCopy]
  linear_combination 9 * A.radius ^ 2 / 4 * hv

theorem circleCircle_finite_of_radius_ne (A B : Lollipop) (hr : A.radius ≠ B.radius) :
    (circle A ∩ circle B).Finite := by
  by_cases hc : A.center = B.center
  · have hempty : circle A ∩ circle B = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro p ⟨ha, hb⟩
      change sqDist p A.center = A.radius ^ 2 at ha
      change sqDist p B.center = B.radius ^ 2 at hb
      rw [hc] at ha
      apply hr
      nlinarith only [ha, hb, A.radius_pos, B.radius_pos]
    rw [hempty]
    exact Set.finite_empty
  · exact circleCircle_finite A B hc

/-- The moving antipode also has only finitely many forbidden parameters
against a fixed carrier. The radius hypothesis rules out coincidence of
its circular trajectory with the fixed circle. -/
theorem finite_antipode_hit_parameters (A B : Lollipop)
    (hr : 3 * A.radius / 2 ≠ B.radius) :
    {t : ℝ | antipode (tiltedCopy A t) ∈ carrier B}.Finite := by
  have hcircle : {t : ℝ | antipode (tiltedCopy A t) ∈ circle B}.Finite := by
    have hf := circleCircle_finite_of_radius_ne (antipodeCircle A) B hr
    apply hf.of_injOn (f := fun t : ℝ => antipode (tiltedCopy A t))
    · intro t ht
      exact ⟨tiltedCopy_antipode_on_circle A t, ht⟩
    · exact (tiltedCopy_antipode_injective A).injOn
  have hstem : {t : ℝ | antipode (tiltedCopy A t) ∈ stem B}.Finite := by
    have hf := rayCircle_finite B (antipodeCircle A)
    apply hf.of_injOn (f := fun t : ℝ => antipode (tiltedCopy A t))
    · intro t ht
      exact ⟨ht, tiltedCopy_antipode_on_circle A t⟩
    · exact (tiltedCopy_antipode_injective A).injOn
  exact hcircle.union hstem

end Lollipop.Geometry
