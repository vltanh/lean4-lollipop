module

public import Lollipop.GeneratorArithmetic

@[expose] public section

noncomputable section

namespace Lollipop.Geometry.Generator

/-- The coefficient of the center displacement in the foot of the circle intersection chord. -/
def circleProjection (A B : Lollipop) : ℝ :=
  (sqDist A.center B.center + A.radius ^ 2 - B.radius ^ 2) /
    (2 * sqDist A.center B.center)

/-- Squared multiplier of the perpendicular center displacement. -/
def circleRadicand (A B : Lollipop) : ℝ :=
  (A.radius ^ 2 - circleProjection A B ^ 2 * sqDist A.center B.center) /
    sqDist A.center B.center

/-- The foot of the chord plus a signed multiple of its direction. -/
def circlePoint (A B : Lollipop) (z : ℝ) : Point :=
  let dx := B.center.1 - A.center.1
  let dy := B.center.2 - A.center.2
  (A.center.1 + circleProjection A B * dx - z * dy,
    A.center.2 + circleProjection A B * dy + z * dx)

def circlePoints (A B : Lollipop) : List Point :=
  [circlePoint A B (Real.sqrt (circleRadicand A B)),
    circlePoint A B (-Real.sqrt (circleRadicand A B))]

theorem circleRadicand_pos {A B : Lollipop} (h : StrictCircleCrossing A B) :
    0 < circleRadicand A B := by
  have hd : 0 < sqDist A.center B.center := (sq_nonneg _).trans_lt h.1
  unfold circleRadicand circleProjection
  apply div_pos _ hd
  set d := sqDist A.center B.center
  have hd4 : 0 < 4 * d := by positivity
  have hcancel :
      ((d + A.radius ^ 2 - B.radius ^ 2) / (2 * d)) ^ 2 * d =
        (d + A.radius ^ 2 - B.radius ^ 2) ^ 2 / (4 * d) := by
    field_simp [ne_of_gt hd]
    ring
  rw [hcancel, sub_pos, div_lt_iff₀ hd4]
  have hprod := mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)
  nlinarith only [hprod]

theorem circlePoint_mem_inter {A B : Lollipop} (h : StrictCircleCrossing A B) {z : ℝ}
    (hz : z ^ 2 = circleRadicand A B) : circlePoint A B z ∈ circle A ∩ circle B := by
  let d := sqDist A.center B.center
  let k := circleProjection A B
  let dx := B.center.1 - A.center.1
  let dy := B.center.2 - A.center.2
  have hd : 0 < d := (sq_nonneg _).trans_lt h.1
  have hdxy : d = dx ^ 2 + dy ^ 2 := by
    dsimp [d, dx, dy, sqDist]
    ring
  have hk : 2 * d * k = d + A.radius ^ 2 - B.radius ^ 2 := by
    dsimp [k, circleProjection, d] at *
    field_simp [ne_of_gt hd]
  have hz' : z ^ 2 * d = A.radius ^ 2 - k ^ 2 * d :=
    (eq_div_iff (ne_of_gt hd)).mp hz
  have hA : (k ^ 2 + z ^ 2) * d = A.radius ^ 2 := by linarith only [hz']
  have hB : ((k - 1) ^ 2 + z ^ 2) * d = B.radius ^ 2 := by
    linear_combination hA - hk
  constructor
  · change sqDist (circlePoint A B z) A.center = A.radius ^ 2
    calc
      _ = (k ^ 2 + z ^ 2) * d := by
        rw [hdxy]
        dsimp [circlePoint, sqDist, k, dx, dy]
        ring
      _ = _ := hA
  · change sqDist (circlePoint A B z) B.center = B.radius ^ 2
    calc
      _ = ((k - 1) ^ 2 + z ^ 2) * d := by
        rw [hdxy]
        dsimp [circlePoint, sqDist, k, dx, dy]
        ring
      _ = _ := hB

theorem circlePoints_distinct {A B : Lollipop} (h : StrictCircleCrossing A B) :
    circlePoint A B (Real.sqrt (circleRadicand A B)) ≠
      circlePoint A B (-Real.sqrt (circleRadicand A B)) := by
  intro he
  have hp := Real.sqrt_pos.2 (circleRadicand_pos h)
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp [circlePoint] at hx hy
  have hx' : Real.sqrt (circleRadicand A B) * (B.center.2 - A.center.2) = 0 := by
    linarith only [hx]
  have hy' : Real.sqrt (circleRadicand A B) * (B.center.1 - A.center.1) = 0 := by
    linarith only [hy]
  have hy0 := sub_eq_zero.mp ((mul_eq_zero.mp hx').resolve_left (ne_of_gt hp))
  have hx0 := sub_eq_zero.mp ((mul_eq_zero.mp hy').resolve_left (ne_of_gt hp))
  have hd : 0 < sqDist A.center B.center := (sq_nonneg _).trans_lt h.1
  simp [sqDist, hx0, hy0] at hd

theorem mem_circlePoints {A B : Lollipop} (h : StrictCircleCrossing A B) (p : Point) :
    p ∈ circlePoints A B ↔ p ∈ circle A ∩ circle B := by
  let a := circlePoint A B (Real.sqrt (circleRadicand A B))
  let b := circlePoint A B (-Real.sqrt (circleRadicand A B))
  have hz := Real.sq_sqrt (circleRadicand_pos h).le
  have ha : a ∈ circle A ∩ circle B := circlePoint_mem_inter h hz
  have hb : b ∈ circle A ∩ circle B := circlePoint_mem_inter h (by rw [neg_sq, hz])
  have hs : ({a, b} : Set Point) ⊆ circle A ∩ circle B := by
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact ha
    · exact hb
  have hsets : ({a, b} : Set Point) = circle A ∩ circle B := by
    apply ((Set.finite_singleton b).insert a).eq_of_subset_of_encard_le hs
    rw [circleCircle_encard_eq_two A B h.1 h.2, Set.encard_pair (circlePoints_distinct h)]
  change p ∈ [a, b] ↔ _
  rw [← hsets]
  simp

/-- The quadratic roots in the order tested by the generator. -/
def stemCircleRoots (A B : Lollipop) : List ℝ :=
  let d := rayDiscriminant A B
  let b := projectedCenter A B
  if d < 0 then []
  else if d = 0 then [b - Real.sqrt d]
  else [b - Real.sqrt d, b + Real.sqrt d]

def stemCirclePoints (A B : Lollipop) : List Point :=
  ((stemCircleRoots A B).filter fun t => decide (A.radius ≤ t)).map (radialPoint A)

theorem mem_stemCircleRoots (A B : Lollipop) (t : ℝ) :
    t ∈ stemCircleRoots A B ↔ (t - projectedCenter A B) ^ 2 = rayDiscriminant A B := by
  dsimp [stemCircleRoots]
  split_ifs with hdneg hd0
  · simp only [List.not_mem_nil, false_iff]
    intro h
    nlinarith only [h, hdneg, sq_nonneg (t - projectedCenter A B)]
  · simp [hd0, sub_eq_zero]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    have hz := Real.sq_sqrt (le_of_not_gt hdneg)
    constructor
    · rintro (rfl | rfl) <;> nlinarith only [hz]
    · intro ht
      have hf :
          (t - (projectedCenter A B - Real.sqrt (rayDiscriminant A B))) *
            (t - (projectedCenter A B + Real.sqrt (rayDiscriminant A B))) = 0 := by
        nlinarith only [ht, hz]
      exact (mul_eq_zero.mp hf).imp sub_eq_zero.mp sub_eq_zero.mp

theorem mem_stemCirclePoints (A B : Lollipop) (p : Point) :
    p ∈ stemCirclePoints A B ↔ p ∈ stem A ∩ circle B := by
  rw [stemCirclePoints, List.mem_map, rayCircle_eq_image]
  have hparam (t : ℝ) :
      t ∈ List.filter (fun t => decide (A.radius ≤ t)) (stemCircleRoots A B) ↔
        t ∈ rayCircleParameters A B := by
    rw [List.mem_filter, mem_stemCircleRoots]
    simp only [decide_eq_true_eq, rayCircleParameters, Set.mem_ofPred_eq]
    have hpoly := ray_circle_completed_square A B t
    constructor
    · exact fun ⟨ht, hr⟩ => ⟨hr, by linarith only [ht, hpoly]⟩
    · exact fun ⟨hr, ht⟩ => ⟨by linarith only [ht, hpoly], hr⟩
  simp only [hparam, Set.mem_image]

/-- Cramer's rule for the parameter of the first nonparallel stem. -/
theorem stemRayParameter_eq_of_radialPoint_eq {A B : Lollipop} {t s : ℝ}
    (hd : stemDet A B ≠ 0) (hp : radialPoint A t = radialPoint B s) :
    stemRayParameter A B = t := by
  have hx := congrArg Prod.fst hp
  have hy := congrArg Prod.snd hp
  dsimp [radialPoint] at hx hy
  apply (div_eq_iff hd).mpr
  dsimp [stemNumerator, stemDet]
  linear_combination -B.direction.2 * hx + B.direction.1 * hy

def stemPoints (A B : Lollipop) : List Point :=
  if A.radius ≤ stemRayParameter A B ∧ B.radius ≤ stemRayParameter B A then
    [radialPoint A (stemRayParameter A B)]
  else []

theorem mem_stemPoints {A B : Lollipop} (hd : stemDet A B ≠ 0) (p : Point) :
    p ∈ stemPoints A B ↔ p ∈ stem A ∩ stem B := by
  have hd' : stemDet B A ≠ 0 := by
    rw [stemDet_swap]
    exact neg_ne_zero.mpr hd
  unfold stemPoints
  split_ifs with hp
  · rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨⟨_, hp.1, rfl⟩, ⟨_, hp.2, stemRayParameter_common_point A B hd⟩⟩
    · rintro ⟨⟨t, _, hpt⟩, ⟨s, _, hps⟩⟩
      rw [stemRayParameter_eq_of_radialPoint_eq hd (hpt.symm.trans hps)]
      exact hpt
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨⟨t, ht, hpt⟩, ⟨s, hs, hps⟩⟩
    have h := hpt.symm.trans hps
    exact hp ⟨by simpa only [stemRayParameter_eq_of_radialPoint_eq hd h] using ht,
      by simpa only [stemRayParameter_eq_of_radialPoint_eq hd' h.symm] using hs⟩

def pairPoints (A B : Lollipop) : List Point :=
  circlePoints A B ++ stemCirclePoints A B ++ stemCirclePoints B A ++ stemPoints A B

/-- The pair list contains exactly the points of the carrier intersection. -/
theorem mem_pairPoints {A B : Lollipop} (hc : StrictCircleCrossing A B)
    (hd : stemDet A B ≠ 0) (p : Point) :
    p ∈ pairPoints A B ↔ p ∈ carrier A ∩ carrier B := by
  simp only [pairPoints, List.mem_append, mem_circlePoints hc, mem_stemCirclePoints,
    mem_stemPoints hd, Set.mem_inter_iff]
  change _ ↔ (p ∈ circle A ∨ p ∈ stem A) ∧ (p ∈ circle B ∨ p ∈ stem B)
  tauto

private theorem stemCirclePoints_nodup (A B : Lollipop) :
    (stemCirclePoints A B).Nodup := by
  apply List.Nodup.map (radialPoint_injective A)
  apply List.Nodup.filter
  dsimp [stemCircleRoots]
  split_ifs with hdneg hd0
  · exact List.nodup_nil
  · simp
  · have hz := Real.sqrt_pos.2 (lt_of_le_of_ne (le_of_not_gt hdneg) (Ne.symm hd0))
    have hne : projectedCenter A B - Real.sqrt (rayDiscriminant A B) ≠
        projectedCenter A B + Real.sqrt (rayDiscriminant A B) := by
      linarith only [hz]
    simp [hne]

/-- With no anchor on the other carrier, the four component lists have no common points. -/
theorem pairPoints_nodup {A B : Lollipop} (hc : StrictCircleCrossing A B)
    (hd : stemDet A B ≠ 0) (ha : radialPoint A A.radius ∉ carrier B)
    (hb : radialPoint B B.radius ∉ carrier A) :
    (pairPoints A B).Nodup := by
  have avoid (X Y : Lollipop) (havoid : radialPoint X X.radius ∉ carrier Y)
      (p : Point) (hcx : p ∈ circle X) (hsx : p ∈ stem X)
      (hy : p ∈ circle Y ∨ p ∈ stem Y) : False := by
    change p ∈ carrier Y at hy
    rw [circle_stem_point_eq_anchor X p hcx hsx] at hy
    exact havoid hy
  have hcircle : (circlePoints A B).Nodup := by simp [circlePoints, circlePoints_distinct hc]
  have hstem : (stemPoints A B).Nodup := by unfold stemPoints; split_ifs <;> simp
  unfold pairPoints
  repeat' apply List.Nodup.append
  all_goals try first
    | exact stemCirclePoints_nodup _ _
    | exact hcircle
    | exact hstem
  all_goals
    rw [List.disjoint_left]
    intro p
    simp only [List.mem_append, mem_circlePoints hc, mem_stemCirclePoints, mem_stemPoints hd,
      Set.mem_inter_iff]
    have hap := avoid A B ha p
    have hbp := avoid B A hb p
    tauto

/-- The length tested by the generator is the extended cardinality of the pair intersection. -/
theorem pairPoints_length {A B : Lollipop} (hc : StrictCircleCrossing A B)
    (hd : stemDet A B ≠ 0) (ha : radialPoint A A.radius ∉ carrier B)
    (hb : radialPoint B B.radius ∉ carrier A) :
    ((pairPoints A B).length : ℕ∞) = (carrier A ∩ carrier B).encard := by
  classical
  have hset : (↑(pairPoints A B).toFinset : Set Point) = carrier A ∩ carrier B := by
    ext p
    simp only [Finset.mem_coe, List.mem_toFinset, mem_pairPoints hc hd]
  rw [← hset, Set.encard_coe_eq_coe_finsetCard,
    List.toFinset_card_of_nodup (pairPoints_nodup hc hd ha hb)]

theorem tiltedCopy_strictCircleCrossing (A : Lollipop) {s t : ℝ} (hne : s ≠ t) :
    StrictCircleCrossing (tiltedCopy A s) (tiltedCopy A t) := by
  have hd := sqDist_pos_of_ne _ _ (fun h => hne (tiltedCopy_centers_injective A h))
  have hsum := pivotCopy_distance_identity A (tiltDirection A.direction s)
    (tiltDirection A.direction t) (tiltDirection_unit _ A.direction_unit s)
    (tiltDirection_unit _ A.direction_unit t)
  change sqDist (radialPoint (tiltedCopy A s) A.radius) (tiltedCopy A t).center +
    sqDist (tiltedCopy A s).center (tiltedCopy A t).center = A.radius ^ 2 at hsum
  have hnonneg : 0 ≤ sqDist (radialPoint (tiltedCopy A s) A.radius) (tiltedCopy A t).center := by
    unfold sqDist
    positivity
  change (A.radius - A.radius) ^ 2 < _ ∧ _ < (A.radius + A.radius) ^ 2
  exact ⟨by simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using hd,
    by nlinarith only [hsum, hnonneg, A.radius_pos]⟩

/-- Distinct tilts of a seed have nonparallel stem lines. -/
theorem tiltedCopy_stemDet_ne (A : Lollipop) {s t : ℝ} (hne : s ≠ t) :
    stemDet (tiltedCopy A s) (tiltedCopy A t) ≠ 0 := by
  have hs : Real.sqrt (1 + s ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have ht : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  intro hd
  dsimp [stemDet, tiltedCopy, pivotCopy, tiltDirection] at hd
  field_simp [hs, ht] at hd
  have h : t - s = 0 := by
    linear_combination hd - (t - s) * A.direction_unit
  exact hne (sub_eq_zero.mp h).symm

theorem tiltedCopy_anchor_avoids (A : Lollipop) {s t : ℝ} (hne : s ≠ t) :
    radialPoint (tiltedCopy A s) (tiltedCopy A s).radius ∉ carrier (tiltedCopy A t) := by
  apply pivotCopy_anchor_avoids
  exact fun h => hne (tiltDirection_injective _ A.direction_unit h)

/-- The same-cluster pair size check returns four. -/
theorem sameCluster_pairPoints_length (A : Lollipop) {s t : ℝ} (hne : s ≠ t) :
    (pairPoints (tiltedCopy A s) (tiltedCopy A t)).length = 4 := by
  have h := pairPoints_length (tiltedCopy_strictCircleCrossing A hne)
    (tiltedCopy_stemDet_ne A hne) (tiltedCopy_anchor_avoids A hne)
    (tiltedCopy_anchor_avoids A hne.symm)
  rw [tiltedCopy_pair_crossings A s t hne] at h
  exact_mod_cast h

theorem crossCluster_nondegenerate {i j : Fin 4} {A B : Lollipop}
    (h : BasePairCondition i j A B) :
    StrictCircleCrossing A B ∧ stemDet A B ≠ 0 ∧
      radialPoint A A.radius ∉ carrier B ∧ radialPoint B B.radius ∉ carrier A := by
  unfold BasePairCondition at h
  split_ifs at h
  · exact ⟨h.1, h.2.1.det_ne,
      anchor_avoids_of_strict_stems _ _ h.2.1 h.2.2.1.2.1,
      anchor_avoids_of_strict_stems _ _ h.2.1.symm h.2.2.2.2⟩
  · exact ⟨⟨by simpa only [sqDist_comm, ← neg_sub B.radius A.radius, neg_sq] using h.1.1,
        by simpa only [sqDist_comm, add_comm] using h.1.2⟩,
      h.2.1.symm.det_ne, anchor_avoids_of_strict_stems _ _ h.2.1.symm h.2.2.2.2,
      anchor_avoids_of_strict_stems _ _ h.2.1 h.2.2.1.2.1⟩
  · exact ⟨h.1, h.2.1.det_ne,
      anchor_avoids_of_strict_stems _ _ h.2.1 h.2.2.1.2.1,
      anchor_avoids_of_strict_stems _ _ h.2.1.symm h.2.2.2.2.1⟩

/-- The cross-cluster pair size check agrees with the five- or seven-crossing case. -/
theorem crossCluster_pairPoints_length {i j : Fin 4} {A B : Lollipop}
    (h : BasePairCondition i j A B) :
    (pairPoints A B).length =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 5 else 7 := by
  obtain ⟨hc, hd, ha, hb⟩ := crossCluster_nondegenerate h
  have hn := pairPoints_length hc hd ha hb
  rw [h.encard_eq] at hn
  split_ifs at * <;> exact_mod_cast hn

end Lollipop.Geometry.Generator

namespace Lollipop.Generator

open _root_.Lollipop.Geometry
open _root_.Lollipop.Geometry.Generator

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

@[simp] theorem cast_rationalCircleProjection (A B : RationalLollipop) :
    (rationalCircleProjection A B : ℝ) = circleProjection A.realize B.realize := by
  simp [rationalCircleProjection, circleProjection, RationalLollipop.realize]

@[simp] theorem cast_rationalCircleRadicand (A B : RationalLollipop) :
    (rationalCircleRadicand A B : ℝ) = circleRadicand A.realize B.realize := by
  have hfoot : dot (circleFoot A B) (circleFoot A B) =
      rationalCircleProjection A B ^ 2 * squaredCenterDistance A B := by
    dsimp [dot, circleFoot, squaredCenterDistance]
    ring
  simp [rationalCircleRadicand, circleRadicand, RationalLollipop.realize, hfoot]

private theorem realize_circleRecord (A B : RationalLollipop) (sign : ℚ) :
    (circleRecord A B sign).realize =
      circlePoint A.realize B.realize ((sign : ℝ) * Real.sqrt (circleRadicand A.realize B.realize)) := by
  apply Prod.ext
  · simp only [circleRecord, RadicalPoint.realize, circleFoot, Rat.cast_add, Rat.cast_mul,
      Rat.cast_neg, Rat.cast_sub, cast_rationalCircleProjection, cast_rationalCircleRadicand,
      circlePoint, RationalLollipop.realize]
    ring
  · simp only [circleRecord, RadicalPoint.realize, circleFoot, Rat.cast_add, Rat.cast_mul,
      Rat.cast_sub, cast_rationalCircleProjection, cast_rationalCircleRadicand,
      circlePoint, RationalLollipop.realize]
    ring

theorem realize_circleRecords (A B : RationalLollipop) :
    (circleRecords A B).map RadicalPoint.realize = circlePoints A.realize B.realize := by
  simp [circleRecords, circlePoints, realize_circleRecord]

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

private def interpretedParameter (A B : RationalLollipop) (sign : ℚ) : ℝ :=
  projectedCenter A.realize B.realize + (sign : ℝ) * Real.sqrt (rayDiscriminant A.realize B.realize)

private theorem realize_stemCircleRecord (A B : RationalLollipop) (sign : ℚ) :
    (stemCircleRecord A B sign).realize = radialPoint A.realize (interpretedParameter A B sign) := by
  apply Prod.ext <;>
    simp only [stemCircleRecord, RadicalPoint.realize, radialPoint, interpretedParameter,
      Rat.cast_add, Rat.cast_mul, cast_stemProjection, cast_stemDiscriminant,
      RationalLollipop.realize] <;> ring

private theorem map_stemCircleSigns (A B : RationalLollipop) :
    (stemCircleSigns (stemDiscriminant A B)).map (interpretedParameter A B) =
      stemCircleRoots A.realize B.realize := by
  have hneg : rayDiscriminant A.realize B.realize < 0 ↔ stemDiscriminant A B < 0 := by
    rw [← cast_stemDiscriminant]
    norm_cast
  have hzero : rayDiscriminant A.realize B.realize = 0 ↔ stemDiscriminant A B = 0 := by
    rw [← cast_stemDiscriminant]
    norm_cast
  dsimp [stemCircleSigns, stemCircleRoots]
  simp only [hneg, hzero]
  split_ifs <;> simp [interpretedParameter, sub_eq_add_neg]

theorem realize_stemCircleRecords (A B : RationalLollipop) :
    (stemCircleRecords A B).map RadicalPoint.realize = stemCirclePoints A.realize B.realize := by
  have hmap : (RadicalPoint.realize ∘ stemCircleRecord A B) =
      radialPoint A.realize ∘ interpretedParameter A B := by
    funext sign
    exact realize_stemCircleRecord A B sign
  have hneg : rayDiscriminant A.realize B.realize < 0 ↔ stemDiscriminant A B < 0 := by
    rw [← cast_stemDiscriminant]
    norm_cast
  by_cases h : stemDiscriminant A B < 0
  · simp [stemCircleRecords, stemCirclePoints, stemCircleSigns,
      stemCircleRoots, h, hneg.mpr h]
  have hguard :
      (fun sign => decide (0 ≤ radicalSign
        (stemProjection A B - A.radius) sign (stemDiscriminant A B))) =
      ((fun t => decide (A.realize.radius ≤ t)) ∘ interpretedParameter A B) := by
    funext sign
    apply Bool.decide_congr
    rw [radicalSign_eq_sign _ _ _ (le_of_not_gt h), scalarSign_nonneg_iff]
    simp only [Rat.cast_sub, cast_stemProjection, cast_stemDiscriminant, interpretedParameter]
    change 0 ≤ projectedCenter A.realize B.realize - A.realize.radius + _ ↔ _
    constructor <;> intro ht <;> linarith
  rw [stemCircleRecords, stemCirclePoints, List.map_map, hmap, hguard, ← List.map_map,
    ← List.filter_map, map_stemCircleSigns]

def stemRecord (A B : RationalLollipop) : RadicalPoint :=
  ⟨(A.center.1 + A.direction.1 * stemParameter A B,
      A.center.2 + A.direction.2 * stemParameter A B), (0, 0), 0⟩

def stemRecords (A B : RationalLollipop) : List RadicalPoint :=
  if A.radius ≤ stemParameter A B ∧ B.radius ≤ stemParameter B A
  then [stemRecord A B] else []

theorem realize_stemRecords (A B : RationalLollipop) :
    (stemRecords A B).map RadicalPoint.realize = stemPoints A.realize B.realize := by
  have h : A.realize.radius ≤ stemRayParameter A.realize B.realize ∧
      B.realize.radius ≤ stemRayParameter B.realize A.realize ↔
      A.radius ≤ stemParameter A B ∧ B.radius ≤ stemParameter B A := by
    rw [← cast_stemParameter, ← cast_stemParameter]
    change ((A.radius : ℝ) ≤ (stemParameter A B : ℝ) ∧
      (B.radius : ℝ) ≤ (stemParameter B A : ℝ)) ↔ _
    norm_cast
  simp only [stemRecords, stemPoints, h]
  split_ifs
  · simp [stemRecord, RadicalPoint.realize, radialPoint, RationalLollipop.realize, mul_comm]
  · rfl

/-- The rational records appended by the pair intersection routine. -/
def pairRecords (A B : RationalLollipop) : List RadicalPoint :=
  circleRecords A B ++ stemCircleRecords A B ++ stemCircleRecords B A ++ stemRecords A B

/-- Interpreting the exact records gives the verified point list in the same order. -/
theorem realize_pairRecords (A B : RationalLollipop) :
    (pairRecords A B).map RadicalPoint.realize = pairPoints A.realize B.realize := by
  simp only [pairRecords, pairPoints, List.map_append, realize_circleRecords,
    realize_stemCircleRecords, realize_stemRecords]

theorem rationalCircleRadicand_pos {A B : RationalLollipop}
    (hc : StrictCircleCrossing A.realize B.realize) : 0 < rationalCircleRadicand A B := by
  have h := circleRadicand_pos hc
  rw [← cast_rationalCircleRadicand] at h
  exact_mod_cast h

private theorem stemCircleRecord_radicand_nonneg {A B : RationalLollipop}
    {r : RadicalPoint} (h : r ∈ stemCircleRecords A B) :
    0 ≤ r.radicand := by
  unfold stemCircleRecords at h
  obtain ⟨sign, hsign, rfl⟩ := List.mem_map.mp h
  have hs := (List.mem_filter.mp hsign).1
  change 0 ≤ stemDiscriminant A B
  by_contra! hd
  simp [stemCircleSigns, hd] at hs

/-- Every record has a real square root of its radicand. -/
theorem pairRecords_radicand_nonneg {A B : RationalLollipop}
    (hc : StrictCircleCrossing A.realize B.realize) {r : RadicalPoint}
    (h : r ∈ pairRecords A B) : 0 ≤ r.radicand := by
  simp only [pairRecords, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · simp only [circleRecords, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals exact (rationalCircleRadicand_pos hc).le
  · exact stemCircleRecord_radicand_nonneg h
  · exact stemCircleRecord_radicand_nonneg h
  · unfold stemRecords at h
    split_ifs at h
    · obtain rfl := List.mem_singleton.mp h
      exact le_rfl
    · exact False.elim (List.not_mem_nil h)

/-- The cached records represent all and only the points of the intersection. -/
theorem mem_realize_pairRecords {A B : RationalLollipop}
    (hc : StrictCircleCrossing A.realize B.realize)
    (hd : stemDet A.realize B.realize ≠ 0) (p : Point) :
    p ∈ (pairRecords A B).map RadicalPoint.realize ↔
      p ∈ carrier A.realize ∩ carrier B.realize := by
  rw [realize_pairRecords, mem_pairPoints hc hd]

/-- The program counts one record per intersection point when the anchors avoid the other carriers. -/
theorem pairRecords_length {A B : RationalLollipop}
    (hc : StrictCircleCrossing A.realize B.realize) (hd : stemDet A.realize B.realize ≠ 0)
    (ha : radialPoint A.realize A.realize.radius ∉ carrier B.realize)
    (hb : radialPoint B.realize B.realize.radius ∉ carrier A.realize) :
    ((pairRecords A B).length : ℕ∞) = (carrier A.realize ∩ carrier B.realize).encard := by
  have h := pairPoints_length hc hd ha hb
  rwa [← realize_pairRecords, List.length_map] at h

/-- Scanning a cached pair tests for an actual point common to the three carriers. -/
theorem pairRecords_any_contains_iff {A B : RationalLollipop} (C : RationalLollipop)
    (hc : StrictCircleCrossing A.realize B.realize) (hd : stemDet A.realize B.realize ≠ 0) :
    (pairRecords A B).any (contains C) = true ↔
      ∃ p ∈ carrier A.realize ∩ carrier B.realize, p ∈ carrier C.realize := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hC⟩
    refine ⟨r.realize, (mem_realize_pairRecords hc hd _).mp (List.mem_map.mpr ⟨r, hr, rfl⟩), ?_⟩
    exact (contains_eq_true_iff C r (pairRecords_radicand_nonneg hc hr)).mp hC
  · rintro ⟨p, hp, hC⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ((mem_realize_pairRecords hc hd p).mpr hp)
    exact ⟨r, hr, (contains_eq_true_iff C r (pairRecords_radicand_nonneg hc hr)).mpr hC⟩

end Lollipop.Generator
