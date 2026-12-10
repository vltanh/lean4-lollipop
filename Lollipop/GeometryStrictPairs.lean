module

public import Lollipop.GeometryLowerBounds
public import Lollipop.GeometryCrossingAdditivity
public import Lollipop.GeometryParameterTopology

@[expose] public section

noncomputable section

namespace Lollipop.Geometry

def stemDet (A B : Lollipop) : ℝ :=
  A.direction.1 * B.direction.2 - A.direction.2 * B.direction.1

def stemNumerator (A B : Lollipop) : ℝ :=
  (B.center.1 - A.center.1) * B.direction.2 -
    (B.center.2 - A.center.2) * B.direction.1

def stemRayParameter (A B : Lollipop) : ℝ := stemNumerator A B / stemDet A B

def StrictStemCrossing (A B : Lollipop) : Prop :=
  0 < (stemNumerator A B - A.radius * stemDet A B) * stemDet A B ∧
    0 < (stemNumerator B A - B.radius * stemDet B A) * stemDet B A

def StrictCircleCrossing (A B : Lollipop) : Prop :=
  (A.radius - B.radius) ^ 2 < sqDist A.center B.center ∧
    sqDist A.center B.center < (A.radius + B.radius) ^ 2

def RayTwoHitCondition (A B : Lollipop) : Prop :=
  A.radius < projectedCenter A B ∧
    B.radius ^ 2 < sqDist (radialPoint A A.radius) B.center ∧
      0 < rayDiscriminant A B

def RayAwayCondition (A B : Lollipop) : Prop :=
  projectedCenter A B < A.radius ∧
    B.radius ^ 2 < sqDist (radialPoint A A.radius) B.center

/-- Strict polynomial conditions for the seven-crossing pattern. -/
def SevenPairCondition (A B : Lollipop) : Prop :=
  StrictCircleCrossing A B ∧ StrictStemCrossing A B ∧
    RayTwoHitCondition A B ∧ RayTwoHitCondition B A

/-- Strict polynomial conditions for the asymmetric five-crossing pattern. -/
def FivePairCondition (A B : Lollipop) : Prop :=
  StrictCircleCrossing A B ∧ StrictStemCrossing A B ∧
    RayTwoHitCondition A B ∧ RayAwayCondition B A

theorem stemDet_swap (A B : Lollipop) : stemDet B A = -stemDet A B := by
  dsimp [stemDet]
  ring

theorem StrictStemCrossing.symm {A B : Lollipop}
    (h : StrictStemCrossing A B) : StrictStemCrossing B A := ⟨h.2, h.1⟩

theorem StrictStemCrossing.det_ne {A B : Lollipop}
    (h : StrictStemCrossing A B) : stemDet A B ≠ 0 := by
  intro heq
  have hpos := h.1
  simp only [heq, mul_zero, sub_zero, lt_self_iff_false] at hpos

theorem StrictStemCrossing.parameter_gt {A B : Lollipop}
    (h : StrictStemCrossing A B) : A.radius < stemRayParameter A B := by
  unfold stemRayParameter
  rcases mul_pos_iff.mp h.1 with ⟨hnum, hdet⟩ | ⟨hnum, hdet⟩
  · exact (lt_div_iff₀ hdet).2 (by linarith)
  · exact (lt_div_iff_of_neg hdet).2 (by linarith)

theorem stemRayParameter_common_point (A B : Lollipop) (hd : stemDet A B ≠ 0) :
    radialPoint A (stemRayParameter A B) = radialPoint B (stemRayParameter B A) := by
  have hd' : stemDet B A ≠ 0 := by
    rw [stemDet_swap A B]
    exact neg_ne_zero.mpr hd
  apply Prod.ext
  all_goals
    dsimp [radialPoint, stemRayParameter]
    field_simp [hd, hd']
    dsimp [stemNumerator, stemDet]
    ring

theorem StrictStemCrossing.encard_eq_one {A B : Lollipop}
    (h : StrictStemCrossing A B) : (stem A ∩ stem B).encard = 1 :=
  stemStem_encard_eq_one A B h.det_ne (stemRayParameter A B) (stemRayParameter B A)
    h.parameter_gt.le h.symm.parameter_gt.le (stemRayParameter_common_point A B h.det_ne)

theorem anchor_avoids_of_strict_stems (A B : Lollipop)
    (hs : StrictStemCrossing A B)
    (hc : B.radius ^ 2 < sqDist (radialPoint A A.radius) B.center) :
    radialPoint A A.radius ∉ carrier B := by
  rintro (hp | ⟨s, _, hp⟩)
  · exact ne_of_gt hc hp
  · have hx := congrArg Prod.fst hp
    have hy := congrArg Prod.snd hp
    dsimp [radialPoint] at hx hy
    have hn : stemNumerator A B = A.radius * stemDet A B := by
      dsimp [stemNumerator, stemDet]
      linear_combination -B.direction.2 * hx + B.direction.1 * hy
    have hpos := hs.1
    rw [hn, sub_self, zero_mul] at hpos
    exact (lt_irrefl 0) hpos

theorem SevenPairCondition.encard_eq_seven {A B : Lollipop}
    (h : SevenPairCondition A B) : (carrier A ∩ carrier B).encard = 7 := by
  rcases h with ⟨hc, hs, ha, hb⟩
  rw [carrier_intersection_encard_eq_sum A B
    (anchor_avoids_of_strict_stems A B hs ha.2.1)
    (anchor_avoids_of_strict_stems B A hs.symm hb.2.1),
    circleCircle_encard_eq_two A B hc.1 hc.2,
    Set.inter_comm (circle A) (stem B),
    rayCircle_encard_eq_two A B ha.1 ha.2.1 ha.2.2,
    rayCircle_encard_eq_two B A hb.1 hb.2.1 hb.2.2,
    hs.encard_eq_one]
  norm_num

theorem FivePairCondition.encard_eq_five {A B : Lollipop}
    (h : FivePairCondition A B) : (carrier A ∩ carrier B).encard = 5 := by
  rcases h with ⟨hc, hs, ha, hb⟩
  rw [carrier_intersection_encard_eq_sum A B
    (anchor_avoids_of_strict_stems A B hs ha.2.1)
    (anchor_avoids_of_strict_stems B A hs.symm hb.2),
    circleCircle_encard_eq_two A B hc.1 hc.2,
    Set.inter_comm (circle A) (stem B),
    rayCircle_encard_eq_two A B ha.1 ha.2.1 ha.2.2,
    rayCircle_eq_empty_of_away B A hb.1.le hb.2,
    Set.encard_empty, hs.encard_eq_one]
  norm_num

theorem isOpen_sevenPairCondition :
    IsOpen {p : Lollipop × Lollipop | SevenPairCondition p.1 p.2} := by
  unfold SevenPairCondition StrictCircleCrossing StrictStemCrossing
    RayTwoHitCondition
  simp only [Set.ofPred_and]
  repeat' apply IsOpen.inter
  all_goals
    apply isOpen_lt
    all_goals
      try dsimp [sqDist, projectedCenter, radialPoint, rayDiscriminant,
        stemNumerator, stemDet]
      fun_prop

theorem isOpen_fivePairCondition :
    IsOpen {p : Lollipop × Lollipop | FivePairCondition p.1 p.2} := by
  unfold FivePairCondition StrictCircleCrossing StrictStemCrossing
    RayTwoHitCondition RayAwayCondition
  simp only [Set.ofPred_and]
  repeat' apply IsOpen.inter
  all_goals
    apply isOpen_lt
    all_goals
      try dsimp [sqDist, projectedCenter, radialPoint, rayDiscriminant,
        stemNumerator, stemDet]
      fun_prop

end Lollipop.Geometry
