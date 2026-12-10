module

public import Lollipop.GeometryStemObstruction
public import Lollipop.GeometryCircleObstruction
public import Lollipop.Definitions

@[expose] public section

/-!
# Intersections of actual lollipop carriers

All sets below consist of points in the original real plane. In particular,
finiteness is proved before the natural-number cardinalities are used.
The general-position assumptions are equations and inequalities involving
centers, directions, anchors and tangencies; none is a crossing-count bound.
-/

namespace Lollipop.Geometry

def circle (A : Lollipop) : Set Point :=
  {p | sqDist p A.center = A.radius ^ 2}

def stem (A : Lollipop) : Set Point :=
  {p | ∃ t : ℝ, A.radius ≤ t ∧ p = radialPoint A t}

def rayCircleParameters (A B : Lollipop) : Set ℝ :=
  {t | A.radius ≤ t ∧ sqDist (radialPoint A t) B.center = B.radius ^ 2}

/-- Local nondegeneracy conditions for an unordered pair. -/
structure PairGeneralPosition (A B : Lollipop) : Prop where
  centers_ne : A.center ≠ B.center
  dirs_transverse :
    A.direction.1 * B.direction.2 - A.direction.2 * B.direction.1 ≠ 0
  anchor_left : sqDist (radialPoint A A.radius) B.center ≠ B.radius ^ 2
  anchor_right : sqDist (radialPoint B B.radius) A.center ≠ A.radius ^ 2
  rayCircle_left : ∀ t : ℝ, A.radius < t →
    sqDist (radialPoint A t) B.center = B.radius ^ 2 → t ≠ projectedCenter A B
  rayCircle_right : ∀ t : ℝ, B.radius < t →
    sqDist (radialPoint B t) A.center = A.radius ^ 2 → t ≠ projectedCenter B A
  circles_external : sqDist A.center B.center ≠ (A.radius + B.radius) ^ 2

theorem PairGeneralPosition.symm {A B : Lollipop}
    (h : PairGeneralPosition A B) : PairGeneralPosition B A where
  centers_ne := h.centers_ne.symm
  dirs_transverse := by
    intro heq
    apply h.dirs_transverse
    nlinarith only [heq]
  anchor_left := h.anchor_right
  anchor_right := h.anchor_left
  rayCircle_left := h.rayCircle_right
  rayCircle_right := h.rayCircle_left
  circles_external := by
    simpa only [sqDist_comm, add_comm] using h.circles_external

theorem radialPoint_injective (A : Lollipop) : Function.Injective (radialPoint A) := by
  intro t s h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change A.center.1 + t * A.direction.1 =
    A.center.1 + s * A.direction.1 at hx
  change A.center.2 + t * A.direction.2 =
    A.center.2 + s * A.direction.2 at hy
  linear_combination A.direction.1 * hx + A.direction.2 * hy -
    (t - s) * A.direction_unit

theorem rayCircle_eq_image (A B : Lollipop) :
    stem A ∩ circle B = radialPoint A '' rayCircleParameters A B := by
  ext p
  constructor
  · rintro ⟨⟨t, ht, hp⟩, hc⟩
    refine ⟨t, ⟨ht, ?_⟩, hp.symm⟩
    change sqDist p B.center = B.radius ^ 2 at hc
    rw [← hp]
    exact hc
  · rintro ⟨t, ⟨ht, hc⟩, hp⟩
    refine ⟨⟨t, ht, hp.symm⟩, ?_⟩
    change sqDist p B.center = B.radius ^ 2
    rw [← hp]
    exact hc

theorem rayCircle_encard_eq_parameters (A B : Lollipop) :
    (stem A ∩ circle B).encard = (rayCircleParameters A B).encard := by
  rw [rayCircle_eq_image]
  exact (radialPoint_injective A).encard_image _

theorem rayCircle_encard_le_two (A B : Lollipop) :
    (stem A ∩ circle B).encard ≤ 2 :=
  ray_circle_intersection_encard_le_two A B

theorem rayCircle_finite (A B : Lollipop) : (stem A ∩ circle B).Finite :=
  Set.finite_of_encard_le_coe (rayCircle_encard_le_two A B)

theorem rayCircle_ncard_le_two (A B : Lollipop) : (stem A ∩ circle B).ncard ≤ 2 :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp (rayCircle_encard_le_two A B)).2

theorem rayCircleParameters_finite (A B : Lollipop) :
    (rayCircleParameters A B).Finite :=
  Set.finite_of_encard_le_coe (ray_circle_parameters_encard_le_two A B)

theorem rayCircle_ncard_eq_parameters (A B : Lollipop) :
    (stem A ∩ circle B).ncard = (rayCircleParameters A B).ncard := by
  rw [Set.ncard_def, Set.ncard_def, rayCircle_encard_eq_parameters]

/-- The radical-axis dot product, without division by a coordinate. -/
theorem circle_radical_axis (A B : Lollipop) (p : Point)
    (ha : p ∈ circle A) (hb : p ∈ circle B) :
    (B.center.1 - A.center.1) * (p.1 - A.center.1) +
        (B.center.2 - A.center.2) * (p.2 - A.center.2) =
      (sqDist A.center B.center + A.radius ^ 2 - B.radius ^ 2) / 2 := by
  change sqDist p A.center = A.radius ^ 2 at ha
  change sqDist p B.center = B.radius ^ 2 at hb
  dsimp [sqDist] at *
  nlinarith only [ha, hb]

theorem sqDist_pos_of_ne (p q : Point) (h : p ≠ q) : 0 < sqDist p q := by
  dsimp [sqDist]
  by_contra hn
  have hx : p.1 = q.1 := by
    nlinarith only [hn, sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have hy : p.2 = q.2 := by
    nlinarith only [hn, sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  exact h (Prod.ext hx hy)

/-- Distinct centers suffice for the two-point circle-intersection bound.
The proof projects the radical axis onto its perpendicular coordinate. -/
theorem circleCircle_encard_le_two (A B : Lollipop) (hne : A.center ≠ B.center) :
    (circle A ∩ circle B).encard ≤ 2 := by
  let d : ℝ := sqDist A.center B.center
  let k : ℝ := (d + A.radius ^ 2 - B.radius ^ 2) / 2
  let f : Point → ℝ := fun p =>
    (B.center.1 - A.center.1) * (p.2 - A.center.2) -
      (B.center.2 - A.center.2) * (p.1 - A.center.1)
  let roots : Set ℝ := {t | t ^ 2 + 0 * t + (k ^ 2 - d * A.radius ^ 2) = 0}
  have hmap : Set.MapsTo f (circle A ∩ circle B) roots := by
    intro p hp
    have hd := circle_radical_axis A B p hp.1 hp.2
    change _ = k at hd
    have hpa : sqDist p A.center = A.radius ^ 2 := hp.1
    change (f p) ^ 2 + 0 * f p + (k ^ 2 - d * A.radius ^ 2) = 0
    rw [← hd, ← hpa]
    dsimp [f, d, sqDist]
    ring
  have hinj : Set.InjOn f (circle A ∩ circle B) := by
    intro p hp q hq hf
    have hp' := circle_radical_axis A B p hp.1 hp.2
    have hq' := circle_radical_axis A B q hq.1 hq.2
    have hdot :
        (B.center.1 - A.center.1) * (p.1 - q.1) +
          (B.center.2 - A.center.2) * (p.2 - q.2) = 0 := by
      linear_combination hp' - hq'
    dsimp [f] at hf
    have hx : d * (p.1 - q.1) = 0 := by
      dsimp [d, sqDist]
      linear_combination (B.center.1 - A.center.1) * hdot -
        (B.center.2 - A.center.2) * hf
    have hy : d * (p.2 - q.2) = 0 := by
      dsimp [d, sqDist]
      linear_combination (B.center.2 - A.center.2) * hdot +
        (B.center.1 - A.center.1) * hf
    have hd : d ≠ 0 := ne_of_gt (sqDist_pos_of_ne _ _ hne)
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hd))
      (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hd))
  exact (Set.encard_le_encard_of_injOn hmap hinj).trans
    (quadratic_roots_encard_le_two 0 (k ^ 2 - d * A.radius ^ 2))

theorem circleCircle_finite (A B : Lollipop) (hne : A.center ≠ B.center) :
    (circle A ∩ circle B).Finite :=
  Set.finite_of_encard_le_coe (circleCircle_encard_le_two A B hne)

theorem circleCircle_ncard_le_two (A B : Lollipop) (hne : A.center ≠ B.center) :
    (circle A ∩ circle B).ncard ≤ 2 :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp (circleCircle_encard_le_two A B hne)).2

theorem stemStem_encard_le_one (A B : Lollipop)
    (hdet : A.direction.1 * B.direction.2 - A.direction.2 * B.direction.1 ≠ 0) :
    (stem A ∩ stem B).encard ≤ 1 := by
  apply Set.encard_le_one_iff.mpr
  rintro p q ⟨⟨t, ht, hp⟩, ⟨s, hs, hp'⟩⟩
    ⟨⟨t', ht', hq⟩, ⟨s', hs', hq'⟩⟩
  have heq := hp.symm.trans hp'
  have heq' := hq.symm.trans hq'
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  have hx' := congrArg Prod.fst heq'
  have hy' := congrArg Prod.snd heq'
  dsimp [radialPoint] at hx hy hx' hy'
  have heqparam :
      (A.direction.1 * B.direction.2 - A.direction.2 * B.direction.1) * (t - t') = 0 := by
    linear_combination B.direction.2 * hx - B.direction.1 * hy -
      B.direction.2 * hx' + B.direction.1 * hy'
  have htt' : t = t' := sub_eq_zero.mp ((mul_eq_zero.mp heqparam).resolve_left hdet)
  exact hp.trans ((congrArg (radialPoint A) htt').trans hq.symm)

theorem stemStem_finite (A B : Lollipop)
    (hdet : A.direction.1 * B.direction.2 - A.direction.2 * B.direction.1 ≠ 0) :
    (stem A ∩ stem B).Finite :=
  Set.finite_of_encard_le_coe (stemStem_encard_le_one A B hdet)

theorem stemStem_ncard_le_one (A B : Lollipop)
    (hdet : A.direction.1 * B.direction.2 - A.direction.2 * B.direction.1 ≠ 0) :
    (stem A ∩ stem B).ncard ≤ 1 :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp (stemStem_encard_le_one A B hdet)).2

theorem carrier_inter_decomposition (A B : Lollipop) :
    carrier A ∩ carrier B =
      ((circle A ∩ circle B) ∪ (stem A ∩ circle B)) ∪
        ((stem B ∩ circle A) ∪ (stem A ∩ stem B)) := by
  ext p
  simp only [carrier, circle, stem, Set.mem_inter_iff, Set.mem_union]
  tauto

theorem carrier_inter_finite (A B : Lollipop) (h : PairGeneralPosition A B) :
    (carrier A ∩ carrier B).Finite := by
  rw [carrier_inter_decomposition]
  exact ((circleCircle_finite A B h.centers_ne).union (rayCircle_finite A B)).union
    ((rayCircle_finite B A).union (stemStem_finite A B h.dirs_transverse))

theorem carrier_inter_ncard_le_sum (A B : Lollipop) :
    (carrier A ∩ carrier B).ncard ≤
      (circle A ∩ circle B).ncard + (stem A ∩ circle B).ncard +
        (stem B ∩ circle A).ncard + (stem A ∩ stem B).ncard := by
  rw [carrier_inter_decomposition]
  have h := Set.ncard_union_le
    ((circle A ∩ circle B) ∪ (stem A ∩ circle B))
    ((stem B ∩ circle A) ∪ (stem A ∩ stem B))
  have h₁ := Set.ncard_union_le (circle A ∩ circle B) (stem A ∩ circle B)
  have h₂ := Set.ncard_union_le (stem B ∩ circle A) (stem A ∩ stem B)
  omega

/-- Seven is the unrestricted pair bound, for the actual finite set of
intersection points of the two carriers. -/
theorem carrier_inter_encard_le_seven (A B : Lollipop) (h : PairGeneralPosition A B) :
    (carrier A ∩ carrier B).encard ≤ 7 := by
  apply (Set.encard_le_coe_iff_finite_ncard_le (k := 7)).mpr
  refine ⟨carrier_inter_finite A B h, ?_⟩
  have := carrier_inter_ncard_le_sum A B
  have := circleCircle_ncard_le_two A B h.centers_ne
  have := rayCircle_ncard_le_two A B
  have := rayCircle_ncard_le_two B A
  have := stemStem_ncard_le_one A B h.dirs_transverse
  omega

/-- Excluding an anchor hit turns every outward hit into a strict one. -/
theorem rayCircleParameter_strict (A B : Lollipop)
    (hanchor : sqDist (radialPoint A A.radius) B.center ≠ B.radius ^ 2)
    {t : ℝ} (ht : t ∈ rayCircleParameters A B) : A.radius < t := by
  change A.radius ≤ t ∧ sqDist (radialPoint A t) B.center = B.radius ^ 2 at ht
  by_contra hn
  have heq : t = A.radius := le_antisymm (le_of_not_gt hn) ht.1
  apply hanchor
  simpa only [heq] using ht.2

theorem two_rayCircle_hits_separation (A B : Lollipop)
    (hanchor : sqDist (radialPoint A A.radius) B.center ≠ B.radius ^ 2)
    (hcard : 1 < (stem A ∩ circle B).ncard) :
    A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center := by
  rw [rayCircle_ncard_eq_parameters] at hcard
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    (Set.one_lt_ncard (rayCircleParameters_finite A B)).mp hcard
  exact two_outward_hits_force_separation A B x y
    (rayCircleParameter_strict A B hanchor hx)
    (rayCircleParameter_strict A B hanchor hy) hxy hx.2 hy.2

/-- The two-dimensional Gram determinant identity, with opposite center
projections. This is the algebraic replacement for a sight-cone argument. -/
theorem center_projection_gram (A B : Lollipop) :
    (projectedCenter A B) ^ 2 + (projectedCenter B A) ^ 2 +
        2 * planeInner A.direction B.direction * projectedCenter A B * projectedCenter B A +
        sqDist A.center B.center * (planeInner A.direction B.direction) ^ 2 =
      sqDist A.center B.center := by
  simp only [planeInner_apply]
  dsimp [projectedCenter, sqDist]
  linear_combination
    (((A.center.1 - B.center.1) ^ 2 + (A.center.2 - B.center.2) ^ 2) *
        (B.direction.1 ^ 2 + B.direction.2 ^ 2) -
      ((A.center.1 - B.center.1) * B.direction.1 +
        (A.center.2 - B.center.2) * B.direction.2) ^ 2) * A.direction_unit +
    (((A.center.1 - B.center.1) ^ 2 + (A.center.2 - B.center.2) ^ 2) -
      ((B.center.1 - A.center.1) * A.direction.1 +
        (B.center.2 - A.center.2) * A.direction.2) ^ 2) * B.direction_unit

theorem forward_hit_projection_pos (A B : Lollipop)
    (hsep : A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center)
    {t : ℝ} (ht : t ∈ rayCircleParameters A B) : 0 < projectedCenter A B := by
  have htpos : 0 < t := lt_of_lt_of_le A.radius_pos ht.1
  have hpoly := ray_circle_polynomial A B t
  rw [ht.2] at hpoly
  by_contra hn
  have hmul : projectedCenter A B * t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) htpos.le
  nlinarith only [hpoly, hsep, hmul, sq_nonneg t, sq_nonneg A.radius]

theorem forward_hit_projection_sq (A B : Lollipop) {t : ℝ}
    (ht : t ∈ rayCircleParameters A B) :
    sqDist A.center B.center - B.radius ^ 2 ≤ (projectedCenter A B) ^ 2 := by
  have hpoly := ray_circle_polynomial A B t
  rw [ht.2] at hpoly
  nlinarith only [hpoly, sq_nonneg (t - projectedCenter A B)]

/-- Beyond the orthogonality threshold, two forward sightings force an
obtuse pair of stem directions. -/
theorem mutual_hits_force_obtuse (A B : Lollipop)
    (hsep : A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center)
    (ha : (stem A ∩ circle B).Nonempty) (hb : (stem B ∩ circle A).Nonempty) :
    planeInner A.direction B.direction < 0 := by
  rw [rayCircle_eq_image] at ha hb
  obtain ⟨_, ⟨t, ht, rfl⟩⟩ := ha
  obtain ⟨_, ⟨s, hs, rfl⟩⟩ := hb
  have hsep' : B.radius ^ 2 + A.radius ^ 2 < sqDist B.center A.center := by
    simpa only [sqDist_comm, add_comm] using hsep
  have hapos := forward_hit_projection_pos A B hsep ht
  have hbpos := forward_hit_projection_pos B A hsep' hs
  have ha_sq := forward_hit_projection_sq A B ht
  have hb_sq := forward_hit_projection_sq B A hs
  rw [sqDist_comm B.center A.center] at hb_sq
  have hgram := center_projection_gram A B
  by_contra hn
  have hq : 0 ≤ planeInner A.direction B.direction := le_of_not_gt hn
  have hcross : 0 ≤
      2 * planeInner A.direction B.direction * projectedCenter A B * projectedCenter B A := by
    positivity
  have hd : 0 ≤ sqDist A.center B.center := by
    dsimp [sqDist]
    positivity
  have hlast : 0 ≤ sqDist A.center B.center * (planeInner A.direction B.direction) ^ 2 :=
    mul_nonneg hd (sq_nonneg _)
  nlinarith only [hsep, ha_sq, hb_sq, hgram, hcross, hlast]

/-- A close pair has at most two directed stem--circle intersections in
total. If one stem has two, the other cannot hit the opposite circle. -/
theorem close_rayCircle_ncard_sum_le_two (A B : Lollipop)
    (h : PairGeneralPosition A B) (hclose : 0 ≤ planeInner A.direction B.direction) :
    (stem A ∩ circle B).ncard + (stem B ∩ circle A).ncard ≤ 2 := by
  have hboundA := rayCircle_ncard_le_two A B
  have hboundB := rayCircle_ncard_le_two B A
  have hA : 1 < (stem A ∩ circle B).ncard → (stem B ∩ circle A).ncard = 0 := by
    intro htwo
    by_contra hn
    have ha := (Set.ncard_pos (rayCircle_finite A B)).mp (by omega : 0 < (stem A ∩ circle B).ncard)
    have hb := (Set.ncard_pos (rayCircle_finite B A)).mp (Nat.pos_of_ne_zero hn)
    have hneg := mutual_hits_force_obtuse A B
      (two_rayCircle_hits_separation A B h.anchor_left htwo) ha hb
    linarith
  have hB : 1 < (stem B ∩ circle A).ncard → (stem A ∩ circle B).ncard = 0 := by
    intro htwo
    by_contra hn
    have ha := (Set.ncard_pos (rayCircle_finite B A)).mp (by omega : 0 < (stem B ∩ circle A).ncard)
    have hb := (Set.ncard_pos (rayCircle_finite A B)).mp (Nat.pos_of_ne_zero hn)
    have hneg := mutual_hits_force_obtuse B A
      (two_rayCircle_hits_separation B A h.anchor_right htwo) ha hb
    have hclose' : 0 ≤ planeInner B.direction A.direction := by
      simpa only [planeInner_apply, mul_comm] using hclose
    linarith
  omega

theorem close_carrier_inter_encard_le_five (A B : Lollipop)
    (h : PairGeneralPosition A B) (hclose : 0 ≤ planeInner A.direction B.direction) :
    (carrier A ∩ carrier B).encard ≤ 5 := by
  apply (Set.encard_le_coe_iff_finite_ncard_le (k := 5)).mpr
  refine ⟨carrier_inter_finite A B h, ?_⟩
  have := carrier_inter_ncard_le_sum A B
  have := circleCircle_ncard_le_two A B h.centers_ne
  have := close_rayCircle_ncard_sum_le_two A B h hclose
  have := stemStem_ncard_le_one A B h.dirs_transverse
  omega

theorem rayCircle_ncard_le_one_of_near (A B : Lollipop)
    (hanchor : sqDist (radialPoint A A.radius) B.center ≠ B.radius ^ 2)
    (hnear : sqDist A.center B.center ≤ A.radius ^ 2 + B.radius ^ 2) :
    (stem A ∩ circle B).ncard ≤ 1 := by
  by_contra hn
  have hsep := two_rayCircle_hits_separation A B hanchor (lt_of_not_ge hn)
  linarith

/-- A unique transverse outward hit means that the anchor is strictly
inside the other disk. The second quadratic root lies before the anchor. -/
theorem unique_hit_anchor_inside (A B : Lollipop)
    (hanchor : sqDist (radialPoint A A.radius) B.center ≠ B.radius ^ 2)
    (htrans : ∀ t : ℝ, A.radius < t →
      sqDist (radialPoint A t) B.center = B.radius ^ 2 → t ≠ projectedCenter A B)
    (hcard : (stem A ∩ circle B).ncard ≤ 1)
    (hhit : (stem A ∩ circle B).Nonempty) :
    sqDist (radialPoint A A.radius) B.center < B.radius ^ 2 := by
  rw [rayCircle_ncard_eq_parameters] at hcard
  rw [rayCircle_eq_image] at hhit
  obtain ⟨_, ⟨t, ht, rfl⟩⟩ := hhit
  have htstrict := rayCircleParameter_strict A B hanchor ht
  have htne := htrans t htstrict ht.2
  have hpoly := ray_circle_polynomial A B t
  rw [ht.2] at hpoly
  let s : ℝ := 2 * projectedCenter A B - t
  have hsroot : sqDist (radialPoint A s) B.center = B.radius ^ 2 := by
    have hpoly' := ray_circle_polynomial A B s
    dsimp [s] at hpoly'
    nlinarith only [hpoly, hpoly']
  have hslt : s < A.radius := by
    by_contra hn
    have hs : s ∈ rayCircleParameters A B := ⟨le_of_not_gt hn, hsroot⟩
    have heq := (Set.ncard_le_one (rayCircleParameters_finite A B)).mp hcard t ht s hs
    apply htne
    dsimp [s] at heq
    linarith
  have hprod :
      sqDist (radialPoint A A.radius) B.center - B.radius ^ 2 =
        (A.radius - t) * (A.radius - s) := by
    have hrpoly := ray_circle_polynomial A B A.radius
    dsimp [s]
    linear_combination hrpoly - hpoly
  have hneg : (A.radius - t) * (A.radius - s) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr htstrict) (sub_pos.mpr hslt)
  linarith

theorem stemInner_le_one (A B : Lollipop) : planeInner A.direction B.direction ≤ 1 := by
  rw [planeInner_apply]
  nlinarith only [A.direction_unit, B.direction_unit,
    sq_nonneg (A.direction.1 - B.direction.1),
    sq_nonneg (A.direction.2 - B.direction.2)]

/-- At a common outward point, an anchor lying inside the other disk has
a strictly longer remaining stem segment. -/
theorem inside_anchor_gap (A B : Lollipop) {t s : ℝ}
    (ht : A.radius ≤ t) (hs : B.radius ≤ s)
    (heq : radialPoint A t = radialPoint B s)
    (hinside : sqDist (radialPoint A A.radius) B.center < B.radius ^ 2) :
    s - B.radius < t - A.radius := by
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  dsimp [radialPoint] at hx hy
  have hdist : sqDist (radialPoint A A.radius) B.center =
      s ^ 2 + (t - A.radius) ^ 2 -
        2 * s * (t - A.radius) * planeInner A.direction B.direction := by
    rw [planeInner_apply]
    dsimp [sqDist, radialPoint]
    have hcx : A.center.1 + A.radius * A.direction.1 - B.center.1 =
        s * B.direction.1 - (t - A.radius) * A.direction.1 := by linarith
    have hcy : A.center.2 + A.radius * A.direction.2 - B.center.2 =
        s * B.direction.2 - (t - A.radius) * A.direction.2 := by linarith
    rw [hcx, hcy]
    linear_combination (t - A.radius) ^ 2 * A.direction_unit + s ^ 2 * B.direction_unit
  have hnonneg : 0 ≤
      2 * s * (t - A.radius) * (1 - planeInner A.direction B.direction) := by
    have hspos : 0 ≤ s := (B.radius_pos.le).trans hs
    have htpos : 0 ≤ t - A.radius := sub_nonneg.mpr ht
    have hq := stemInner_le_one A B
    positivity
  by_contra hn
  have hgap : t - A.radius ≤ s - B.radius := le_of_not_gt hn
  have hsq : B.radius ^ 2 ≤ (s - (t - A.radius)) ^ 2 := by
    have hleft : 0 ≤ s - (t - A.radius) - B.radius := by linarith
    have hright : 0 ≤ s - (t - A.radius) + B.radius := by
      linarith [B.radius_pos]
    have hprod := mul_nonneg hleft hright
    nlinarith only [hprod]
  nlinarith only [hdist, hinside, hnonneg, hsq]

theorem mutually_inside_stems_disjoint (A B : Lollipop)
    (ha : sqDist (radialPoint A A.radius) B.center < B.radius ^ 2)
    (hb : sqDist (radialPoint B B.radius) A.center < A.radius ^ 2) :
    stem A ∩ stem B = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨⟨t, ht, hp⟩, ⟨s, hs, hp'⟩⟩
  have heq := hp.symm.trans hp'
  have h₁ := inside_anchor_gap A B ht hs heq ha
  have h₂ := inside_anchor_gap B A hs ht heq.symm hb
  linarith

theorem unique_mutual_hits_stems_disjoint (A B : Lollipop)
    (h : PairGeneralPosition A B)
    (hca : (stem A ∩ circle B).ncard ≤ 1)
    (hcb : (stem B ∩ circle A).ncard ≤ 1)
    (ha : (stem A ∩ circle B).Nonempty) (hb : (stem B ∩ circle A).Nonempty) :
    stem A ∩ stem B = ∅ := by
  exact mutually_inside_stems_disjoint A B
    (unique_hit_anchor_inside A B h.anchor_left h.rayCircle_left hca ha)
    (unique_hit_anchor_inside B A h.anchor_right h.rayCircle_right hcb hb)

/-- Any common circle point bounds the distance of the centers by the sum
of the radii. The weighted square proves the needed Cauchy inequality. -/
theorem intersecting_circles_distance_le (A B : Lollipop)
    (hhit : (circle A ∩ circle B).Nonempty) :
    sqDist A.center B.center ≤ (A.radius + B.radius) ^ 2 := by
  obtain ⟨p, hpa, hpb⟩ := hhit
  change sqDist p A.center = A.radius ^ 2 at hpa
  change sqDist p B.center = B.radius ^ 2 at hpb
  let dot : ℝ :=
    (p.1 - A.center.1) * (p.1 - B.center.1) +
      (p.2 - A.center.2) * (p.2 - B.center.2)
  have hweighted :
      (B.radius * (p.1 - A.center.1) + A.radius * (p.1 - B.center.1)) ^ 2 +
        (B.radius * (p.2 - A.center.2) + A.radius * (p.2 - B.center.2)) ^ 2 =
      2 * A.radius * B.radius * (A.radius * B.radius + dot) := by
    dsimp [dot, sqDist] at *
    linear_combination B.radius ^ 2 * hpa + A.radius ^ 2 * hpb
  have hproduct : 0 ≤ 2 * A.radius * B.radius * (A.radius * B.radius + dot) := by
    rw [← hweighted]
    positivity
  have hpositive : 0 < 2 * A.radius * B.radius := by
    have := A.radius_pos
    have := B.radius_pos
    positivity
  have hdot : 0 ≤ A.radius * B.radius + dot :=
    nonneg_of_mul_nonneg_right hproduct hpositive
  dsimp [sqDist] at hpa hpb ⊢
  dsimp [dot] at hdot
  nlinarith only [hpa, hpb, hdot]

theorem nonintriguing_of_separated_intersecting (A B : Lollipop)
    (h : PairGeneralPosition A B) (hhit : (circle A ∩ circle B).Nonempty)
    (hsep : A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center) :
    A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center ∧
      sqDist A.center B.center < (A.radius + B.radius) ^ 2 := by
  refine ⟨hsep, ?_⟩
  have hle := intersecting_circles_distance_le A B hhit
  by_contra hn
  exact h.circles_external (le_antisymm hle (le_of_not_gt hn))

/-- When the circles meet but fail the nonintriguing test, each directed
stem has at most one hit. If both hit, the stems are disjoint. -/
theorem intriguing_crossing_carrier_encard_le_four (A B : Lollipop)
    (h : PairGeneralPosition A B)
    (hintriguing : ¬ (A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center ∧
      sqDist A.center B.center < (A.radius + B.radius) ^ 2))
    (hhit : (circle A ∩ circle B).Nonempty) :
    (carrier A ∩ carrier B).encard ≤ 4 := by
  have hnear : sqDist A.center B.center ≤ A.radius ^ 2 + B.radius ^ 2 := by
    by_contra hn
    exact hintriguing (nonintriguing_of_separated_intersecting A B h hhit (lt_of_not_ge hn))
  have hnear' : sqDist B.center A.center ≤ B.radius ^ 2 + A.radius ^ 2 := by
    simpa only [sqDist_comm, add_comm] using hnear
  have hca := rayCircle_ncard_le_one_of_near A B h.anchor_left hnear
  have hcb := rayCircle_ncard_le_one_of_near B A h.anchor_right hnear'
  have hrr := stemStem_ncard_le_one A B h.dirs_transverse
  have hcc := circleCircle_ncard_le_two A B h.centers_ne
  have hsum := carrier_inter_ncard_le_sum A B
  apply (Set.encard_le_coe_iff_finite_ncard_le (k := 4)).mpr
  refine ⟨carrier_inter_finite A B h, ?_⟩
  by_cases ha : (stem A ∩ circle B).ncard = 0
  · omega
  by_cases hb : (stem B ∩ circle A).ncard = 0
  · omega
  have hdisj := unique_mutual_hits_stems_disjoint A B h hca hcb
    ((Set.ncard_pos (rayCircle_finite A B)).mp (Nat.pos_of_ne_zero ha))
    ((Set.ncard_pos (rayCircle_finite B A)).mp (Nat.pos_of_ne_zero hb))
  have hzero : (stem A ∩ stem B).ncard = 0 := by rw [hdisj]; simp
  omega

theorem intriguing_carrier_inter_encard_le_five (A B : Lollipop)
    (h : PairGeneralPosition A B)
    (hintriguing : ¬ (A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center ∧
      sqDist A.center B.center < (A.radius + B.radius) ^ 2)) :
    (carrier A ∩ carrier B).encard ≤ 5 := by
  by_cases hcc : (circle A ∩ circle B).ncard = 0
  · apply (Set.encard_le_coe_iff_finite_ncard_le (k := 5)).mpr
    refine ⟨carrier_inter_finite A B h, ?_⟩
    have := carrier_inter_ncard_le_sum A B
    have := rayCircle_ncard_le_two A B
    have := rayCircle_ncard_le_two B A
    have := stemStem_ncard_le_one A B h.dirs_transverse
    omega
  · exact (intriguing_crossing_carrier_encard_le_four A B h hintriguing
      ((Set.ncard_pos (circleCircle_finite A B h.centers_ne)).mp
        (Nat.pos_of_ne_zero hcc))).trans (by norm_num)

theorem close_intriguing_carrier_inter_encard_le_four (A B : Lollipop)
    (h : PairGeneralPosition A B) (hclose : 0 ≤ planeInner A.direction B.direction)
    (hintriguing : ¬ (A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center ∧
      sqDist A.center B.center < (A.radius + B.radius) ^ 2)) :
    (carrier A ∩ carrier B).encard ≤ 4 := by
  by_cases hcc : (circle A ∩ circle B).ncard = 0
  · apply (Set.encard_le_coe_iff_finite_ncard_le (k := 4)).mpr
    refine ⟨carrier_inter_finite A B h, ?_⟩
    have := carrier_inter_ncard_le_sum A B
    have := close_rayCircle_ncard_sum_le_two A B h hclose
    have := stemStem_ncard_le_one A B h.dirs_transverse
    omega
  · exact intriguing_crossing_carrier_encard_le_four A B h hintriguing
      ((Set.ncard_pos (circleCircle_finite A B h.centers_ne)).mp
        (Nat.pos_of_ne_zero hcc))

/-- The full geometric pair table, in the indicator form used by the
two-graph theorem. Finiteness is part of the conclusion. -/
theorem carrier_inter_pair_bound {V : Type*} (A : V → Lollipop) (i j : V)
    (h : PairGeneralPosition (A i) (A j)) :
    (carrier (A i) ∩ carrier (A j)).Finite ∧
      ((carrier (A i) ∩ carrier (A j)).ncard : ℤ) ≤
        4 + _root_.Lollipop.pairWeight (stemGraph A) (circleGraph A) i j := by
  classical
  refine ⟨carrier_inter_finite (A i) (A j) h, ?_⟩
  by_cases hD : (stemGraph A).Adj i j
  · by_cases hE : (circleGraph A).Adj i j
    · have hcard := ((Set.encard_le_coe_iff_finite_ncard_le (k := 7)).mp
        (carrier_inter_encard_le_seven (A i) (A j) h)).2
      simp only [_root_.Lollipop.pairWeight, ite_eq_left hD, ite_eq_left hE,
        ite_eq_left (And.intro hD hE)]
      omega
    · have hcard := ((Set.encard_le_coe_iff_finite_ncard_le (k := 5)).mp
        (intriguing_carrier_inter_encard_le_five (A i) (A j) h hE)).2
      simp only [_root_.Lollipop.pairWeight, ite_eq_left hD, ite_eq_right hE,
        ite_eq_right (show ¬ ((stemGraph A).Adj i j ∧ (circleGraph A).Adj i j) from
          fun h' => hE h'.2)]
      omega
  · have hclose : 0 ≤ planeInner (A i).direction (A j).direction := le_of_not_gt hD
    by_cases hE : (circleGraph A).Adj i j
    · have hcard := ((Set.encard_le_coe_iff_finite_ncard_le (k := 5)).mp
        (close_carrier_inter_encard_le_five (A i) (A j) h hclose)).2
      simp only [_root_.Lollipop.pairWeight, ite_eq_right hD, ite_eq_left hE,
        ite_eq_right (show ¬ ((stemGraph A).Adj i j ∧ (circleGraph A).Adj i j) from
          fun h' => hD h'.1)]
      omega
    · have hcard := ((Set.encard_le_coe_iff_finite_ncard_le (k := 4)).mp
        (close_intriguing_carrier_inter_encard_le_four (A i) (A j) h hclose hE)).2
      simp only [_root_.Lollipop.pairWeight, ite_eq_right hD, ite_eq_right hE,
        ite_eq_right (show ¬ ((stemGraph A).Adj i j ∧ (circleGraph A).Adj i j) from
          fun h' => hD h'.1)]
      omega

end Lollipop.Geometry
