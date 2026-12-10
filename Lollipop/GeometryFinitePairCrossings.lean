module

public import Lollipop.GeometryPairCrossings
public import Lollipop.GeometryClosedCircleObstruction

@[expose] public section

/-!
# Pair bounds with arbitrary finite intersections

Counting the open stem avoids counting its anchor twice: the anchor already
belongs to the circle. The resulting bounds allow circle tangencies,
stem tangencies, anchor coincidences, and parallel stems. The only hypothesis
is finiteness of the actual intersection of the two carriers.
-/

namespace Lollipop.Geometry

def openStem (A : Lollipop) : Set Point :=
  {p | ∃ t : ℝ, A.radius < t ∧ p = radialPoint A t}

def openRayCircleParameters (A B : Lollipop) : Set ℝ :=
  {t | A.radius < t ∧ sqDist (radialPoint A t) B.center = B.radius ^ 2}

theorem radial_sqDist_self (A : Lollipop) (t : ℝ) :
    sqDist (radialPoint A t) A.center = t ^ 2 := by
  dsimp [sqDist, radialPoint]
  linear_combination t ^ 2 * A.direction_unit

theorem openStem_subset_stem (A : Lollipop) : openStem A ⊆ stem A := by
  rintro p ⟨t, ht, hp⟩
  exact ⟨t, ht.le, hp⟩

theorem carrier_eq_circle_union_openStem (A : Lollipop) :
    carrier A = circle A ∪ openStem A := by
  ext p
  constructor
  · rintro (hp | ⟨t, ht, hp⟩)
    · exact Or.inl hp
    · by_cases heq : t = A.radius
      · left
        change sqDist p A.center = A.radius ^ 2
        rw [hp, heq, radial_sqDist_self]
      · right
        refine ⟨t, ?_, hp⟩
        exact lt_of_le_of_ne ht (Ne.symm heq)
  · rintro (hp | hp)
    · exact Or.inl hp
    · exact Or.inr (openStem_subset_stem A hp)

/-- An injective rational parametrization witnesses infinitely many points
on every positive-radius circle. -/
theorem circle_infinite (A : Lollipop) : (circle A).Infinite := by
  let f : ℝ → Point := fun t =>
    (A.center.1 + A.radius * (1 - t ^ 2) / (1 + t ^ 2),
      A.center.2 + A.radius * (2 * t) / (1 + t ^ 2))
  let g : Point → ℝ := fun p =>
    (p.2 - A.center.2) / (A.radius + (p.1 - A.center.1))
  have hden (t : ℝ) : (1 : ℝ) + t ^ 2 ≠ 0 := by nlinarith only [sq_nonneg t]
  have hleft (t : ℝ) : g (f t) = t := by
    have hden' : A.radius + ((f t).1 - A.center.1) =
        2 * A.radius / (1 + t ^ 2) := by
      dsimp [f]
      field_simp [hden t]
      ring
    change ((f t).2 - A.center.2) / (A.radius + ((f t).1 - A.center.1)) = t
    rw [hden']
    dsimp [f]
    field_simp [hden t, ne_of_gt A.radius_pos]
    ring
  have hinj : Function.Injective f := by
    intro t s h
    have hg := congrArg g h
    simpa only [hleft] using hg
  apply (Set.infinite_range_of_injective hinj).mono
  rintro p ⟨t, rfl⟩
  change sqDist (f t) A.center = A.radius ^ 2
  dsimp [f, sqDist]
  field_simp [hden t]
  ring

theorem finite_circleCircle_encard_le_two (A B : Lollipop)
    (hfinite : (circle A ∩ circle B).Finite) :
    (circle A ∩ circle B).encard ≤ 2 := by
  by_cases hc : A.center = B.center
  · by_cases hr : A.radius = B.radius
    · have heq : circle A = circle B := by
        ext p
        simp only [circle, hc, hr]
      have hfin : (circle A).Finite := by
        simpa only [← heq, Set.inter_self] using hfinite
      exact False.elim (circle_infinite A hfin)
    · have hempty : circle A ∩ circle B = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro p ⟨ha, hb⟩
        change sqDist p A.center = A.radius ^ 2 at ha
        change sqDist p B.center = B.radius ^ 2 at hb
        rw [hc] at ha
        apply hr
        exact (sq_eq_sq₀ A.radius_pos.le B.radius_pos.le).mp (ha.symm.trans hb)
      simp only [hempty, Set.encard_empty, zero_le]
  · exact circleCircle_encard_le_two A B hc

theorem convex_stem (A : Lollipop) : Convex ℝ (stem A) := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨t, ht, rfl⟩
  rcases hq with ⟨s, hs, rfl⟩
  refine ⟨a * t + b * s, ?_, ?_⟩
  · have hcombo := (convex_Ici A.radius : Convex ℝ (Set.Ici A.radius)) ht hs ha hb hab
    simpa only [smul_eq_mul, Set.mem_Ici] using hcombo
  · apply Prod.ext
    · change a * (A.center.1 + t * A.direction.1) + b * (A.center.1 + s * A.direction.1) =
        A.center.1 + (a * t + b * s) * A.direction.1
      linear_combination A.center.1 * hab
    · change a * (A.center.2 + t * A.direction.2) + b * (A.center.2 + s * A.direction.2) =
        A.center.2 + (a * t + b * s) * A.direction.2
      linear_combination A.center.2 * hab

theorem finite_stemStem_encard_le_one (A B : Lollipop)
    (hfinite : (stem A ∩ stem B).Finite) :
    (stem A ∩ stem B).encard ≤ 1 := by
  apply Set.encard_le_one_iff.mpr
  intro p q hp hq
  by_contra hpq
  exact (((convex_stem A).inter (convex_stem B)).isPreconnected.infinite_of_nontrivial
    ⟨p, hp, q, hq, hpq⟩) hfinite

theorem finite_pair_circleCircle (A B : Lollipop)
    (hfinite : (carrier A ∩ carrier B).Finite) : (circle A ∩ circle B).Finite :=
  hfinite.subset (by intro p hp; exact ⟨Or.inl hp.1, Or.inl hp.2⟩)

theorem finite_pair_stemStem (A B : Lollipop)
    (hfinite : (carrier A ∩ carrier B).Finite) : (stem A ∩ stem B).Finite :=
  hfinite.subset (by intro p hp; exact ⟨Or.inr hp.1, Or.inr hp.2⟩)

theorem finite_pair_circleCircle_ncard_le_two (A B : Lollipop)
    (hfinite : (carrier A ∩ carrier B).Finite) : (circle A ∩ circle B).ncard ≤ 2 :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp
    (finite_circleCircle_encard_le_two A B (finite_pair_circleCircle A B hfinite))).2

theorem finite_pair_stemStem_ncard_le_one (A B : Lollipop)
    (hfinite : (carrier A ∩ carrier B).Finite) : (stem A ∩ stem B).ncard ≤ 1 :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp
    (finite_stemStem_encard_le_one A B (finite_pair_stemStem A B hfinite))).2

theorem finite_carrier_inter_ncard_le_seven (A B : Lollipop)
    (hfinite : (carrier A ∩ carrier B).Finite) : (carrier A ∩ carrier B).ncard ≤ 7 := by
  have := carrier_inter_ncard_le_sum A B
  have := finite_pair_circleCircle_ncard_le_two A B hfinite
  have := finite_pair_stemStem_ncard_le_one A B hfinite
  have := rayCircle_ncard_le_two A B
  have := rayCircle_ncard_le_two B A
  omega

theorem openRayCircle_eq_image (A B : Lollipop) :
    openStem A ∩ circle B = radialPoint A '' openRayCircleParameters A B := by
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

theorem openRayCircle_encard_le_two (A B : Lollipop) :
    (openStem A ∩ circle B).encard ≤ 2 := by
  have hsub : openStem A ∩ circle B ⊆ stem A ∩ circle B := by
    intro p hp
    exact ⟨openStem_subset_stem A hp.1, hp.2⟩
  exact (Set.encard_le_encard hsub).trans (rayCircle_encard_le_two A B)

theorem openRayCircle_finite (A B : Lollipop) : (openStem A ∩ circle B).Finite :=
  Set.finite_of_encard_le_coe (openRayCircle_encard_le_two A B)

theorem openRayCircle_ncard_le_two (A B : Lollipop) : (openStem A ∩ circle B).ncard ≤ 2 :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp (openRayCircle_encard_le_two A B)).2

theorem openRayCircle_ncard_eq_parameters (A B : Lollipop) :
    (openStem A ∩ circle B).ncard = (openRayCircleParameters A B).ncard := by
  have heq : (openStem A ∩ circle B).encard = (openRayCircleParameters A B).encard := by
    rw [openRayCircle_eq_image]
    exact (radialPoint_injective A).encard_image _
  exact congrArg ENat.toNat heq

theorem openRayCircleParameters_finite (A B : Lollipop) :
    (openRayCircleParameters A B).Finite :=
  (rayCircleParameters_finite A B).subset (by intro t ht; exact ⟨ht.1.le, ht.2⟩)

theorem two_openRayCircle_hits_separation (A B : Lollipop)
    (hcard : 1 < (openStem A ∩ circle B).ncard) :
    A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center := by
  rw [openRayCircle_ncard_eq_parameters] at hcard
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    (Set.one_lt_ncard (openRayCircleParameters_finite A B)).mp hcard
  exact two_outward_hits_force_separation A B x y hx.1 hy.1 hxy hx.2 hy.2

theorem openRayCircle_subset_rayCircle (A B : Lollipop) :
    openStem A ∩ circle B ⊆ stem A ∩ circle B := by
  intro p hp
  exact ⟨openStem_subset_stem A hp.1, hp.2⟩

theorem close_openRayCircle_ncard_sum_le_two (A B : Lollipop)
    (hclose : 0 ≤ planeInner A.direction B.direction) :
    (openStem A ∩ circle B).ncard + (openStem B ∩ circle A).ncard ≤ 2 := by
  have hboundA := openRayCircle_ncard_le_two A B
  have hboundB := openRayCircle_ncard_le_two B A
  have hA : 1 < (openStem A ∩ circle B).ncard → (openStem B ∩ circle A).ncard = 0 := by
    intro htwo
    by_contra hn
    have ha := (Set.ncard_pos (openRayCircle_finite A B)).mp
      (by omega : 0 < (openStem A ∩ circle B).ncard)
    have hb := (Set.ncard_pos (openRayCircle_finite B A)).mp (Nat.pos_of_ne_zero hn)
    have hneg := mutual_hits_force_obtuse A B (two_openRayCircle_hits_separation A B htwo)
      (ha.mono (openRayCircle_subset_rayCircle A B)) (hb.mono (openRayCircle_subset_rayCircle B A))
    linarith
  have hB : 1 < (openStem B ∩ circle A).ncard → (openStem A ∩ circle B).ncard = 0 := by
    intro htwo
    by_contra hn
    have ha := (Set.ncard_pos (openRayCircle_finite B A)).mp
      (by omega : 0 < (openStem B ∩ circle A).ncard)
    have hb := (Set.ncard_pos (openRayCircle_finite A B)).mp (Nat.pos_of_ne_zero hn)
    have hneg := mutual_hits_force_obtuse B A (two_openRayCircle_hits_separation B A htwo)
      (ha.mono (openRayCircle_subset_rayCircle B A)) (hb.mono (openRayCircle_subset_rayCircle A B))
    have hclose' : 0 ≤ planeInner B.direction A.direction := by
      simpa only [planeInner_apply, mul_comm] using hclose
    linarith
  omega

theorem carrier_inter_open_decomposition (A B : Lollipop) :
    carrier A ∩ carrier B =
      ((circle A ∩ circle B) ∪ (openStem A ∩ circle B)) ∪
        ((openStem B ∩ circle A) ∪ (openStem A ∩ openStem B)) := by
  rw [carrier_eq_circle_union_openStem A, carrier_eq_circle_union_openStem B]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_union]
  tauto

theorem carrier_inter_ncard_le_open_sum (A B : Lollipop) :
    (carrier A ∩ carrier B).ncard ≤
      (circle A ∩ circle B).ncard + (openStem A ∩ circle B).ncard +
        (openStem B ∩ circle A).ncard + (openStem A ∩ openStem B).ncard := by
  rw [carrier_inter_open_decomposition]
  have h := Set.ncard_union_le
    ((circle A ∩ circle B) ∪ (openStem A ∩ circle B))
    ((openStem B ∩ circle A) ∪ (openStem A ∩ openStem B))
  have h₁ := Set.ncard_union_le (circle A ∩ circle B) (openStem A ∩ circle B)
  have h₂ := Set.ncard_union_le (openStem B ∩ circle A) (openStem A ∩ openStem B)
  omega

theorem finite_pair_openStemStem_ncard_le_one (A B : Lollipop)
    (hfinite : (carrier A ∩ carrier B).Finite) : (openStem A ∩ openStem B).ncard ≤ 1 := by
  have hsub : openStem A ∩ openStem B ⊆ stem A ∩ stem B := by
    intro p hp
    exact ⟨openStem_subset_stem A hp.1, openStem_subset_stem B hp.2⟩
  exact (Set.ncard_le_ncard hsub (finite_pair_stemStem A B hfinite)).trans
    (finite_pair_stemStem_ncard_le_one A B hfinite)

theorem finite_close_carrier_inter_ncard_le_five (A B : Lollipop)
    (hfinite : (carrier A ∩ carrier B).Finite)
    (hclose : 0 ≤ planeInner A.direction B.direction) :
    (carrier A ∩ carrier B).ncard ≤ 5 := by
  have := carrier_inter_ncard_le_open_sum A B
  have := finite_pair_circleCircle_ncard_le_two A B hfinite
  have := close_openRayCircle_ncard_sum_le_two A B hclose
  have := finite_pair_openStemStem_ncard_le_one A B hfinite
  omega

/-- At or below the orthogonality threshold, a hit strictly beyond the
anchor forces the anchor inside the other disk. Tangencies require no
separate exclusion. -/
theorem near_open_hit_anchor_inside (A B : Lollipop)
    (hnear : sqDist A.center B.center ≤ A.radius ^ 2 + B.radius ^ 2)
    (hhit : (openStem A ∩ circle B).Nonempty) :
    sqDist (radialPoint A A.radius) B.center < B.radius ^ 2 := by
  rw [openRayCircle_eq_image] at hhit
  obtain ⟨_, ⟨t, ht, rfl⟩⟩ := hhit
  have htpos : 0 < t := A.radius_pos.trans ht.1
  have hpoly := ray_circle_polynomial A B t
  rw [ht.2] at hpoly
  have hrpoly := ray_circle_polynomial A B A.radius
  have hidentity : t * (sqDist (radialPoint A A.radius) B.center - B.radius ^ 2) =
      (t - A.radius) * (sqDist A.center B.center - B.radius ^ 2 - A.radius * t) := by
    linear_combination t * hrpoly - A.radius * hpoly
  have hrt : A.radius * A.radius < A.radius * t :=
    mul_lt_mul_of_pos_left ht.1 A.radius_pos
  have hnegative : sqDist A.center B.center - B.radius ^ 2 - A.radius * t < 0 := by
    nlinarith only [hnear, hrt]
  have hprod : t * (sqDist (radialPoint A A.radius) B.center - B.radius ^ 2) < 0 := by
    rw [hidentity]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr ht.1) hnegative
  by_contra hn
  have hnonneg : 0 ≤ t * (sqDist (radialPoint A A.radius) B.center - B.radius ^ 2) :=
    mul_nonneg htpos.le (sub_nonneg.mpr (le_of_not_gt hn))
  linarith

theorem near_openRayCircle_ncard_le_one (A B : Lollipop)
    (hnear : sqDist A.center B.center ≤ A.radius ^ 2 + B.radius ^ 2) :
    (openStem A ∩ circle B).ncard ≤ 1 := by
  by_contra hn
  have hsep := two_openRayCircle_hits_separation A B (lt_of_not_ge hn)
  linarith

theorem finite_near_carrier_inter_ncard_le_four (A B : Lollipop)
    (hfinite : (carrier A ∩ carrier B).Finite)
    (hnear : sqDist A.center B.center ≤ A.radius ^ 2 + B.radius ^ 2) :
    (carrier A ∩ carrier B).ncard ≤ 4 := by
  have hnear' : sqDist B.center A.center ≤ B.radius ^ 2 + A.radius ^ 2 := by
    simpa only [sqDist_comm, add_comm] using hnear
  have hca := near_openRayCircle_ncard_le_one A B hnear
  have hcb := near_openRayCircle_ncard_le_one B A hnear'
  have hcc := finite_pair_circleCircle_ncard_le_two A B hfinite
  have hrr := finite_pair_openStemStem_ncard_le_one A B hfinite
  have hsum := carrier_inter_ncard_le_open_sum A B
  by_cases ha : (openStem A ∩ circle B).ncard = 0
  · omega
  by_cases hb : (openStem B ∩ circle A).ncard = 0
  · omega
  have ha' := (Set.ncard_pos (openRayCircle_finite A B)).mp (Nat.pos_of_ne_zero ha)
  have hb' := (Set.ncard_pos (openRayCircle_finite B A)).mp (Nat.pos_of_ne_zero hb)
  have hdisj := mutually_inside_stems_disjoint A B
    (near_open_hit_anchor_inside A B hnear ha') (near_open_hit_anchor_inside B A hnear' hb')
  have hempty : openStem A ∩ openStem B = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hp' : p ∈ stem A ∩ stem B :=
      ⟨openStem_subset_stem A hp.1, openStem_subset_stem B hp.2⟩
    rw [hdisj] at hp'
    exact hp'
  have hzero : (openStem A ∩ openStem B).ncard = 0 := by simp only [hempty, Set.ncard_empty]
  omega

theorem finite_intriguing_carrier_inter_ncard_le_five (A B : Lollipop)
    (hfinite : (carrier A ∩ carrier B).Finite)
    (hintriguing : ¬ (A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center ∧
      sqDist A.center B.center ≤ (A.radius + B.radius) ^ 2)) :
    (carrier A ∩ carrier B).ncard ≤ 5 := by
  by_cases hcc : (circle A ∩ circle B).ncard = 0
  · have := carrier_inter_ncard_le_open_sum A B
    have := openRayCircle_ncard_le_two A B
    have := openRayCircle_ncard_le_two B A
    have := finite_pair_openStemStem_ncard_le_one A B hfinite
    omega
  · have hhit := (Set.ncard_pos (finite_pair_circleCircle A B hfinite)).mp (Nat.pos_of_ne_zero hcc)
    have hnear : sqDist A.center B.center ≤ A.radius ^ 2 + B.radius ^ 2 := by
      by_contra hn
      exact hintriguing ⟨lt_of_not_ge hn, intersecting_circles_distance_le A B hhit⟩
    exact (finite_near_carrier_inter_ncard_le_four A B hfinite hnear).trans (by omega)

theorem finite_close_intriguing_carrier_inter_ncard_le_four (A B : Lollipop)
    (hfinite : (carrier A ∩ carrier B).Finite)
    (hclose : 0 ≤ planeInner A.direction B.direction)
    (hintriguing : ¬ (A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center ∧
      sqDist A.center B.center ≤ (A.radius + B.radius) ^ 2)) :
    (carrier A ∩ carrier B).ncard ≤ 4 := by
  by_cases hcc : (circle A ∩ circle B).ncard = 0
  · have := carrier_inter_ncard_le_open_sum A B
    have := close_openRayCircle_ncard_sum_le_two A B hclose
    have := finite_pair_openStemStem_ncard_le_one A B hfinite
    omega
  · have hhit := (Set.ncard_pos (finite_pair_circleCircle A B hfinite)).mp (Nat.pos_of_ne_zero hcc)
    have hnear : sqDist A.center B.center ≤ A.radius ^ 2 + B.radius ^ 2 := by
      by_contra hn
      exact hintriguing ⟨lt_of_not_ge hn, intersecting_circles_distance_le A B hhit⟩
    exact finite_near_carrier_inter_ncard_le_four A B hfinite hnear

/-- The 7/5/4 table for every finite pair intersection, with no general
position assumptions and the tangency-inclusive actual circle graph. -/
theorem finite_carrier_inter_pair_bound {V : Type*} (A : V → Lollipop) (i j : V)
    (hfinite : (carrier (A i) ∩ carrier (A j)).Finite) :
    ((carrier (A i) ∩ carrier (A j)).ncard : ℤ) ≤
      4 + _root_.Lollipop.pairWeight (stemGraph A) (closedCircleGraph A) i j := by
  classical
  by_cases hD : (stemGraph A).Adj i j
  · by_cases hE : (closedCircleGraph A).Adj i j
    · have hcard := finite_carrier_inter_ncard_le_seven (A i) (A j) hfinite
      simp only [_root_.Lollipop.pairWeight, ite_eq_left hD, ite_eq_left hE,
        ite_eq_left (And.intro hD hE)]
      omega
    · have hcard := finite_intriguing_carrier_inter_ncard_le_five (A i) (A j) hfinite hE
      simp only [_root_.Lollipop.pairWeight, ite_eq_left hD, ite_eq_right hE,
        ite_eq_right (show ¬ ((stemGraph A).Adj i j ∧ (closedCircleGraph A).Adj i j) from
          fun h' => hE h'.2)]
      omega
  · have hclose : 0 ≤ planeInner (A i).direction (A j).direction := le_of_not_gt hD
    by_cases hE : (closedCircleGraph A).Adj i j
    · have hcard := finite_close_carrier_inter_ncard_le_five (A i) (A j) hfinite hclose
      simp only [_root_.Lollipop.pairWeight, ite_eq_right hD, ite_eq_left hE,
        ite_eq_right (show ¬ ((stemGraph A).Adj i j ∧ (closedCircleGraph A).Adj i j) from
          fun h' => hD h'.1)]
      omega
    · have hcard := finite_close_intriguing_carrier_inter_ncard_le_four
        (A i) (A j) hfinite hclose hE
      simp only [_root_.Lollipop.pairWeight, ite_eq_right hD, ite_eq_right hE,
        ite_eq_right (show ¬ ((stemGraph A).Adj i j ∧ (closedCircleGraph A).Adj i j) from
          fun h' => hD h'.1)]
      omega

end Lollipop.Geometry
