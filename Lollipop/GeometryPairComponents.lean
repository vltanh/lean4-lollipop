module

public import Lollipop.GeometryFinitePairCrossings
public import Lollipop.GeometryTotalCrossings

@[expose] public section

/-!
# Unrestricted pair intersections and their connected components

Overlapping stems form one convex piece. All remaining pieces are isolated
intersection points unless the circles coincide, in which case the common
circle is one connected piece. Thus the same 7/5/4 allowance bounds actual
connected components even when the intersection has infinitely many points.
-/

namespace Lollipop.Geometry

open scoped Classical

/-- A finite cover by nonempty connected subsets controls the actual
connected-component quotient of the covered subspace. -/
theorem finite_components_of_connected_cover {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (S : Set X) (C : ι → Set X) (hC : ∀ i, IsConnected (C i))
    (hcover : S = ⋃ i, C i) :
    Finite (ConnectedComponents (↥S)) ∧ Nat.card (ConnectedComponents (↥S)) ≤ Nat.card ι := by
  classical
  have hsub (i : ι) : C i ⊆ S := by
    rw [hcover]
    exact Set.subset_iUnion C i
  let p (i : ι) : X := (hC i).1.choose
  have hp (i : ι) : p i ∈ C i := (hC i).1.choose_spec
  let label : ι → ConnectedComponents (↥S) := fun i =>
    ConnectedComponents.mk ⟨p i, hsub i (hp i)⟩
  have hsurj : Function.Surjective label := by
    intro q
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    have hx : x.val ∈ ⋃ i, C i := hcover ▸ x.property
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    refine ⟨i, ?_⟩
    let : PreconnectedSpace (C i) := Subtype.preconnectedSpace (hC i).2
    let incl : C i → S := fun y => ⟨y.val, hsub i y.property⟩
    have hcont : Continuous incl := continuous_subtype_val.subtype_mk (fun y => hsub i y.property)
    have hpre : IsPreconnected (Set.range incl) := isPreconnected_range hcont
    have hxrange : x ∈ Set.range incl := ⟨⟨x.val, hi⟩, rfl⟩
    have hprange : (⟨p i, hsub i (hp i)⟩ : S) ∈ Set.range incl :=
      ⟨⟨p i, hp i⟩, rfl⟩
    change ConnectedComponents.mk (⟨p i, hsub i (hp i)⟩ : S) = ConnectedComponents.mk x
    exact ConnectedComponents.coe_eq_coe'.mpr (hpre.subset_connectedComponent hxrange hprange)
  exact ⟨Finite.of_surjective label hsurj, Nat.card_le_card_of_surjective label hsurj⟩

theorem finite_components_of_preconnected_cover {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (S : Set X) (C : ι → Set X) (hC : ∀ i, IsPreconnected (C i))
    (hcover : S = ⋃ i, C i) :
    Finite (ConnectedComponents (↥S)) ∧ Nat.card (ConnectedComponents (↥S)) ≤ Nat.card ι := by
  classical
  let J := {i : ι // (C i).Nonempty}
  have hcover' : S = ⋃ j : J, C j.val := by
    ext x
    rw [hcover]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨i, ⟨x, hi⟩⟩, hi⟩
    · intro hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨j.val, hj⟩
  have h := finite_components_of_connected_cover S (fun j : J => C j.val)
    (fun j => ⟨j.property, hC j.val⟩) hcover'
  have hcard : Nat.card J ≤ Nat.card ι :=
    Nat.card_le_card_of_injective (fun j : J => j.val) Subtype.val_injective
  exact ⟨h.1, h.2.trans hcard⟩

/-- A finite point set and one possibly empty connected piece give a
concrete finite bound on the connected-component quotient. -/
theorem finite_components_finite_union_preconnected {X : Type*} [TopologicalSpace X]
    (F C : Set X) (hF : F.Finite) (hC : IsPreconnected C) :
    Finite (ConnectedComponents (↥(F ∪ C))) ∧
      Nat.card (ConnectedComponents (↥(F ∪ C))) ≤ F.ncard + if C.Nonempty then 1 else 0 := by
  classical
  let : Finite F := hF.to_subtype
  by_cases hc : C.Nonempty
  · let cover : F ⊕ Unit → Set X := Sum.elim (fun p => {p.val}) (fun _ => C)
    have hpre (i : F ⊕ Unit) : IsPreconnected (cover i) := by
      cases i with
      | inl p => exact isPreconnected_singleton
      | inr u => exact hC
    have hcover : F ∪ C = ⋃ i : F ⊕ Unit, cover i := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact Set.mem_iUnion.mpr ⟨Sum.inl ⟨x, hx⟩, rfl⟩
        · exact Set.mem_iUnion.mpr ⟨Sum.inr (), hx⟩
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        cases i with
        | inl p =>
          have hx : x = p.val := hi
          exact Or.inl (by simpa only [hx] using p.property)
        | inr u => exact Or.inr hi
    have h := finite_components_of_preconnected_cover (F ∪ C) cover hpre hcover
    refine ⟨h.1, ?_⟩
    simpa only [Nat.card_sum, Nat.card_coe_set_eq, Nat.card_unique, ite_eq_left hc] using h.2
  · have hempty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hc
    have hcover : F ∪ C = ⋃ p : F, ({p.val} : Set X) := by
      rw [hempty, Set.union_empty]
      ext x
      constructor
      · intro hx
        exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩
      · intro hx
        obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
        have hx : x = p.val := hp
        simpa only [hx] using p.property
    have h := finite_components_of_preconnected_cover (F ∪ C) (fun p : F => {p.val})
      (fun _ => isPreconnected_singleton) hcover
    refine ⟨h.1, ?_⟩
    simpa only [Nat.card_coe_set_eq, ite_eq_right hc, add_zero] using h.2

theorem convex_openStem (A : Lollipop) : Convex ℝ (openStem A) := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨t, ht, rfl⟩
  rcases hq with ⟨s, hs, rfl⟩
  refine ⟨a * t + b * s, ?_, ?_⟩
  · have hcombo := (convex_Ioi A.radius : Convex ℝ (Set.Ioi A.radius)) ht hs ha hb hab
    simpa only [smul_eq_mul, Set.mem_Ioi] using hcombo
  · apply Prod.ext
    · change a * (A.center.1 + t * A.direction.1) + b * (A.center.1 + s * A.direction.1) =
        A.center.1 + (a * t + b * s) * A.direction.1
      linear_combination A.center.1 * hab
    · change a * (A.center.2 + t * A.direction.2) + b * (A.center.2 + s * A.direction.2) =
        A.center.2 + (a * t + b * s) * A.direction.2
      linear_combination A.center.2 * hab

theorem circle_connected (A : Lollipop) : IsConnected (circle A) := by
  let c : ℂ := ⟨A.center.1, A.center.2⟩
  let f : ℂ → Point := fun z => (z.re, z.im)
  have heq : f '' Metric.sphere c A.radius = circle A := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : ‖z - c‖ = A.radius := by
        simpa only [Metric.mem_sphere, dist_eq_norm] using hz
      change sqDist (f z) A.center = A.radius ^ 2
      have hsq := congrArg (fun r : ℝ => r ^ 2) hz'
      rw [Complex.sq_norm] at hsq
      simpa [Complex.normSq_apply, c, f, sqDist, pow_two] using hsq
    · intro hp
      let z : ℂ := ⟨p.1, p.2⟩
      refine ⟨z, ?_, rfl⟩
      change dist z c = A.radius
      rw [dist_eq_norm]
      apply (sq_eq_sq₀ (norm_nonneg _) A.radius_pos.le).mp
      change sqDist p A.center = A.radius ^ 2 at hp
      rw [Complex.sq_norm]
      simpa [Complex.normSq_apply, c, z, sqDist, pow_two] using hp
  have hcont : Continuous f := Complex.continuous_re.prodMk Complex.continuous_im
  have hconn := isConnected_sphere (by simp : 1 < Module.rank ℝ ℂ) c A.radius_pos.le
  rw [← heq]
  exact hconn.image f hcont.continuousOn

theorem circleCircle_finite_or_eq (A B : Lollipop) :
    (circle A ∩ circle B).Finite ∨ circle A = circle B := by
  by_cases hc : A.center = B.center
  · by_cases hr : A.radius = B.radius
    · right
      ext p
      simp only [circle, hc, hr]
    · left
      have hempty : circle A ∩ circle B = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro p ⟨ha, hb⟩
        change sqDist p A.center = A.radius ^ 2 at ha
        change sqDist p B.center = B.radius ^ 2 at hb
        rw [hc] at ha
        exact hr ((sq_eq_sq₀ A.radius_pos.le B.radius_pos.le).mp (ha.symm.trans hb))
      rw [hempty]
      exact Set.finite_empty
  · exact Or.inl (circleCircle_finite A B hc)

theorem openStem_inter_own_circle_empty (A : Lollipop) : openStem A ∩ circle A = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨⟨t, ht, hp⟩, hc⟩
  change sqDist p A.center = A.radius ^ 2 at hc
  rw [hp, radial_sqDist_self] at hc
  have hsq : A.radius ^ 2 < t ^ 2 := by
    have hprod := mul_pos (sub_pos.mpr ht) (by linarith [A.radius_pos] : 0 < t + A.radius)
    nlinarith only [hprod]
  linarith

noncomputable def stemOverlapIndicator (A B : Lollipop) : ℕ :=
  if (openStem A ∩ openStem B).Nonempty then 1 else 0

noncomputable def pairPieceCount (A B : Lollipop) : ℕ :=
  (circle A ∩ circle B).ncard + (openStem A ∩ circle B).ncard +
    (openStem B ∩ circle A).ncard + stemOverlapIndicator A B

theorem stemOverlapIndicator_le_one (A B : Lollipop) : stemOverlapIndicator A B ≤ 1 := by
  classical
  unfold stemOverlapIndicator
  split_ifs <;> omega

theorem pairPieceCount_le_seven (A B : Lollipop) (hcc : (circle A ∩ circle B).Finite) :
    pairPieceCount A B ≤ 7 := by
  have hccbound : (circle A ∩ circle B).ncard ≤ 2 :=
    ((Set.encard_le_coe_iff_finite_ncard_le (k := 2)).mp (finite_circleCircle_encard_le_two A B hcc)).2
  have := openRayCircle_ncard_le_two A B
  have := openRayCircle_ncard_le_two B A
  have := stemOverlapIndicator_le_one A B
  unfold pairPieceCount
  omega

theorem close_pairPieceCount_le_five (A B : Lollipop) (hcc : (circle A ∩ circle B).Finite)
    (hclose : 0 ≤ planeInner A.direction B.direction) : pairPieceCount A B ≤ 5 := by
  have hccbound : (circle A ∩ circle B).ncard ≤ 2 :=
    ((Set.encard_le_coe_iff_finite_ncard_le (k := 2)).mp (finite_circleCircle_encard_le_two A B hcc)).2
  have := close_openRayCircle_ncard_sum_le_two A B hclose
  have := stemOverlapIndicator_le_one A B
  unfold pairPieceCount
  omega

theorem near_pairPieceCount_le_four (A B : Lollipop) (hcc : (circle A ∩ circle B).Finite)
    (hnear : sqDist A.center B.center ≤ A.radius ^ 2 + B.radius ^ 2) :
    pairPieceCount A B ≤ 4 := by
  have hnear' : sqDist B.center A.center ≤ B.radius ^ 2 + A.radius ^ 2 := by
    simpa only [sqDist_comm, add_comm] using hnear
  have hca := near_openRayCircle_ncard_le_one A B hnear
  have hcb := near_openRayCircle_ncard_le_one B A hnear'
  have hccbound : (circle A ∩ circle B).ncard ≤ 2 :=
    ((Set.encard_le_coe_iff_finite_ncard_le (k := 2)).mp (finite_circleCircle_encard_le_two A B hcc)).2
  have hrr := stemOverlapIndicator_le_one A B
  unfold pairPieceCount
  by_cases ha : (openStem A ∩ circle B).ncard = 0
  · omega
  by_cases hb : (openStem B ∩ circle A).ncard = 0
  · omega
  have ha' := (Set.ncard_pos (openRayCircle_finite A B)).mp (Nat.pos_of_ne_zero ha)
  have hb' := (Set.ncard_pos (openRayCircle_finite B A)).mp (Nat.pos_of_ne_zero hb)
  have hdisj := mutually_inside_stems_disjoint A B
    (near_open_hit_anchor_inside A B hnear ha') (near_open_hit_anchor_inside B A hnear' hb')
  have hoverlap : ¬ (openStem A ∩ openStem B).Nonempty := by
    rintro ⟨p, hp⟩
    have hp' : p ∈ stem A ∩ stem B :=
      ⟨openStem_subset_stem A hp.1, openStem_subset_stem B hp.2⟩
    rw [hdisj] at hp'
    exact hp'
  have hzero : stemOverlapIndicator A B = 0 := by simp only [stemOverlapIndicator, ite_eq_right hoverlap]
  omega

theorem intriguing_pairPieceCount_le_five (A B : Lollipop) (hcc : (circle A ∩ circle B).Finite)
    (hintriguing : ¬ (A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center ∧
      sqDist A.center B.center ≤ (A.radius + B.radius) ^ 2)) :
    pairPieceCount A B ≤ 5 := by
  by_cases hz : (circle A ∩ circle B).ncard = 0
  · have := openRayCircle_ncard_le_two A B
    have := openRayCircle_ncard_le_two B A
    have := stemOverlapIndicator_le_one A B
    unfold pairPieceCount
    omega
  · have hhit := (Set.ncard_pos hcc).mp (Nat.pos_of_ne_zero hz)
    have hnear : sqDist A.center B.center ≤ A.radius ^ 2 + B.radius ^ 2 := by
      by_contra hn
      exact hintriguing ⟨lt_of_not_ge hn, intersecting_circles_distance_le A B hhit⟩
    exact (near_pairPieceCount_le_four A B hcc hnear).trans (by omega)

theorem close_intriguing_pairPieceCount_le_four (A B : Lollipop)
    (hcc : (circle A ∩ circle B).Finite) (hclose : 0 ≤ planeInner A.direction B.direction)
    (hintriguing : ¬ (A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center ∧
      sqDist A.center B.center ≤ (A.radius + B.radius) ^ 2)) :
    pairPieceCount A B ≤ 4 := by
  by_cases hz : (circle A ∩ circle B).ncard = 0
  · have := close_openRayCircle_ncard_sum_le_two A B hclose
    have := stemOverlapIndicator_le_one A B
    unfold pairPieceCount
    omega
  · have hhit := (Set.ncard_pos hcc).mp (Nat.pos_of_ne_zero hz)
    have hnear : sqDist A.center B.center ≤ A.radius ^ 2 + B.radius ^ 2 := by
      by_contra hn
      exact hintriguing ⟨lt_of_not_ge hn, intersecting_circles_distance_le A B hhit⟩
    exact near_pairPieceCount_le_four A B hcc hnear

theorem pairPieceCount_le_pairWeight {V : Type*} (A : V → Lollipop) (i j : V)
    (hcc : (circle (A i) ∩ circle (A j)).Finite) :
    (pairPieceCount (A i) (A j) : ℤ) ≤
      4 + _root_.Lollipop.pairWeight (stemGraph A) (closedCircleGraph A) i j := by
  classical
  by_cases hD : (stemGraph A).Adj i j
  · by_cases hE : (closedCircleGraph A).Adj i j
    · have hcard := pairPieceCount_le_seven (A i) (A j) hcc
      simp only [_root_.Lollipop.pairWeight, ite_eq_left hD, ite_eq_left hE, ite_eq_left (And.intro hD hE)]
      omega
    · have hcard := intriguing_pairPieceCount_le_five (A i) (A j) hcc hE
      simp only [_root_.Lollipop.pairWeight, ite_eq_left hD, ite_eq_right hE,
        ite_eq_right (show ¬ ((stemGraph A).Adj i j ∧ (closedCircleGraph A).Adj i j) from fun h' => hE h'.2)]
      omega
  · have hclose : 0 ≤ planeInner (A i).direction (A j).direction := le_of_not_gt hD
    by_cases hE : (closedCircleGraph A).Adj i j
    · have hcard := close_pairPieceCount_le_five (A i) (A j) hcc hclose
      simp only [_root_.Lollipop.pairWeight, ite_eq_right hD, ite_eq_left hE,
        ite_eq_right (show ¬ ((stemGraph A).Adj i j ∧ (closedCircleGraph A).Adj i j) from fun h' => hD h'.1)]
      omega
    · have hcard := close_intriguing_pairPieceCount_le_four (A i) (A j) hcc hclose hE
      simp only [_root_.Lollipop.pairWeight, ite_eq_right hD, ite_eq_right hE,
        ite_eq_right (show ¬ ((stemGraph A).Adj i j ∧ (closedCircleGraph A).Adj i j) from fun h' => hD h'.1)]
      omega

abbrev PairComponents (A B : Lollipop) := ConnectedComponents (↥(carrier A ∩ carrier B))

theorem pairComponents_le_pieces (A B : Lollipop) (hcc : (circle A ∩ circle B).Finite) :
    Finite (PairComponents A B) ∧ Nat.card (PairComponents A B) ≤ pairPieceCount A B := by
  classical
  let F := ((circle A ∩ circle B) ∪ (openStem A ∩ circle B)) ∪ (openStem B ∩ circle A)
  let C := openStem A ∩ openStem B
  have hF : F.Finite := (hcc.union (openRayCircle_finite A B)).union (openRayCircle_finite B A)
  have hC : IsPreconnected C := ((convex_openStem A).inter (convex_openStem B)).isPreconnected
  have hdecomp : carrier A ∩ carrier B = F ∪ C := by
    rw [carrier_inter_open_decomposition]
    dsimp [F, C]
    simp only [Set.union_assoc]
  have hbound := finite_components_finite_union_preconnected F C hF hC
  have hFcard : F.ncard ≤ (circle A ∩ circle B).ncard +
      (openStem A ∩ circle B).ncard + (openStem B ∩ circle A).ncard := by
    have h₁ := Set.ncard_union_le (circle A ∩ circle B) (openStem A ∩ circle B)
    have h₂ := Set.ncard_union_le ((circle A ∩ circle B) ∪ (openStem A ∩ circle B))
      (openStem B ∩ circle A)
    dsimp [F]
    omega
  constructor
  · change Finite (ConnectedComponents (↥(carrier A ∩ carrier B)))
    rw [hdecomp]
    exact hbound.1
  · change Nat.card (ConnectedComponents (↥(carrier A ∩ carrier B))) ≤ pairPieceCount A B
    rw [hdecomp]
    unfold pairPieceCount stemOverlapIndicator
    exact hbound.2.trans (Nat.add_le_add_right hFcard _)

theorem coincident_pairComponents_le_two (A B : Lollipop) (heq : circle A = circle B) :
    Finite (PairComponents A B) ∧ Nat.card (PairComponents A B) ≤ 2 := by
  let C := openStem A ∩ openStem B
  have hC : IsPreconnected C := ((convex_openStem A).inter (convex_openStem B)).isPreconnected
  have ha : openStem A ∩ circle B = ∅ := by rw [← heq]; exact openStem_inter_own_circle_empty A
  have hb : openStem B ∩ circle A = ∅ := by rw [heq]; exact openStem_inter_own_circle_empty B
  have hdecomp : carrier A ∩ carrier B = circle A ∪ C := by
    rw [carrier_inter_open_decomposition, ha, hb, ← heq]
    simp only [Set.inter_self, Set.union_empty, Set.empty_union, C]
  let cover : Bool → Set Point := fun b => if b then circle A else C
  have hpre (b : Bool) : IsPreconnected (cover b) := by
    cases b
    · exact hC
    · exact (circle_connected A).isPreconnected
  have hcover : carrier A ∩ carrier B = ⋃ b : Bool, cover b := by
    rw [hdecomp]
    ext p
    constructor
    · rintro (hp | hp)
      · exact Set.mem_iUnion.mpr ⟨true, hp⟩
      · exact Set.mem_iUnion.mpr ⟨false, hp⟩
    · intro hp
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hp
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
  have h := finite_components_of_preconnected_cover (carrier A ∩ carrier B) cover hpre hcover
  exact ⟨h.1, h.2.trans_eq (by simp : Nat.card Bool = 2)⟩

/-- The actual connected-component bound for every pair, including all
coincidences, tangencies and overlapping infinite stems. -/
theorem pairComponents_bound {V : Type*} (A : V → Lollipop) (i j : V) :
    Finite (PairComponents (A i) (A j)) ∧
      (Nat.card (PairComponents (A i) (A j)) : ℤ) ≤
        4 + _root_.Lollipop.pairWeight (stemGraph A) (closedCircleGraph A) i j := by
  rcases circleCircle_finite_or_eq (A i) (A j) with hcc | heq
  · have h := pairComponents_le_pieces (A i) (A j) hcc
    have hweight := pairPieceCount_le_pairWeight A i j hcc
    refine ⟨h.1, ?_⟩
    exact (Int.ofNat_le.mpr h.2).trans hweight
  · have h := coincident_pairComponents_le_two (A i) (A j) heq
    have hweight := _root_.Lollipop.pairWeight_nonneg (stemGraph A) (closedCircleGraph A) i j
    refine ⟨h.1, ?_⟩
    omega

/-- Explicitly index the component pieces of a subspace by a finite ordinal.
Each piece is the image of a genuine connected component, not an assumed
topological or cardinal certificate. -/
theorem exists_finite_preconnected_component_cover {X : Type*} [TopologicalSpace X]
    (S : Set X) [Finite (ConnectedComponents (↥S))] :
    ∃ C : Fin (Nat.card (ConnectedComponents (↥S))) → Set X,
      (∀ i, IsPreconnected (C i)) ∧ (∀ i, (C i).Nonempty) ∧ (⋃ i, C i) = S := by
  classical
  let : Fintype (ConnectedComponents (↥S)) := Fintype.ofFinite _
  let e : Fin (Nat.card (ConnectedComponents (↥S))) ≃ ConnectedComponents (↥S) :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).symm
  let p (q : ConnectedComponents (↥S)) : S := (ConnectedComponents.surjective_coe q).choose
  have hp (q : ConnectedComponents (↥S)) : ConnectedComponents.mk (p q) = q :=
    (ConnectedComponents.surjective_coe q).choose_spec
  let C (i : Fin (Nat.card (ConnectedComponents (↥S)))) : Set X :=
    Subtype.val '' connectedComponent (p (e i))
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i
    exact isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
  · intro i
    exact ⟨(p (e i)).val, ⟨p (e i), mem_connectedComponent, rfl⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨y, hy, rfl⟩ := hi
      exact y.property
    · intro hx
      let y : S := ⟨x, hx⟩
      let q : ConnectedComponents (↥S) := ConnectedComponents.mk y
      refine Set.mem_iUnion.mpr ⟨e.symm q, ?_⟩
      change x ∈ Subtype.val '' connectedComponent (p (e (e.symm q)))
      rw [e.apply_symm_apply]
      refine ⟨y, ?_, rfl⟩
      exact ConnectedComponents.coe_eq_coe'.mp (hp q).symm

/-- Every actual pair intersection has a finite, explicitly indexed
preconnected cover within the geometric indicator allowance. -/
theorem pair_finite_preconnected_cover {V : Type*} (A : V → Lollipop) (i j : V) :
    ∃ k : ℕ, ∃ C : Fin k → Set Point,
      (∀ t, IsPreconnected (C t)) ∧ (∀ t, (C t).Nonempty) ∧
      (⋃ t, C t) = carrier (A i) ∩ carrier (A j) ∧
      (k : ℤ) ≤ 4 + _root_.Lollipop.pairWeight (stemGraph A) (closedCircleGraph A) i j := by
  have h := pairComponents_bound A i j
  let : Finite (PairComponents (A i) (A j)) := h.1
  obtain ⟨C, hpre, hnonempty, hcover⟩ :=
    exists_finite_preconnected_component_cover (carrier (A i) ∩ carrier (A j))
  exact ⟨Nat.card (PairComponents (A i) (A j)), C, hpre, hnonempty, hcover, h.2⟩

open Finset
open scoped Classical

noncomputable def totalPairComponents {n : ℕ} (A : Fin n → Lollipop) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then Nat.card (PairComponents (A i) (A j)) else 0

theorem totalPairComponents_le_graph_allowance {n : ℕ} (A : Fin n → Lollipop) :
    totalPairComponents A ≤ 4 * n.choose 2 +
      _root_.Lollipop.sigma (stemGraph A) (closedCircleGraph A) := by
  let W := _root_.Lollipop.pairWeight (stemGraph A) (closedCircleGraph A)
  have hsum : (totalPairComponents A : ℤ) ≤
      ∑ i : Fin n, ∑ j : Fin n, if i < j then 4 + W i j else 0 := by
    unfold totalPairComponents
    push_cast
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i < j
    · simp only [ite_eq_left hij]
      exact (pairComponents_bound A i j).2
    · simp only [ite_eq_right hij, le_refl]
  have hsplit (i j : Fin n) : (if i < j then 4 + W i j else 0) =
      4 * (if i < j then (1 : ℤ) else 0) + (if i < j then W i j else 0) := by
    by_cases hij : i < j <;> simp [hij]
  have hrhs : (∑ i : Fin n, ∑ j : Fin n, if i < j then 4 + W i j else 0) =
      4 * (n.choose 2 : ℤ) + (_root_.Lollipop.sigma (stemGraph A) (closedCircleGraph A) : ℤ) := by
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [strict_pair_count, upper_pairWeight_eq_sigma]
  rw [hrhs] at hsum
  exact_mod_cast hsum

/-- An unconditional all-n bound on the sum of actual pair-intersection
connected components. No position or finiteness hypothesis is assumed. -/
theorem totalPairComponents_le {n : ℕ} (A : Fin n → Lollipop) :
    totalPairComponents A ≤ 4 * n.choose 2 + _root_.Lollipop.graphBound n := by
  have hpairs := totalPairComponents_le_graph_allowance A
  have hgraph := geometric_closed_obstruction_score_le A
  simpa only [Fintype.card_fin] using hpairs.trans (Nat.add_le_add_left hgraph _)

end Lollipop.Geometry
