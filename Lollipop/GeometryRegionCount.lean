module

public import Lollipop.GeometryRegionVertices
public import Lollipop.GeometryMultiplicity
public import Lollipop.GeometryOutside

@[expose] public section

noncomputable section

/-!
# The actual region count for finitely intersecting lollipops

The exact count for arrangements without triple points and the upper bound
for arbitrary finite intersections follow by double-counting carrier pairs
at the actual vertices of the embedded arc network.
-/

namespace Lollipop.Geometry

open Set Function Lollipop.PlaneTopology
open scoped BigOperators Classical unitInterval

theorem exists_arc_at_point {n : ℕ} (A : Fin n → Lollipop) (p : ℂ)
    (hp : p ∉ complexArrangement A) (i : Fin n) {q : Point} (hq : q ∈ carrier (A i)) :
    ∃ j : Fin 3, ∃ t : unitInterval,
      (compactifiedArcFamily A p hp).arc (i, j) t = invertPoint p q := by
  have h : invertPoint p q ∈
      (range (arcFamilyPath A p hp (i, 0)) ∪ range (arcFamilyPath A p hp (i, 1))) ∪
        range (arcFamilyPath A p hp (i, 2)) := by
    rw [three_arc_ranges]
    exact Or.inr ⟨q, hq, rfl⟩
  rcases h with (⟨t, ht⟩ | ⟨t, ht⟩) | ⟨t, ht⟩
  · exact ⟨0, t, ht⟩
  · exact ⟨1, t, ht⟩
  · exact ⟨2, t, ht⟩

namespace RegionVertices

variable {n : ℕ} (A : Fin n → Lollipop) (p : ℂ) (hp : p ∉ complexArrangement A)
  (C : (compactifiedArcFamily A p hp).Cuts)

theorem ordinary_covers_intersection (i j : Fin n) (hij : i ≠ j)
    {q : Point} (hqi : q ∈ carrier (A i)) (hqj : q ∈ carrier (A j)) :
    ∃ v : Ordinary A p hp C, ordinaryPoint A p hp C v = q := by
  obtain ⟨a, s, hs⟩ := exists_arc_at_point A p hp i hqi
  obtain ⟨b, t, ht⟩ := exists_arc_at_point A p hp j hqj
  have he : (i, a) ≠ (j, b) := fun h => hij (congrArg Prod.fst h)
  obtain ⟨k, hk⟩ := C.crossings (i, a) (j, b) he s t (hs.trans ht.symm)
  let w : C.Vertex := C.vertex (i, a) k
  have hw : w.val = invertPoint p q := by
    change (compactifiedArcFamily A p hp).arc (i, a) (C.parameter (i, a) k) = _
    rw [hk]
    exact hs
  have hqp : pointComplex q ≠ p := pointComplex_ne_of_mem_arrangement A p hp
    (mem_iUnion.mpr ⟨i, hqi⟩)
  have hw₀ : w.val ≠ 0 := by
    rw [hw]
    exact invertPoint_ne_zero p q hqp
  refine ⟨⟨w, hw₀⟩, ?_⟩
  change uncompactPoint p w.val = q
  rw [hw, uncompact_invert]

/-- The vertices incident to a pair are exactly that pair's actual planar
intersection points, even at tangencies and multiple intersections. -/
noncomputable def pairVertexEquiv (i j : Fin n) (hij : i ≠ j) :
    {v : Ordinary A p hp C // ordinaryPoint A p hp C v ∈ carrier (A i) ∩ carrier (A j)} ≃
      ↥(carrier (A i) ∩ carrier (A j)) := by
  let f : {v : Ordinary A p hp C //
      ordinaryPoint A p hp C v ∈ carrier (A i) ∩ carrier (A j)} →
      ↥(carrier (A i) ∩ carrier (A j)) := fun v => ⟨ordinaryPoint A p hp C v.val, v.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro v w h
    apply Subtype.ext
    exact ordinaryPoint_injective A p hp C (congrArg Subtype.val h)
  · rintro ⟨q, hqi, hqj⟩
    obtain ⟨v, hv⟩ := ordinary_covers_intersection A p hp C i j hij hqi hqj
    refine ⟨⟨v, ?_⟩, Subtype.ext hv⟩
    rw [hv]
    exact ⟨hqi, hqj⟩

theorem pair_vertex_card (i j : Fin n) (hij : i ≠ j) :
    Nat.card {v : Ordinary A p hp C //
      ordinaryPoint A p hp C v ∈ carrier (A i) ∩ carrier (A j)} =
      (carrier (A i) ∩ carrier (A j)).ncard := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (pairVertexEquiv A p hp C i j hij)

theorem sum_degree_choose :
    (∑ v : Ordinary A p hp C,
      (Nat.card {i : Fin n // ordinaryPoint A p hp C v ∈ carrier (A i)}).choose 2) =
      totalCrossings A := by
  have hpoint (v : Ordinary A p hp C) :
      (Nat.card {i : Fin n // ordinaryPoint A p hp C v ∈ carrier (A i)}).choose 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ ordinaryPoint A p hp C v ∈ carrier (A i) ∧
            ordinaryPoint A p hp C v ∈ carrier (A j) then 1 else 0 := by
    let s : Finset (Fin n) := Finset.univ.filter fun i => ordinaryPoint A p hp C v ∈ carrier (A i)
    have hs : Nat.card {i : Fin n // ordinaryPoint A p hp C v ∈ carrier (A i)} = s.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hs]
    simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using
      (membership_pair_count_nat s).symm
  simp_rw [hpoint]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ v : Ordinary A p hp C,
        if i < j ∧ ordinaryPoint A p hp C v ∈ carrier (A i) ∧
          ordinaryPoint A p hp C v ∈ carrier (A j) then 1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = totalCrossings A := by
      unfold totalCrossings
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j
      · simp only [hij, true_and, if_true]
        rw [sum_indicator_eq_natCard]
        exact pair_vertex_card A p hp C i j hij.ne
      · simp only [hij, false_and, if_false, Finset.sum_const_zero]

theorem regions_le_totalCrossings (hn : 0 < n) :
    Nat.card (ConnectedComponents (↥((compactifiedArcFamily A p hp).supportᶜ))) ≤
      totalCrossings A + n + 1 := by
  rw [region_incidence_formula A p hp C hn]
  have hsum :
      (∑ v : Ordinary A p hp C,
        (Nat.card {i : Fin n // ordinaryPoint A p hp C v ∈ carrier (A i)} - 1)) ≤
      totalCrossings A := by
    rw [← sum_degree_choose A p hp C]
    apply Finset.sum_le_sum
    intro v _
    exact sub_one_le_choose_two _
  omega

theorem carrier_degree_le_two
    (htriple : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → ∀ q : Point,
      q ∈ carrier (A i) → q ∈ carrier (A j) → q ∈ carrier (A k) → False)
    (v : Ordinary A p hp C) :
    Nat.card {i : Fin n // ordinaryPoint A p hp C v ∈ carrier (A i)} ≤ 2 := by
  let s : Finset (Fin n) := Finset.univ.filter fun i => ordinaryPoint A p hp C v ∈ carrier (A i)
  have hs : Nat.card {i : Fin n // ordinaryPoint A p hp C v ∈ carrier (A i)} = s.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hs]
  by_contra h
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp (lt_of_not_ge h)
  exact htriple i j k hij hik hjk _
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2

theorem regions_eq_totalCrossings (hn : 0 < n)
    (htriple : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → ∀ q : Point,
      q ∈ carrier (A i) → q ∈ carrier (A j) → q ∈ carrier (A k) → False) :
    Nat.card (ConnectedComponents (↥((compactifiedArcFamily A p hp).supportᶜ))) =
      totalCrossings A + n + 1 := by
  rw [region_incidence_formula A p hp C hn]
  have hsum :
      (∑ v : Ordinary A p hp C,
        (Nat.card {i : Fin n // ordinaryPoint A p hp C v ∈ carrier (A i)} - 1)) =
      totalCrossings A := by
    rw [← sum_degree_choose A p hp C]
    apply Finset.sum_congr rfl
    intro v _
    exact (choose_two_eq_sub_one_of_le_two _
      (carrier_degree_pos A p hp C hn v) (carrier_degree_le_two A p hp C htriple v)).symm
  rw [hsum]
  omega

end RegionVertices

noncomputable def arrangementComplementComplex {n : ℕ} (A : Fin n → Lollipop) :
    ↥((arrangement A)ᶜ) ≃ₜ ↥((complexArrangement A)ᶜ) where
  toFun q := ⟨pointComplex q.val, by
    rintro ⟨w, hw, hwq⟩
    have hwq' : w = q.val := pointComplex.injective hwq
    exact q.property (hwq' ▸ hw)⟩
  invFun z := ⟨pointComplex.symm z.val, by
    intro hz
    exact z.property ⟨pointComplex.symm z.val, hz, pointComplex.apply_symm_apply z.val⟩⟩
  left_inv q := Subtype.ext (pointComplex.symm_apply_apply q.val)
  right_inv z := Subtype.ext (pointComplex.apply_symm_apply z.val)
  continuous_toFun := (pointComplex.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (pointComplex.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem compactified_region_card {n : ℕ} (hn : 0 < n) (A : Fin n → Lollipop)
    (p : ℂ) (hp : p ∉ complexArrangement A) :
    Nat.card (ConnectedComponents (↥((compactifiedArcFamily A p hp).supportᶜ))) =
      Nat.card (Regions A) := by
  rw [compactifiedArcFamily_support hn A p hp,
    inversion_regions_card (pointComplex.isClosedMap _ (isClosed_arrangement A))]
  exact (Nat.card_congr (componentsEquiv (arrangementComplementComplex A))).symm

theorem exists_point_notMem_complexArrangement {n : ℕ} (A : Fin n → Lollipop) :
    ∃ p : ℂ, p ∉ complexArrangement A := by
  obtain ⟨q, hq⟩ := exists_point_notMem_arrangement A
  refine ⟨pointComplex q, ?_⟩
  rintro ⟨w, hw, hwq⟩
  exact hq (pointComplex.injective hwq ▸ hw)

/-- The geometric upper counting inequality for every arrangement with
finite pair intersections. Triple points and tangencies are allowed. -/
theorem actual_regions_le_totalCrossings {n : ℕ} (hn : 0 < n)
    (A : Fin n → Lollipop)
    (hfinite : Pairwise fun i j => (carrier (A i) ∩ carrier (A j)).Finite) :
    Nat.card (Regions A) ≤ totalCrossings A + n + 1 := by
  obtain ⟨p, hp⟩ := exists_point_notMem_complexArrangement A
  let C := compactifiedCuts A p hp hfinite
  rw [← compactified_region_card hn A p hp]
  exact RegionVertices.regions_le_totalCrossings A p hp C hn

/-- The actual region identity for finite intersections without triple points.
No genericity premise assumes an Euler formula or complementary-region count. -/
theorem actual_regions_eq_totalCrossings {n : ℕ} (hn : 0 < n)
    (A : Fin n → Lollipop)
    (hfinite : Pairwise fun i j => (carrier (A i) ∩ carrier (A j)).Finite)
    (htriple : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → ∀ q : Point,
      q ∈ carrier (A i) → q ∈ carrier (A j) → q ∈ carrier (A k) → False) :
    Nat.card (Regions A) = totalCrossings A + n + 1 := by
  obtain ⟨p, hp⟩ := exists_point_notMem_complexArrangement A
  let C := compactifiedCuts A p hp hfinite
  rw [← compactified_region_card hn A p hp]
  exact RegionVertices.regions_eq_totalCrossings A p hp C hn htriple

theorem actual_regions_zero (A : Fin 0 → Lollipop) : Nat.card (Regions A) = 1 := by
  have ha : arrangement A = ∅ := by
    ext q
    simp [arrangement]
  change Nat.card (ConnectedComponents (↥((arrangement A)ᶜ))) = 1
  rw [ha, Set.compl_empty]
  haveI : ConnectedSpace (↥(Set.univ : Set Point)) :=
    isConnected_iff_connectedSpace.mp isConnected_univ
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

theorem actual_regions_le_totalCrossings_all {n : ℕ} (A : Fin n → Lollipop)
    (hfinite : Pairwise fun i j => (carrier (A i) ∩ carrier (A j)).Finite) :
    Nat.card (Regions A) ≤ totalCrossings A + n + 1 := by
  cases n with
  | zero => simp [actual_regions_zero, totalCrossings]
  | succ n => exact actual_regions_le_totalCrossings (Nat.succ_pos n) A hfinite

theorem actual_regions_eq_totalCrossings_all {n : ℕ} (A : Fin n → Lollipop)
    (hfinite : Pairwise fun i j => (carrier (A i) ∩ carrier (A j)).Finite)
    (htriple : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → ∀ q : Point,
      q ∈ carrier (A i) → q ∈ carrier (A j) → q ∈ carrier (A k) → False) :
    Nat.card (Regions A) = totalCrossings A + n + 1 := by
  cases n with
  | zero => simp [actual_regions_zero, totalCrossings]
  | succ n => exact actual_regions_eq_totalCrossings (Nat.succ_pos n) A hfinite htriple

end Lollipop.Geometry
