module

public import Lollipop.GeometryArcFamily
public import Lollipop.GeometryPairComponents

@[expose] public section

noncomputable section

/-!
# Compactified carriers and arbitrary intersection components

Inversion is continuous on each carrier because its center is chosen off
the arrangement. A finite connected cover therefore survives inversion;
the common point at infinity contributes at most one further component.
These facts include coincident circles and overlapping rays.
-/

namespace Lollipop.Geometry

open Set Function Lollipop.PlaneTopology
open scoped Classical

def compactifiedPointSet (p : ℂ) (S : Set Point) : Set ℂ :=
  insert 0 (invertPoint p '' S)

theorem compactifiedPointSet_eq_invertedSet (p : ℂ) (S : Set Point) :
    compactifiedPointSet p S = invertedSet p (pointComplex '' S) := by
  simp only [compactifiedPointSet, invertedSet, image_image]
  rfl

theorem compactifiedPointSet_union (p : ℂ) (S T : Set Point) :
    compactifiedPointSet p (S ∪ T) = compactifiedPointSet p S ∪ compactifiedPointSet p T := by
  simp only [compactifiedPointSet, image_union]
  ext z
  simp only [mem_insert_iff, mem_union]
  tauto

def compactifiedArrangementRegionsEquiv {n : ℕ} (A : Fin n → Lollipop) (p : ℂ) :
    ConnectedComponents (↥((compactifiedPointSet p (arrangement A))ᶜ)) ≃ Regions A := by
  rw [compactifiedPointSet_eq_invertedSet]
  exact (inversionRegionsEquiv (pointComplex.isClosedMap _ (isClosed_arrangement A)) p).trans
    (componentsEquiv (arrangementComplementComplex A)).symm

theorem compactified_arrangement_region_card {n : ℕ} (A : Fin n → Lollipop) (p : ℂ) :
    Nat.card (ConnectedComponents (↥((compactifiedPointSet p (arrangement A))ᶜ))) =
      Nat.card (Regions A) := Nat.card_congr (compactifiedArrangementRegionsEquiv A p)

theorem finite_compactified_arrangement_regions {n : ℕ} (A : Fin n → Lollipop) (p : ℂ) :
    Finite (ConnectedComponents (↥((compactifiedPointSet p (arrangement A))ᶜ))) := by
  letI := finite_regions A
  exact Finite.of_equiv _ (compactifiedArrangementRegionsEquiv A p).symm

theorem compactifiedPointSet_inter (p : ℂ) (S T : Set Point) :
    compactifiedPointSet p S ∩ compactifiedPointSet p T =
      compactifiedPointSet p (S ∩ T) := by
  ext z
  simp only [compactifiedPointSet, mem_inter_iff, mem_insert_iff, mem_image]
  constructor
  · rintro ⟨hz | ⟨x, hx, hxz⟩, hz' | ⟨y, hy, hyz⟩⟩
    · exact Or.inl hz
    · exact Or.inl hz
    · exact Or.inl hz'
    · have hxy : x = y := invertPoint_injective p (hxz.trans hyz.symm)
      exact Or.inr ⟨x, ⟨hx, hxy.symm ▸ hy⟩, hxz⟩
  · rintro (hz | ⟨x, ⟨hx, hy⟩, hxz⟩)
    · exact ⟨Or.inl hz, Or.inl hz⟩
    · exact ⟨Or.inr ⟨x, hx, hxz⟩, Or.inr ⟨x, hy, hxz⟩⟩

theorem continuousOn_invertPoint (p : ℂ) (S : Set Point)
    (hp : p ∉ pointComplex '' S) : ContinuousOn (invertPoint p) S := by
  apply (pointComplex.continuous.sub continuous_const).continuousOn.inv₀
  intro q hq hzero
  exact hp ⟨q, hq, sub_eq_zero.mp hzero⟩

theorem invertPoint_ne_zero_of_mem (p : ℂ) (S : Set Point)
    (hp : p ∉ pointComplex '' S) {q : Point} (hq : q ∈ S) : invertPoint p q ≠ 0 := by
  intro h
  exact hp ⟨q, hq, sub_eq_zero.mp (inv_eq_zero.mp h)⟩

theorem compactifiedPointSet_of_empty (p : ℂ) :
    compactifiedPointSet p ∅ = {0} := by simp [compactifiedPointSet]

theorem isCompact_compactified_arrangement {n : ℕ} (A : Fin n → Lollipop)
    (p : ℂ) (hp : p ∉ complexArrangement A) :
    IsCompact (compactifiedPointSet p (arrangement A)) := by
  by_cases hn : 0 < n
  · change IsCompact (insert 0 (invertPoint p '' arrangement A))
    rw [← compactifiedArcFamily_support_points hn A p hp]
    exact isCompact_iUnion fun k => isCompact_range ((compactifiedArcFamily A p hp).arc k).continuous
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    have hempty : arrangement A = ∅ := by ext q; simp [arrangement]
    rw [hempty, compactifiedPointSet_of_empty]
    exact isCompact_singleton

theorem isCompact_compactified_carrier (A : Lollipop) (p : ℂ)
    (hp : p ∉ complexCarrier A) : IsCompact (compactifiedPointSet p (carrier A)) := by
  let B : Fin 1 → Lollipop := fun _ => A
  have hB : arrangement B = carrier A := by ext q; simp [arrangement, B]
  have hpB : p ∉ complexArrangement B := by
    simpa only [complexArrangement, hB, complexCarrier] using hp
  simpa only [hB] using isCompact_compactified_arrangement B p hpB

theorem isConnected_compactified_carrier (A : Lollipop) (p : ℂ)
    (hp : p ∉ complexCarrier A) : IsConnected (compactifiedPointSet p (carrier A)) := by
  have hc : IsConnected (invertPoint p '' circle A) :=
    (circle_connected A).image (invertPoint p)
      ((continuousOn_invertPoint p (carrier A) hp).mono (fun _ hq => Or.inl hq))
  have hr : IsConnected (range (invertedRayPath A p hp)) :=
    isConnected_range (invertedRayPath A p hp).continuous
  have ha : radialPoint A A.radius ∈ circle A := by
    change sqDist (radialPoint A A.radius) A.center = A.radius ^ 2
    exact radial_sqDist_self A A.radius
  have hm : ((invertPoint p '' circle A) ∩ range (invertedRayPath A p hp)).Nonempty := by
    refine ⟨invertPoint p (radialPoint A A.radius), ⟨_, ha, rfl⟩, ?_⟩
    exact ⟨1, Path.target _⟩
  have heq : (invertPoint p '' circle A) ∪ range (invertedRayPath A p hp) =
      compactifiedPointSet p (carrier A) := by
    rw [invertedRayPath_range]
    change (invertPoint p '' circle A) ∪ insert 0 (invertPoint p '' stem A) =
      insert 0 (invertPoint p '' (circle A ∪ stem A))
    rw [image_union]
    ext z
    simp only [mem_union, mem_insert_iff]
    tauto
  rw [← heq]
  exact IsConnected.union hm hc hr

theorem isConnected_compactified_arrangement {n : ℕ} (A : Fin n → Lollipop)
    (p : ℂ) (hp : p ∉ complexArrangement A) :
    IsConnected (compactifiedPointSet p (arrangement A)) := by
  refine ⟨⟨0, Or.inl rfl⟩, ?_⟩
  by_cases hn : 0 < n
  · have hu : compactifiedPointSet p (arrangement A) =
        ⋃ i, compactifiedPointSet p (carrier (A i)) := by
      ext z
      constructor
      · rintro (hz | ⟨q, hq, hqz⟩)
        · exact mem_iUnion.mpr ⟨⟨0, hn⟩, Or.inl hz⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
          exact mem_iUnion.mpr ⟨i, Or.inr ⟨q, hi, hqz⟩⟩
      · intro hz
        obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        rcases hi with hz | ⟨q, hq, hqz⟩
        · exact Or.inl hz
        · exact Or.inr ⟨q, mem_iUnion.mpr ⟨i, hq⟩, hqz⟩
    rw [hu]
    apply isPreconnected_iUnion ⟨0, mem_iInter.mpr (fun _ => Or.inl rfl)⟩
    intro i
    exact (isConnected_compactified_carrier (A i) p
      (notMem_complexCarrier_of_notMem_arrangement A p hp i)).isPreconnected
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    have hempty : arrangement A = ∅ := by ext q; simp [arrangement]
    rw [hempty, compactifiedPointSet_of_empty]
    exact isPreconnected_singleton

/-- Finite covers by connected pieces remain finite after inversion, with
one additional piece for the point at infinity. -/
theorem compactified_components_le_cover {k : ℕ} (p : ℂ) (S : Set Point)
    (hp : p ∉ pointComplex '' S) (C : Fin k → Set Point)
    (hpre : ∀ i, IsPreconnected (C i)) (hcover : (⋃ i, C i) = S) :
    Finite (ConnectedComponents (↥(compactifiedPointSet p S))) ∧
      Nat.card (ConnectedComponents (↥(compactifiedPointSet p S))) ≤ k + 1 := by
  let cover : Option (Fin k) → Set ℂ := fun i =>
    match i with
    | none => {0}
    | some j => invertPoint p '' C j
  have hsub (i : Fin k) : C i ⊆ S := by
    rw [← hcover]
    exact subset_iUnion C i
  have hpc (i : Option (Fin k)) : IsPreconnected (cover i) := by
    cases i with
    | none => exact isPreconnected_singleton
    | some j =>
      exact (hpre j).image (invertPoint p) ((continuousOn_invertPoint p S hp).mono (hsub j))
  have hc : compactifiedPointSet p S = ⋃ i : Option (Fin k), cover i := by
    ext z
    constructor
    · rintro (hz | ⟨q, hq, hqz⟩)
      · exact mem_iUnion.mpr ⟨none, hz⟩
      · rw [← hcover] at hq
        obtain ⟨i, hi⟩ := mem_iUnion.mp hq
        exact mem_iUnion.mpr ⟨some i, ⟨q, hi, hqz⟩⟩
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      cases i with
      | none => exact Or.inl hi
      | some j =>
        obtain ⟨q, hq, hqz⟩ := hi
        exact Or.inr ⟨q, hsub j hq, hqz⟩
  have h := finite_components_of_preconnected_cover (compactifiedPointSet p S) cover hpc hc
  exact ⟨h.1, by simpa using h.2⟩

/-- The actual compactified pair intersection has at most one more
component than the actual Euclidean intersection. -/
theorem compactified_pair_components_le {V : Type*} (A : V → Lollipop)
    (i j : V) (p : ℂ) (hp : p ∉ complexCarrier (A i)) :
    Finite (ConnectedComponents (↥(compactifiedPointSet p (carrier (A i)) ∩
      compactifiedPointSet p (carrier (A j))))) ∧
    Nat.card (ConnectedComponents (↥(compactifiedPointSet p (carrier (A i)) ∩
      compactifiedPointSet p (carrier (A j))))) ≤
      Nat.card (PairComponents (A i) (A j)) + 1 := by
  rw [compactifiedPointSet_inter]
  letI : Finite (PairComponents (A i) (A j)) := (pairComponents_bound A i j).1
  obtain ⟨C, hpre, _hne, hcover⟩ :=
    exists_finite_preconnected_component_cover (carrier (A i) ∩ carrier (A j))
  apply compactified_components_le_cover p _ _ C hpre hcover
  rintro ⟨q, hq, hqp⟩
  exact hp ⟨q, hq.1, hqp⟩

/-- Components of a finite union are covered by the components of its
members. The estimate needs no disjointness assumption. -/
theorem finite_components_iUnion {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (S : ι → Set X) (hfinite : ∀ i, Finite (ConnectedComponents (↥(S i)))) :
    Finite (ConnectedComponents (↥(⋃ i, S i))) ∧
      Nat.card (ConnectedComponents (↥(⋃ i, S i))) ≤
        ∑ i, Nat.card (ConnectedComponents (↥(S i))) := by
  letI (i : ι) := hfinite i
  letI (i : ι) := Fintype.ofFinite (ConnectedComponents (↥(S i)))
  let cover : (Σ i, ConnectedComponents (↥(S i))) → Set X := fun c => c.2.carrierIn
  have hcover : (⋃ i, S i) = ⋃ c, cover c := by
    simp only [cover, iUnion_sigma, ConnectedComponents.iUnion_carrierIn]
  have h := finite_components_of_preconnected_cover (⋃ i, S i) cover
    (fun c => c.2.isPreconnected_carrierIn) hcover
  refine ⟨h.1, ?_⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_sigma] using h.2

theorem compactified_components_le (p : ℂ) (S : Set Point)
    (hp : p ∉ pointComplex '' S) [Finite (ConnectedComponents (↥S))] :
    Finite (ConnectedComponents (↥(compactifiedPointSet p S))) ∧
      Nat.card (ConnectedComponents (↥(compactifiedPointSet p S))) ≤
        Nat.card (ConnectedComponents (↥S)) + 1 := by
  obtain ⟨C, hpre, _hne, hcover⟩ := exists_finite_preconnected_component_cover S
  exact compactified_components_le_cover p S hp C hpre hcover

/-- During insertion, one common infinity point suffices for the entire
old arrangement. The remaining pieces are covered by the actual Euclidean
pair intersections, so there is no extra charge per old lollipop. -/
theorem compactified_insertion_components_le {n : ℕ} (A : Fin n → Lollipop)
    (X : Lollipop) (p : ℂ) (hp : p ∉ complexCarrier X) :
    Finite (ConnectedComponents (↥(compactifiedPointSet p (carrier X) ∩
      compactifiedPointSet p (arrangement A)))) ∧
      Nat.card (ConnectedComponents (↥(compactifiedPointSet p (carrier X) ∩
        compactifiedPointSet p (arrangement A)))) ≤
        (∑ i : Fin n, Nat.card (PairComponents X (A i))) + 1 := by
  have hfinite (i : Fin n) : Finite (PairComponents X (A i)) := by
    exact (pairComponents_bound (fun b : Bool => cond b X (A i)) true false).1
  have hS : carrier X ∩ arrangement A = ⋃ i, carrier X ∩ carrier (A i) := by
    ext q
    simp only [arrangement, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hx, i, hi⟩
      exact ⟨i, hx, hi⟩
    · rintro ⟨i, hx, hi⟩
      exact ⟨hx, i, hi⟩
  have hu := finite_components_iUnion (fun i : Fin n => carrier X ∩ carrier (A i)) hfinite
  rw [← hS] at hu
  letI : Finite (ConnectedComponents (↥(carrier X ∩ arrangement A))) := hu.1
  have hpS : p ∉ pointComplex '' (carrier X ∩ arrangement A) := by
    rintro ⟨q, hq, hqp⟩
    exact hp ⟨q, hq.1, hqp⟩
  have hi := compactified_components_le p (carrier X ∩ arrangement A) hpS
  rw [compactifiedPointSet_inter]
  exact ⟨hi.1, hi.2.trans (Nat.add_le_add_right hu.2 1)⟩

end Lollipop.Geometry
