module

public import Lollipop.GeometryCompactifiedSets

@[expose] public section

noncomputable section

namespace Lollipop.Geometry

open Set Function Lollipop.PlaneTopology
open scoped Classical

theorem stem_arrangement_intersection_components_finite {n : ℕ}
    (A : Fin n → Lollipop) (X : Lollipop) :
    Finite (ConnectedComponents (↥(stem X ∩ arrangement A))) := by
  have hi (i : Fin n) : Finite (ConnectedComponents (↥(stem X ∩ carrier (A i)))) := by
    have h := finite_components_finite_union_preconnected
      (stem X ∩ circle (A i)) (stem X ∩ stem (A i)) (rayCircle_finite X (A i))
      (((convex_stem X).inter (convex_stem (A i))).isPreconnected)
    have heq : stem X ∩ carrier (A i) =
        (stem X ∩ circle (A i)) ∪ (stem X ∩ stem (A i)) := by
      change stem X ∩ (circle (A i) ∪ stem (A i)) = _
      exact Set.inter_union_distrib_left _ _ _
    rw [heq]
    exact h.1
  have hu := (finite_components_iUnion (fun i : Fin n => stem X ∩ carrier (A i)) hi).1
  have heq : stem X ∩ arrangement A = ⋃ i, stem X ∩ carrier (A i) := by
    ext q
    simp only [arrangement, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hx, i, hi⟩
      exact ⟨i, hx, hi⟩
    · rintro ⟨i, hx, hi⟩
      exact ⟨hx, i, hi⟩
  rw [heq]
  exact hu

theorem inverted_ray_arrangement_components_finite {n : ℕ} (A : Fin n → Lollipop)
    (X : Lollipop) (p : ℂ) (hp : p ∉ complexCarrier X) :
    Finite (ConnectedComponents (↥(compactifiedPointSet p (arrangement A) ∩
      range (invertedRayPath X p hp)))) := by
  rw [invertedRayPath_range]
  change Finite (ConnectedComponents (↥(compactifiedPointSet p (arrangement A) ∩
    compactifiedPointSet p (stem X))))
  rw [compactifiedPointSet_inter, inter_comm (arrangement A)]
  letI := stem_arrangement_intersection_components_finite A X
  apply (compactified_components_le p (stem X ∩ arrangement A) ?_).1
  rintro ⟨q, hq, hqp⟩
  exact hp ⟨q, Or.inr hq.1, hqp⟩

theorem circle_arrangement_intersection_finite {n : ℕ} (A : Fin n → Lollipop)
    (X : Lollipop) (hne : ∀ i, circle X ≠ circle (A i)) :
    (circle X ∩ arrangement A).Finite := by
  have hi (i : Fin n) : (circle X ∩ carrier (A i)).Finite := by
    have hcc : (circle X ∩ circle (A i)).Finite :=
      (circleCircle_finite_or_eq X (A i)).resolve_right (hne i)
    have hrc : (circle X ∩ stem (A i)).Finite := by
      simpa only [inter_comm] using rayCircle_finite (A i) X
    have heq : circle X ∩ carrier (A i) =
        (circle X ∩ circle (A i)) ∪ (circle X ∩ stem (A i)) := by
      change circle X ∩ (circle (A i) ∪ stem (A i)) = _
      exact Set.inter_union_distrib_left _ _ _
    rw [heq]
    exact hcc.union hrc
  have hu : (⋃ i, circle X ∩ carrier (A i)).Finite := Set.finite_iUnion hi
  have heq : circle X ∩ arrangement A = ⋃ i, circle X ∩ carrier (A i) := by
    ext q
    simp only [arrangement, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hx, i, hi⟩
      exact ⟨i, hx, hi⟩
    · rintro ⟨i, hx, hi⟩
      exact ⟨hx, i, hi⟩
  rw [heq]
  exact hu

/-- A coincident old circle contains the whole new semicircle. Otherwise
the semicircle meets every old carrier in a finite point set. -/
theorem inverted_semicircle_arrangement_components_finite {n : ℕ}
    (A : Fin n → Lollipop) (X : Lollipop) (p : ℂ) (hp : p ∉ complexCarrier X)
    (sign : ℝ) (hsign : sign ^ 2 = 1) :
    Finite (ConnectedComponents (↥(compactifiedPointSet p (arrangement A) ∩
      range (invertedSemicirclePath X p hp sign hsign)))) := by
  let γ := invertedSemicirclePath X p hp sign hsign
  by_cases heq : ∃ i, circle X = circle (A i)
  · obtain ⟨i, hi⟩ := heq
    have hsub : range γ ⊆ compactifiedPointSet p (arrangement A) := by
      rintro z ⟨t, rfl⟩
      right
      refine ⟨semicirclePoint X sign t, ?_, rfl⟩
      apply mem_iUnion.mpr
      refine ⟨i, Or.inl ?_⟩
      change semicirclePoint X sign t ∈ circle (A i)
      rw [← hi]
      exact semicirclePoint_mem_circle X hsign t
    have he : compactifiedPointSet p (arrangement A) ∩ range γ = range γ :=
      inter_eq_right.mpr hsub
    change Finite (ConnectedComponents (↥(compactifiedPointSet p (arrangement A) ∩ range γ)))
    rw [he]
    have hcover : range γ = ⋃ _ : Unit, range γ := by
      ext z
      constructor
      · intro hz
        exact mem_iUnion.mpr ⟨(), hz⟩
      · intro hz
        obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        exact hi
    exact (finite_components_of_preconnected_cover (range γ) (fun _ : Unit => range γ)
      (fun _ => (isConnected_range γ.continuous).isPreconnected) hcover).1
  · have hfin := circle_arrangement_intersection_finite A X (by simpa only [not_exists] using heq)
    have hsub : compactifiedPointSet p (arrangement A) ∩ range γ ⊆
        invertPoint p '' (circle X ∩ arrangement A) := by
      rintro z ⟨hzK, t, rfl⟩
      have hcircle := semicirclePoint_mem_circle X hsign t
      have hzero : γ t ≠ 0 :=
        invertPoint_ne_zero_of_mem p (carrier X) hp (Or.inl hcircle)
      rcases hzK with hz | ⟨q, hq, hqt⟩
      · exact False.elim (hzero hz)
      · have hqt' : q = semicirclePoint X sign t := invertPoint_injective p hqt
        exact ⟨semicirclePoint X sign t, ⟨hcircle, hqt' ▸ hq⟩, rfl⟩
    have hf : (compactifiedPointSet p (arrangement A) ∩ range γ).Finite :=
      (hfin.image (invertPoint p)).subset hsub
    letI : Finite (↥(compactifiedPointSet p (arrangement A) ∩ range γ)) := hf.to_subtype
    exact Finite.of_surjective ConnectedComponents.mk ConnectedComponents.surjective_coe

end Lollipop.Geometry
