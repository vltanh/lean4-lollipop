module

public import Lollipop.GeometryArcIncidence

@[expose] public section

noncomputable section

/-!
# Ordinary vertices of the compactified geometric network

The inverse image of every vertex other than infinity is an actual point of
the original arrangement. The anchor and antipode incidence sums are counted
without assuming that these points are distinct across different lollipops.
-/

namespace Lollipop.Geometry

open Set Function Lollipop.PlaneTopology
open scoped BigOperators Classical unitInterval

def uncompactPoint (p z : ℂ) : Point := pointComplex.symm (p + z⁻¹)

theorem invert_uncompact (p z : ℂ) : invertPoint p (uncompactPoint p z) = z := by
  simp [invertPoint, uncompactPoint]

theorem uncompact_invert (p : ℂ) (q : Point) : uncompactPoint p (invertPoint p q) = q := by
  simp [invertPoint, uncompactPoint]

theorem uncompactPoint_injective (p : ℂ) : Injective (uncompactPoint p) := by
  intro z w h
  have h' := congrArg (invertPoint p) h
  simpa only [invert_uncompact] using h'

theorem pointComplex_ne_of_mem_arrangement {n : ℕ} (A : Fin n → Lollipop)
    (p : ℂ) (hp : p ∉ complexArrangement A) {q : Point} (hq : q ∈ arrangement A) :
    pointComplex q ≠ p := fun h => hp ⟨q, hq, h⟩

theorem anchor_mem_carrier (A : Lollipop) : radialPoint A A.radius ∈ carrier A :=
  Or.inr ⟨A.radius, le_rfl, rfl⟩

theorem antipode_mem_carrier (A : Lollipop) : radialPoint A (-A.radius) ∈ carrier A := by
  left
  change sqDist (radialPoint A (-A.radius)) A.center = A.radius ^ 2
  rw [sqDist_radialPoint_self]
  ring

namespace RegionVertices

variable {n : ℕ} (A : Fin n → Lollipop) (p : ℂ) (hp : p ∉ complexArrangement A)
  (C : (compactifiedArcFamily A p hp).Cuts)

abbrev Ordinary := {v : C.Vertex // v.val ≠ 0}

def ordinaryPoint (v : Ordinary A p hp C) : Point := uncompactPoint p v.val.val

theorem ordinaryPoint_injective : Injective (ordinaryPoint A p hp C) := by
  intro v w h
  apply Subtype.ext
  apply Subtype.ext
  exact uncompactPoint_injective p h

theorem ordinaryPoint_ne_p (v : Ordinary A p hp C) :
    pointComplex (ordinaryPoint A p hp C v) ≠ p := by
  intro h
  have hz : invertPoint p (ordinaryPoint A p hp C v) = 0 := by
    simp only [invertPoint, h, sub_self, inv_zero]
  rw [ordinaryPoint, invert_uncompact] at hz
  exact v.property hz

theorem ordinaryPoint_mem_arrangement (hn : 0 < n) (v : Ordinary A p hp C) :
    ordinaryPoint A p hp C v ∈ arrangement A := by
  have hv := C.vertexSet_subset_support v.val.property
  rw [compactifiedArcFamily_support_points hn A p hp] at hv
  rcases hv with hz | ⟨q, hq, hqv⟩
  · exact (v.property hz).elim
  · have heq : ordinaryPoint A p hp C v = q := by
      change uncompactPoint p v.val.val = q
      rw [← hqv, uncompact_invert]
    exact heq.symm ▸ hq

def infinityVertex (hn : 0 < n) : C.Vertex := C.vertex (⟨0, hn⟩, 2) 0

theorem infinityVertex_val (hn : 0 < n) : (infinityVertex A p hp C hn).val = 0 := by
  rw [infinityVertex, C.vertex_first_val]
  rfl

noncomputable def ordinaryEquivNe (hn : 0 < n) :
    {v : C.Vertex // v ≠ infinityVertex A p hp C hn} ≃ Ordinary A p hp C :=
  Equiv.subtypeEquivRight (fun v => by
    constructor
    · intro hv hz
      exact hv (Subtype.ext (hz.trans (infinityVertex_val A p hp C hn).symm))
    · intro hv hz
      apply hv
      rw [hz]
      exact infinityVertex_val A p hp C hn)

theorem vertex_card (hn : 0 < n) :
    C.vertexSet.ncard = Fintype.card (Ordinary A p hp C) + 1 := by
  rw [← Nat.card_coe_set_eq]
  have h : Nat.card C.Vertex =
      Nat.card {v : C.Vertex // v ≠ infinityVertex A p hp C hn} + 1 := by
    rw [← Finite.card_option]
    exact Nat.card_congr (Equiv.optionSubtypeNe (infinityVertex A p hp C hn)).symm
  rw [Nat.card_congr (ordinaryEquivNe A p hp C hn)] at h
  simpa only [Nat.card_eq_fintype_card] using h

theorem sum_vertices (hn : 0 < n) (f : C.Vertex → ℕ) :
    (∑ v : C.Vertex, f v) = f (infinityVertex A p hp C hn) +
      ∑ v : Ordinary A p hp C, f v.val := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (infinityVertex A p hp C hn)]
  congr 1
  exact (ordinaryEquivNe A p hp C hn).sum_comp (fun v => f v.val)

theorem exists_ordinary_anchor (i : Fin n) :
    ∃ v : Ordinary A p hp C,
      ordinaryPoint A p hp C v = radialPoint (A i) (A i).radius := by
  let w : C.Vertex := C.vertex (i, 0) 0
  have hw : w.val = invertPoint p (radialPoint (A i) (A i).radius) := by
    rw [C.vertex_first_val]
    rfl
  have hq : pointComplex (radialPoint (A i) (A i).radius) ≠ p :=
    pointComplex_ne_of_mem_arrangement A p hp
      (mem_iUnion.mpr ⟨i, anchor_mem_carrier (A i)⟩)
  have hw₀ : w.val ≠ 0 := by
    rw [hw]
    exact invertPoint_ne_zero p _ hq
  refine ⟨⟨w, hw₀⟩, ?_⟩
  change uncompactPoint p w.val = _
  rw [hw, uncompact_invert]

theorem exists_ordinary_antipode (i : Fin n) :
    ∃ v : Ordinary A p hp C,
      ordinaryPoint A p hp C v = radialPoint (A i) (-(A i).radius) := by
  let w : C.Vertex := C.vertex (i, 0) (Fin.last (C.size (i, 0)))
  have hw : w.val = invertPoint p (radialPoint (A i) (-(A i).radius)) := by
    rw [C.vertex_last_val]
    rfl
  have hq : pointComplex (radialPoint (A i) (-(A i).radius)) ≠ p :=
    pointComplex_ne_of_mem_arrangement A p hp
      (mem_iUnion.mpr ⟨i, antipode_mem_carrier (A i)⟩)
  have hw₀ : w.val ≠ 0 := by
    rw [hw]
    exact invertPoint_ne_zero p _ hq
  refine ⟨⟨w, hw₀⟩, ?_⟩
  change uncompactPoint p w.val = _
  rw [hw, uncompact_invert]

theorem sum_point_incidence (q : Fin n → Point)
    (hq : ∀ i, ∃ v : Ordinary A p hp C, ordinaryPoint A p hp C v = q i) :
    (∑ v : Ordinary A p hp C,
      Nat.card {i : Fin n // ordinaryPoint A p hp C v = q i}) = n := by
  classical
  simp_rw [← sum_indicator_eq_natCard]
  rw [Finset.sum_comm]
  have hone (i : Fin n) :
      (∑ v : Ordinary A p hp C, if ordinaryPoint A p hp C v = q i then 1 else 0) = 1 := by
    obtain ⟨v, hv⟩ := hq i
    have heq (w : Ordinary A p hp C) :
        ordinaryPoint A p hp C w = q i ↔ w = v := by
      rw [← hv]
      exact (ordinaryPoint_injective A p hp C).eq_iff
    simp_rw [heq]
    simp
  simp_rw [hone]
  simp

theorem sum_anchor_incidence :
    (∑ v : Ordinary A p hp C,
      Nat.card {i : Fin n // ordinaryPoint A p hp C v = radialPoint (A i) (A i).radius}) = n :=
  sum_point_incidence A p hp C _ (exists_ordinary_anchor A p hp C)

theorem sum_antipode_incidence :
    (∑ v : Ordinary A p hp C,
      Nat.card {i : Fin n // ordinaryPoint A p hp C v = radialPoint (A i) (-(A i).radius)}) = n :=
  sum_point_incidence A p hp C _ (exists_ordinary_antipode A p hp C)

theorem carrier_degree_pos (hn : 0 < n) (v : Ordinary A p hp C) :
    0 < Nat.card {i : Fin n // ordinaryPoint A p hp C v ∈ carrier (A i)} := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ordinaryPoint_mem_arrangement A p hp C hn v)
  exact Nat.card_pos_iff.mpr ⟨⟨⟨i, hi⟩⟩, inferInstance⟩

/-- For an arbitrary finite-intersection arrangement, the exact contribution
of an ordinary multiple vertex is its number of incident lollipops minus one. -/
theorem region_incidence_formula (hn : 0 < n) :
    Nat.card (ConnectedComponents (↥((compactifiedArcFamily A p hp).supportᶜ))) =
      n + 1 + ∑ v : Ordinary A p hp C,
        (Nat.card {i : Fin n // ordinaryPoint A p hp C v ∈ carrier (A i)} - 1) := by
  have he := C.euler_incidence (compactifiedCuts_connected hn A p hp C)
  rw [vertex_card A p hp C hn] at he
  rw [sum_vertices A p hp C hn] at he
  have hz :
      Nat.card {e : Fin n × Fin 3 //
        (infinityVertex A p hp C hn).val ∈ range ((compactifiedArcFamily A p hp).arc e)} = n := by
    rw [infinityVertex_val]
    exact compactified_arc_multiplicity_zero A p hp
  rw [hz] at he
  have hm (v : Ordinary A p hp C) :
      Nat.card {e : Fin n × Fin 3 // v.val.val ∈ range ((compactifiedArcFamily A p hp).arc e)} =
        Nat.card {i : Fin n // ordinaryPoint A p hp C v ∈ carrier (A i)} +
        2 * Nat.card {i : Fin n // ordinaryPoint A p hp C v = radialPoint (A i) (A i).radius} +
        Nat.card {i : Fin n // ordinaryPoint A p hp C v = radialPoint (A i) (-(A i).radius)} := by
    have h := compactified_arc_multiplicity A p hp (ordinaryPoint A p hp C v)
      (ordinaryPoint_ne_p A p hp C v)
    simpa only [ordinaryPoint, invert_uncompact] using h
  simp_rw [hm] at he
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_anchor_incidence A p hp C, sum_antipode_incidence A p hp C] at he
  simp only [Fintype.card_prod, Fintype.card_fin] at he
  have hsum :
      (∑ v : Ordinary A p hp C,
        Nat.card {i : Fin n // ordinaryPoint A p hp C v ∈ carrier (A i)}) =
      Fintype.card (Ordinary A p hp C) +
        ∑ v : Ordinary A p hp C,
          (Nat.card {i : Fin n // ordinaryPoint A p hp C v ∈ carrier (A i)} - 1) := by
    calc
      _ = ∑ v : Ordinary A p hp C,
          (1 + (Nat.card {i : Fin n // ordinaryPoint A p hp C v ∈ carrier (A i)} - 1)) := by
        apply Finset.sum_congr rfl
        intro v _
        have := carrier_degree_pos A p hp C hn v
        omega
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, mul_one]
  rw [hsum] at he
  omega

end RegionVertices
end Lollipop.Geometry
