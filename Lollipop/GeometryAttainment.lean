module

public import Lollipop.GeometryClusterConstruction
public import Lollipop.GeometryTotalCrossings
public import Lollipop.GraphAttainment

@[expose] public section

noncomputable section

namespace Lollipop.Geometry

open Finset
open scoped Classical

theorem template_pair_count (i j : Fin 4) :
    (if i = j then (4 : ℤ)
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 5 else 7) =
        4 + _root_.Lollipop.pairWeight
          _root_.Lollipop.clusterTemplateLeft _root_.Lollipop.clusterTemplateRight i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [_root_.Lollipop.pairWeight, _root_.Lollipop.clusterTemplateLeft,
      _root_.Lollipop.clusterTemplateRight, _root_.Lollipop.clusterMergeColor,
      SimpleGraph.comap_adj, SimpleGraph.top_adj]

theorem cluster_table_total {n : ℕ} (A : Fin n → Lollipop) (c : Fin n → Fin 4)
    (hc : ∀ i j, i ≠ j →
      (carrier (A i) ∩ carrier (A j)).encard =
        if c i = c j then 4
        else if (c i = 0 ∧ c j = 1) ∨ (c i = 1 ∧ c j = 0) then 5 else 7) :
    totalCrossings A = 4 * n.choose 2 +
      _root_.Lollipop.sigma (_root_.Lollipop.clusterTemplateLeft.comap c)
        (_root_.Lollipop.clusterTemplateRight.comap c) := by
  let D := _root_.Lollipop.clusterTemplateLeft.comap c
  let E := _root_.Lollipop.clusterTemplateRight.comap c
  let W := _root_.Lollipop.pairWeight D E
  have hweight (i j : Fin n) : W i j =
      _root_.Lollipop.pairWeight _root_.Lollipop.clusterTemplateLeft
        _root_.Lollipop.clusterTemplateRight (c i) (c j) := by
    simp only [W, D, E, _root_.Lollipop.pairWeight, SimpleGraph.comap_adj]
  have hcount (i j : Fin n) (hij : i ≠ j) :
      ((carrier (A i) ∩ carrier (A j)).ncard : ℤ) = 4 + W i j := by
    have heq := congrArg ENat.toNat (hc i j hij)
    have hnat : (carrier (A i) ∩ carrier (A j)).ncard =
        if c i = c j then 4
        else if (c i = 0 ∧ c j = 1) ∨ (c i = 1 ∧ c j = 0) then 5 else 7 := by
      simpa [Set.ncard_def] using heq
    rw [hweight, ← template_pair_count]
    exact_mod_cast hnat
  have hsum : (totalCrossings A : ℤ) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then 4 + W i j else 0 := by
    unfold totalCrossings
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · simp only [if_pos hij]
      exact hcount i j (ne_of_lt hij)
    · simp only [if_neg hij]
  have hsplit (i j : Fin n) : (if i < j then 4 + W i j else 0) =
      4 * (if i < j then (1 : ℤ) else 0) + (if i < j then W i j else 0) := by
    by_cases hij : i < j <;> simp [hij]
  have hrhs : (∑ i : Fin n, ∑ j : Fin n, if i < j then 4 + W i j else 0) =
      4 * (n.choose 2 : ℤ) + (_root_.Lollipop.sigma D E : ℤ) := by
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [strict_pair_count, upper_pairWeight_eq_sigma]
  rw [hrhs] at hsum
  exact_mod_cast hsum

/-- Genuine Euclidean attainment of the all-n crossing allowance. The
arrangements have finite pair intersections, no triple points, and both
circle cut points lie off every other carrier. -/
theorem exists_arrangement_attaining_crossing_allowance (n : ℕ) :
    ∃ A : Fin n → Lollipop, NoTripleCarriers A ∧ AntipodesAvoid A ∧
      (∀ i j, i ≠ j → radialPoint (A i) (A i).radius ∉ carrier (A j)) ∧
      (∀ i j, i ≠ j → (carrier (A i) ∩ carrier (A j)).Finite) ∧
      totalCrossings A = 4 * n.choose 2 + _root_.Lollipop.graphBound n := by
  classical
  obtain ⟨a, b, c, d, hsum, hscore⟩ := _root_.Lollipop.exists_clusterScore_eq_graphBound n
  let w : Fin 4 → ℕ := ![a, b, c, d]
  have hcard : Fintype.card (_root_.Lollipop.ClusterVertex w) = n := by
    rw [_root_.Lollipop.clusterVertex_card]
    simpa [w] using hsum
  let e : Fin n ≃ _root_.Lollipop.ClusterVertex w :=
    (Fintype.equivFinOfCardEq hcard).symm
  let color : Fin n → Fin 4 := fun i => (e i).1
  obtain ⟨A, htriple, hanti, hanchor, hcount⟩ := exists_cluster_arrangement n color
  refine ⟨A, htriple, hanti, hanchor, ?_, ?_⟩
  · intro i j hij
    apply Set.finite_of_encard_le_coe (k := 7)
    rw [hcount i j hij]
    split_ifs <;> norm_num
  · have htotal := cluster_table_total A color hcount
    have hsig : _root_.Lollipop.sigma
        (_root_.Lollipop.clusterTemplateLeft.comap color)
        (_root_.Lollipop.clusterTemplateRight.comap color) =
          _root_.Lollipop.graphBound n := by
      change _root_.Lollipop.sigma ((_root_.Lollipop.clusterLeft w).comap e)
        ((_root_.Lollipop.clusterRight w).comap e) = _
      rw [_root_.Lollipop.sigma_relabel, _root_.Lollipop.cluster_sigma]
      simpa [w] using hscore
    exact htotal.trans (congrArg (4 * n.choose 2 + ·) hsig)

end Lollipop.Geometry
