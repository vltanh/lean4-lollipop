module

public import Lollipop.GeometryTotalCrossings
public import Lollipop.GeometryFinitePairCrossings

@[expose] public section

/-!
# Total crossing bound without general position

Only finiteness of each actual pair intersection is required. Tangencies,
multiple intersections and anchor coincidences are all allowed.
-/

namespace Lollipop.Geometry

open Finset
open scoped Classical

theorem finite_totalCrossings_le_graph_allowance {n : ℕ} (A : Fin n → Lollipop)
    (hfinite : ∀ i j, i ≠ j → (carrier (A i) ∩ carrier (A j)).Finite) :
    totalCrossings A ≤ 4 * n.choose 2 +
      _root_.Lollipop.sigma (stemGraph A) (closedCircleGraph A) := by
  let W := _root_.Lollipop.pairWeight (stemGraph A) (closedCircleGraph A)
  have hsum : (totalCrossings A : ℤ) ≤
      ∑ i : Fin n, ∑ j : Fin n, if i < j then 4 + W i j else 0 := by
    unfold totalCrossings
    push_cast
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i < j
    · simp only [ite_eq_left hij]
      exact finite_carrier_inter_pair_bound A i j (hfinite i j (ne_of_lt hij))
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

theorem finite_totalCrossings_le {n : ℕ} (A : Fin n → Lollipop)
    (hfinite : ∀ i j, i ≠ j → (carrier (A i) ∩ carrier (A j)).Finite) :
    totalCrossings A ≤ 4 * n.choose 2 + _root_.Lollipop.graphBound n := by
  have hpairs := finite_totalCrossings_le_graph_allowance A hfinite
  have hgraph := geometric_closed_obstruction_score_le A
  simpa only [Fintype.card_fin] using hpairs.trans (Nat.add_le_add_left hgraph _)

end Lollipop.Geometry
