module

public import Lollipop.GeometryPairCrossings
public import Lollipop.GeometryGraphBound

@[expose] public section

/-!
# The total geometric crossing bound

`totalCrossings` counts the actual intersections once for each unordered
pair of lollipops. Pairwise general position proves all these sets finite.
No absence-of-triple-points assumption is needed for this pairwise sum.
-/

namespace Lollipop.Geometry

open Finset
open scoped Classical

noncomputable def totalCrossings {n : ℕ} (A : Fin n → Lollipop) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then (carrier (A i) ∩ carrier (A j)).ncard else 0

/-- Sum a symmetric zero-diagonal integer matrix over strict upper pairs. -/
theorem symmetric_sum_eq_twice_upper {n : ℕ} (f : Fin n → Fin n → ℤ)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
      2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) := by
  have hpoint (i j : Fin n) : f i j =
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp only [ite_eq_left hij, ite_eq_right (not_lt_of_ge hij.le), add_zero]
    · subst j
      simp only [lt_self_iff_false, ite_false, hdiag, add_zero]
    · simp only [ite_eq_left hij, ite_eq_right (not_lt_of_ge hij.le), zero_add]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsymm j i]
  calc
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
        ∑ i : Fin n, ∑ j : Fin n,
          ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact hpoint i j
    _ = (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) := by
      simp only [Finset.sum_add_distrib]
    _ = 2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) := by
      rw [hswap]
      ring

theorem strict_pair_count (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ℤ) else 0) = n.choose 2 := by
  let f : Fin n → Fin n → ℤ := fun i j => if i = j then 0 else 1
  have hdiag (i : Fin n) : f i i = 0 := by simp [f]
  have hsymm (i j : Fin n) : f i j = f j i := by simp only [f, eq_comm]
  have htwice := symmetric_sum_eq_twice_upper f hsymm hdiag
  have hrow (i : Fin n) : (∑ j : Fin n, f i j) = (n : ℤ) - 1 := by
    calc
      (∑ j : Fin n, f i j) =
          (∑ j : Fin n, (1 : ℤ)) - (∑ j : Fin n, if i = j then (1 : ℤ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j <;> simp [f, hij]
      _ = (n : ℤ) - 1 := by simp
  have hfull : (∑ i : Fin n, ∑ j : Fin n, f i j) = (n : ℤ) * ((n : ℤ) - 1) := by
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hupper : (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ℤ) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · simp only [ite_eq_left hij, f, ite_eq_right (ne_of_lt hij)]
    · simp only [ite_eq_right hij]
  rw [hfull, hupper] at htwice
  have hchoose : (2 : ℤ) * (n.choose 2 : ℤ) + n = (n : ℤ) ^ 2 := by
    exact_mod_cast _root_.Lollipop.twice_choose_two_add n
  nlinarith only [htwice, hchoose]

theorem upper_pairWeight_eq_sigma {n : ℕ} (D E : SimpleGraph (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n,
      if i < j then _root_.Lollipop.pairWeight D E i j else 0) =
        (_root_.Lollipop.sigma D E : ℤ) := by
  have htwice := symmetric_sum_eq_twice_upper (_root_.Lollipop.pairWeight D E)
    (_root_.Lollipop.pairWeight_symm D E) (_root_.Lollipop.pairWeight_self D E)
  have henergy := _root_.Lollipop.energy_ones_eq_twice_sigma D E
  simp only [_root_.Lollipop.energy, _root_.Lollipop.bilinear, mul_one] at henergy
  linarith

/-- Sum the proved pair table and identify its indicator sums with the
ordinary edge counts of the two actual obstruction graphs. -/
theorem totalCrossings_le_graph_allowance {n : ℕ} (A : Fin n → Lollipop)
    (hgp : ∀ i j, i ≠ j → PairGeneralPosition (A i) (A j)) :
    totalCrossings A ≤ 4 * n.choose 2 +
      _root_.Lollipop.sigma (stemGraph A) (circleGraph A) := by
  let W := _root_.Lollipop.pairWeight (stemGraph A) (circleGraph A)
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
      exact (carrier_inter_pair_bound A i j (hgp i j (ne_of_lt hij))).2
    · simp only [ite_eq_right hij, le_refl]
  have hsplit (i j : Fin n) : (if i < j then 4 + W i j else 0) =
      4 * (if i < j then (1 : ℤ) else 0) + (if i < j then W i j else 0) := by
    by_cases hij : i < j <;> simp [hij]
  have hrhs : (∑ i : Fin n, ∑ j : Fin n, if i < j then 4 + W i j else 0) =
      4 * (n.choose 2 : ℤ) + (_root_.Lollipop.sigma (stemGraph A) (circleGraph A) : ℤ) := by
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [strict_pair_count, upper_pairWeight_eq_sigma]
  rw [hrhs] at hsum
  exact_mod_cast hsum

/-- The full all-n upper bound for the actual sum of geometric pair
intersections. The graph obstructions have already been proved for A. -/
theorem totalCrossings_le {n : ℕ} (A : Fin n → Lollipop)
    (hgp : ∀ i j, i ≠ j → PairGeneralPosition (A i) (A j)) :
    totalCrossings A ≤ 4 * n.choose 2 + _root_.Lollipop.graphBound n := by
  have hpairs := totalCrossings_le_graph_allowance A hgp
  have hgraph := geometric_obstruction_score_le A
  simpa only [Fintype.card_fin] using hpairs.trans (Nat.add_le_add_left hgraph _)

end Lollipop.Geometry
