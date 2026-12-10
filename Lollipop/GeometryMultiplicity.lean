module

public import Lollipop.GeometryTotalCrossings

@[expose] public section

namespace Lollipop.Geometry

open Finset

/-- Pair incidences at a point of multiplicity `s.card`. -/
theorem membership_pair_count {n : ℕ} (s : Finset (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ i ∈ s ∧ j ∈ s then (1 : ℤ) else 0) = (s.card.choose 2 : ℤ) := by
  classical
  let g : Fin n → ℤ := fun i => if i ∈ s then 1 else 0
  let f : Fin n → Fin n → ℤ := fun i j => if i = j then 0 else g i * g j
  have hs : (∑ i : Fin n, g i) = (s.card : ℤ) := by simp [g]
  have hsymm (i j : Fin n) : f i j = f j i := by
    simp only [f, eq_comm, mul_comm]
  have hdiag (i : Fin n) : f i i = 0 := by simp [f]
  have hpoint (i j : Fin n) :
      f i j = g i * g j - (if i = j then g i else 0) := by
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ s <;> simp [f, g, hi]
    · simp only [f, ite_eq_right hij, sub_zero]
  have hprod : (∑ i : Fin n, ∑ j : Fin n, g i * g j) =
      (∑ i : Fin n, g i) * (∑ j : Fin n, g j) := by
    rw [Finset.sum_mul_sum]
  have hdiagsum : (∑ i : Fin n, ∑ j : Fin n, if i = j then g i else 0) =
      ∑ i : Fin n, g i := by simp
  have hfull : (∑ i : Fin n, ∑ j : Fin n, f i j) =
      (s.card : ℤ) ^ 2 - s.card := by
    simp_rw [hpoint]
    simp only [Finset.sum_sub_distrib]
    rw [hprod, hdiagsum, hs]
    ring
  have hupper : (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ i ∈ s ∧ j ∈ s then (1 : ℤ) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
        simp [hij, ne_of_lt hij, hi, hj, f, g]
    · simp [hij]
  have htwice := symmetric_sum_eq_twice_upper f hsymm hdiag
  rw [hfull, hupper] at htwice
  have hchoose : (2 : ℤ) * (s.card.choose 2 : ℤ) + s.card = (s.card : ℤ) ^ 2 := by
    exact_mod_cast _root_.Lollipop.twice_choose_two_add s.card
  linarith

theorem membership_pair_count_nat {n : ℕ} (s : Finset (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ i ∈ s ∧ j ∈ s then (1 : ℕ) else 0) = s.card.choose 2 := by
  exact_mod_cast membership_pair_count s

theorem choose_two_eq_sub_one_of_le_two (k : ℕ) (hpos : 1 ≤ k) (hle : k ≤ 2) :
    k.choose 2 = k - 1 := by
  interval_cases k <;> norm_num

theorem sub_one_le_choose_two (k : ℕ) : k - 1 ≤ k.choose 2 := by
  by_cases hk : k ≤ 1
  · omega
  · have hchoose := _root_.Lollipop.twice_choose_two_add k
    have h1 : 1 ≤ k := by omega
    have h2 : 2 ≤ k := by omega
    have hsub1 : k - 1 + 1 = k := Nat.sub_add_cancel h1
    have hsub2 : k - 2 + 2 = k := Nat.sub_add_cancel h2
    have hp : 0 ≤ (k - 1) * (k - 2) := Nat.zero_le _
    nlinarith

end Lollipop.Geometry
