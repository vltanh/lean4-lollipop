module

public import Lollipop.Definitions
public import Lollipop.IntegerFormula
public import Lollipop.Transfers

@[expose] public section

/-!
# The bound on at most four types

On four types, a `K₄`-free first graph has a missing edge.  That pair has
weight at most one; every other pair has weight at most three.  The exact
four-cluster arithmetic therefore applies after one of six reorderings.
The smaller cardinalities are the same bound with zero-sized clusters.

The argument uses equivalences and finite sums to handle an arbitrary
finite vertex type.  There is no assumption that its vertices already
come with a particular numbering.
-/

namespace Lollipop

open Finset
open scoped BigOperators

variable {V U : Type*}

private theorem int_cluster_bound (a b c d : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) {n : ℕ}
    (hsum : a + b + c + d = (n : ℤ)) :
    a * b + 3 * (a * c + a * d + b * c + b * d + c * d) ≤
      (graphBound n : ℤ) := by
  have hsumInt : (a.toNat : ℤ) + b.toNat + c.toNat + d.toNat = (n : ℤ) := by
    simpa only [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb,
      Int.toNat_of_nonneg hc, Int.toNat_of_nonneg hd] using hsum
  have hsumNat : a.toNat + b.toNat + c.toNat + d.toNat = n := by
    exact_mod_cast hsumInt
  have hbound := clusterScore_le_graphBound_of_sum hsumNat
  have hboundInt : (clusterScore a.toNat b.toNat c.toNat d.toNat : ℤ) ≤
      (graphBound n : ℤ) := by exact_mod_cast hbound
  simpa only [clusterScore, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb,
    Int.toNat_of_nonneg hc, Int.toNat_of_nonneg hd] using hboundInt

private theorem weighted_coefficient_le (w c x y : ℤ)
    (hw : w ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    w * x * y ≤ c * x * y :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hx) hy

private theorem term_le_three (D E : SimpleGraph V) (m : V → ℤ)
    (hm : ∀ x, 0 ≤ m x) (x y : V) :
    pairWeight D E x y * m x * m y ≤ 3 * m x * m y :=
  weighted_coefficient_le _ _ _ _ (pairWeight_le_three D E x y) (hm x) (hm y)

private theorem term_le_one (D E : SimpleGraph V) (m : V → ℤ)
    (hm : ∀ x, 0 ≤ m x) (x y : V) (hxy : ¬ D.Adj x y) :
    pairWeight D E x y * m x * m y ≤ m x * m y := by
  classical
  have hw : pairWeight D E x y ≤ 1 := by
    simp only [pairWeight, hxy, ite_false, false_and]
    split_ifs <;> norm_num
  simpa only [one_mul] using weighted_coefficient_le _ 1 _ _ hw (hm x) (hm y)

private theorem energy_fin_two (D E : SimpleGraph (Fin 2)) (m : Fin 2 → ℤ) :
    energy (pairWeight D E) m = 2 * (pairWeight D E 0 1 * m 0 * m 1) := by
  unfold energy bilinear
  simp only [Fin.sum_univ_two, pairWeight_self, zero_mul, zero_add, add_zero]
  rw [pairWeight_symm D E 1 0]
  ring

private theorem energy_fin_three (D E : SimpleGraph (Fin 3)) (m : Fin 3 → ℤ) :
    energy (pairWeight D E) m =
      2 * (pairWeight D E 0 1 * m 0 * m 1 +
        pairWeight D E 0 2 * m 0 * m 2 +
        pairWeight D E 1 2 * m 1 * m 2) := by
  unfold energy bilinear
  simp only [Fin.sum_univ_three, pairWeight_self, zero_mul, zero_add, add_zero]
  rw [pairWeight_symm D E 1 0, pairWeight_symm D E 2 0,
    pairWeight_symm D E 2 1]
  ring

private theorem energy_fin_four (D E : SimpleGraph (Fin 4)) (m : Fin 4 → ℤ) :
    energy (pairWeight D E) m =
      2 * (pairWeight D E 0 1 * m 0 * m 1 +
        pairWeight D E 0 2 * m 0 * m 2 +
        pairWeight D E 0 3 * m 0 * m 3 +
        pairWeight D E 1 2 * m 1 * m 2 +
        pairWeight D E 1 3 * m 1 * m 3 +
        pairWeight D E 2 3 * m 2 * m 3) := by
  unfold energy bilinear
  simp only [Fin.sum_univ_four, pairWeight_self, zero_mul, zero_add, add_zero]
  rw [pairWeight_symm D E 1 0, pairWeight_symm D E 2 0,
    pairWeight_symm D E 3 0, pairWeight_symm D E 2 1,
    pairWeight_symm D E 3 1, pairWeight_symm D E 3 2]
  ring

private theorem bound_fin_zero (D E : SimpleGraph (Fin 0)) (m : Fin 0 → ℤ)
    (n : ℕ) : energy (pairWeight D E) m ≤ 2 * (graphBound n : ℤ) := by
  simp only [energy, bilinear, Fintype.sum_empty]
  positivity

private theorem bound_fin_one (D E : SimpleGraph (Fin 1)) (m : Fin 1 → ℤ)
    (n : ℕ) : energy (pairWeight D E) m ≤ 2 * (graphBound n : ℤ) := by
  simp only [energy, bilinear, Fin.sum_univ_one, pairWeight_self, zero_mul]
  positivity

private theorem bound_fin_two (D E : SimpleGraph (Fin 2)) (m : Fin 2 → ℤ)
    (hm : ∀ x, 0 ≤ m x) {n : ℕ} (hsum : ∑ x, m x = (n : ℤ)) :
    energy (pairWeight D E) m ≤ 2 * (graphBound n : ℤ) := by
  have hs : m 0 + m 1 = (n : ℤ) := by
    simpa only [Fin.sum_univ_two] using hsum
  have hq := int_cluster_bound (m 0) 0 (m 1) 0 (hm 0) (by norm_num)
    (hm 1) (by norm_num) (by simpa only [zero_add, add_zero] using hs)
  have he := energy_fin_two D E m
  have ht := term_le_three D E m hm 0 1
  nlinarith only [hq, he, ht]

private theorem bound_fin_three (D E : SimpleGraph (Fin 3)) (m : Fin 3 → ℤ)
    (hm : ∀ x, 0 ≤ m x) {n : ℕ} (hsum : ∑ x, m x = (n : ℤ)) :
    energy (pairWeight D E) m ≤ 2 * (graphBound n : ℤ) := by
  have hs : m 0 + m 1 + m 2 = (n : ℤ) := by
    simpa only [Fin.sum_univ_three] using hsum
  have hq := int_cluster_bound 0 (m 0) (m 1) (m 2) (by norm_num)
    (hm 0) (hm 1) (hm 2) (by simpa only [zero_add] using hs)
  have he := energy_fin_three D E m
  have h01 := term_le_three D E m hm 0 1
  have h02 := term_le_three D E m hm 0 2
  have h12 := term_le_three D E m hm 1 2
  nlinarith only [hq, he, h01, h02, h12]

private theorem missing_edge_fin_four (D : SimpleGraph (Fin 4))
    (hD : D.CliqueFree 4) :
    ¬ D.Adj 0 1 ∨ ¬ D.Adj 0 2 ∨ ¬ D.Adj 0 3 ∨
      ¬ D.Adj 1 2 ∨ ¬ D.Adj 1 3 ∨ ¬ D.Adj 2 3 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := h
  apply hD Finset.univ
  refine ⟨?_, by simp⟩
  intro x _ y _ hxy
  fin_cases x <;> fin_cases y
  · exact (hxy rfl).elim
  · exact h01
  · exact h02
  · exact h03
  · exact h01.symm
  · exact (hxy rfl).elim
  · exact h12
  · exact h13
  · exact h02.symm
  · exact h12.symm
  · exact (hxy rfl).elim
  · exact h23
  · exact h03.symm
  · exact h13.symm
  · exact h23.symm
  · exact (hxy rfl).elim

private theorem bound_fin_four (D E : SimpleGraph (Fin 4))
    (hD : D.CliqueFree 4) (m : Fin 4 → ℤ) (hm : ∀ x, 0 ≤ m x)
    {n : ℕ} (hsum : ∑ x, m x = (n : ℤ)) :
    energy (pairWeight D E) m ≤ 2 * (graphBound n : ℤ) := by
  have hs : m 0 + m 1 + m 2 + m 3 = (n : ℤ) := by
    simpa only [Fin.sum_univ_four] using hsum
  have he := energy_fin_four D E m
  have h01 := term_le_three D E m hm 0 1
  have h02 := term_le_three D E m hm 0 2
  have h03 := term_le_three D E m hm 0 3
  have h12 := term_le_three D E m hm 1 2
  have h13 := term_le_three D E m hm 1 3
  have h23 := term_le_three D E m hm 2 3
  rcases missing_edge_fin_four D hD with h | h | h | h | h | h
  · have hex := term_le_one D E m hm 0 1 h
    have hq := int_cluster_bound (m 0) (m 1) (m 2) (m 3)
      (hm 0) (hm 1) (hm 2) (hm 3) hs
    nlinarith only [he, hex, h02, h03, h12, h13, h23, hq]
  · have hex := term_le_one D E m hm 0 2 h
    have hq := int_cluster_bound (m 0) (m 2) (m 1) (m 3)
      (hm 0) (hm 2) (hm 1) (hm 3) (by linarith only [hs])
    nlinarith only [he, h01, hex, h03, h12, h13, h23, hq]
  · have hex := term_le_one D E m hm 0 3 h
    have hq := int_cluster_bound (m 0) (m 3) (m 1) (m 2)
      (hm 0) (hm 3) (hm 1) (hm 2) (by linarith only [hs])
    nlinarith only [he, h01, h02, hex, h12, h13, h23, hq]
  · have hex := term_le_one D E m hm 1 2 h
    have hq := int_cluster_bound (m 1) (m 2) (m 0) (m 3)
      (hm 1) (hm 2) (hm 0) (hm 3) (by linarith only [hs])
    nlinarith only [he, h01, h02, h03, hex, h13, h23, hq]
  · have hex := term_le_one D E m hm 1 3 h
    have hq := int_cluster_bound (m 1) (m 3) (m 0) (m 2)
      (hm 1) (hm 3) (hm 0) (hm 2) (by linarith only [hs])
    nlinarith only [he, h01, h02, h03, h12, hex, h23, hq]
  · have hex := term_le_one D E m hm 2 3 h
    have hq := int_cluster_bound (m 2) (m 3) (m 0) (m 1)
      (hm 2) (hm 3) (hm 0) (hm 1) (by linarith only [hs])
    nlinarith only [he, h01, h02, h03, h12, h13, hex, hq]

private theorem cliqueFree_comap_equiv (D : SimpleGraph V) (e : U ≃ V)
    (hD : D.CliqueFree 4) : (D.comap e).CliqueFree 4 := by
  classical
  intro s hs
  apply hD (s.map e.toEmbedding)
  refine ⟨?_, by simpa only [Finset.card_map] using hs.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  have hij : i ≠ j := fun h => hxy (congrArg e h)
  exact hs.isClique hi hj hij

private theorem pairWeight_comap (D E : SimpleGraph V) (f : U → V) (x y : U) :
    pairWeight (D.comap f) (E.comap f) x y = pairWeight D E (f x) (f y) := by
  classical
  simp only [pairWeight, SimpleGraph.comap_adj]

private theorem energy_comap_equiv [Fintype V] [Fintype U]
    (D E : SimpleGraph V) (e : U ≃ V) (m : V → ℤ) :
    energy (pairWeight (D.comap e) (E.comap e)) (fun i => m (e i)) =
      energy (pairWeight D E) m := by
  classical
  simp only [energy, bilinear, pairWeight_comap]
  calc
    (∑ i : U, ∑ j : U, pairWeight D E (e i) (e j) * m (e i) * m (e j)) =
        ∑ i : U, ∑ y : V, pairWeight D E (e i) y * m (e i) * m y := by
      apply Finset.sum_congr rfl
      intro i _
      exact e.sum_comp (fun y => pairWeight D E (e i) y * m (e i) * m y)
    _ = ∑ x : V, ∑ y : V, pairWeight D E x y * m x * m y :=
      e.sum_comp (fun x => ∑ y : V, pairWeight D E x y * m x * m y)

/-- Any nonnegative integral weighting on at most four vertices obeys the
sharp bound as soon as the first graph is `K₄`-free.  No condition on the
second graph is needed at this cardinality. -/
theorem small_support_bound [Fintype V] (D E : SimpleGraph V)
    (hD : D.CliqueFree 4) (hcard : Fintype.card V ≤ 4)
    (m : V → ℤ) (hm : ∀ x, 0 ≤ m x) {n : ℕ}
    (hsum : ∑ x, m x = (n : ℤ)) :
    energy (pairWeight D E) m ≤ 2 * (graphBound n : ℤ) := by
  classical
  generalize hk : Fintype.card V = k at hcard
  let e : Fin k ≃ V := (Fintype.equivFinOfCardEq hk).symm
  let D' := D.comap e
  let E' := E.comap e
  let m' : Fin k → ℤ := fun i => m (e i)
  have hD' : D'.CliqueFree 4 := cliqueFree_comap_equiv D e hD
  have hm' : ∀ i, 0 ≤ m' i := fun i => hm (e i)
  have hs' : ∑ i, m' i = (n : ℤ) := (e.sum_comp m).trans hsum
  have he : energy (pairWeight D' E') m' = energy (pairWeight D E) m :=
    energy_comap_equiv D E e m
  have hbound : energy (pairWeight D' E') m' ≤ 2 * (graphBound n : ℤ) := by
    interval_cases k
    · exact bound_fin_zero D' E' m' n
    · exact bound_fin_one D' E' m' n
    · exact bound_fin_two D' E' m' hm' hs'
    · exact bound_fin_three D' E' m' hm' hs'
    · exact bound_fin_four D' E' hD' m' hm' hs'
  rwa [he] at hbound

end Lollipop
