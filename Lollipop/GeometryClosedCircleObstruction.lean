module

public import Lollipop.GeometryCircleObstruction
public import Lollipop.GeometryGraphBound

@[expose] public section

/-!
# The circle obstruction including external tangencies

The five-vector argument remains valid when the lower pairing bound is
closed. A small positive support contributes nonnegative terms; a negative
coefficient outside that support supplies the required strictly positive
term. This includes externally tangent circles in the obstruction graph.
-/

namespace Lollipop.Geometry

open Finset
open scoped Classical

private theorem small_row_sum_nonneg_closed {ι : Type*} [DecidableEq ι]
    (W : ι → ι → ℝ) (hdiag : ∀ i, W i i = 1)
    (hoff : ∀ i j, i ≠ j → -1 ≤ W i j ∧ W i j < 0)
    (s : Finset ι) (hcard : s.card ≤ 2) (i : ι) (hi : i ∈ s) :
    0 ≤ ∑ j ∈ s, W i j := by
  have hspos : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hcases : s.card = 1 ∨ s.card = 2 := by omega
  rcases hcases with hs | hs
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
    have hia : i = a := by simpa using hi
    subst i
    simp [hdiag]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hia | hib
    · subst i
      have hlo := (hoff a b hab).1
      simpa [hab, hdiag] using (show 0 ≤ 1 + W a b by linarith)
    · subst i
      have hlo := (hoff b a hab.symm).1
      simpa [hab, hdiag] using (show 0 ≤ W b a + 1 by linarith)

private theorem no_kernel_with_small_positive_support_closed
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → ι → ℝ) (hdiag : ∀ i, W i i = 1)
    (hoff : ∀ i j, i ≠ j → -1 ≤ W i j ∧ W i j < 0)
    (c : ι → ℝ) (hkernel : ∀ j, ∑ i, c i * W i j = 0)
    (hpositive : ∃ i, 0 < c i) (hnegative : ∃ i, c i < 0)
    (hcard : (univ.filter fun i => 0 < c i).card ≤ 2) : False := by
  let s := univ.filter fun i => 0 < c i
  have hsmall : s.card ≤ 2 := hcard
  have hnonneg (i : ι) : 0 ≤ c i * (∑ j ∈ s, W i j) := by
    by_cases hi : i ∈ s
    · have hci : 0 < c i := (mem_filter.mp hi).2
      exact mul_nonneg hci.le (small_row_sum_nonneg_closed W hdiag hoff s hsmall i hi)
    · have hci : c i ≤ 0 := by
        by_contra h
        exact hi (mem_filter.mpr ⟨mem_univ i, lt_of_not_ge h⟩)
      have hrow : (∑ j ∈ s, W i j) ≤ 0 := by
        apply Finset.sum_nonpos
        intro j hj
        exact (hoff i j (by intro hij; subst j; exact hi hj)).2.le
      exact mul_nonneg_of_nonpos_of_nonpos hci hrow
  obtain ⟨p, hcp⟩ := hpositive
  have hp : p ∈ s := mem_filter.mpr ⟨mem_univ p, hcp⟩
  obtain ⟨i, hci⟩ := hnegative
  have hi : i ∉ s := by
    intro hi
    have hipos : 0 < c i := (mem_filter.mp hi).2
    linarith
  have hrowneg : (∑ j ∈ s, W i j) < 0 := by
    have hterms (j : ι) (hj : j ∈ s) : 0 < -W i j :=
      neg_pos.mpr (hoff i j (by intro hij; subst j; exact hi hj)).2
    have hsumpos : 0 < ∑ j ∈ s, -W i j :=
      (hterms p hp).trans_le (Finset.single_le_sum (fun j hj => (hterms j hj).le) hp)
    rw [Finset.sum_neg_distrib] at hsumpos
    linarith
  have hterm : 0 < c i * (∑ j ∈ s, W i j) := mul_pos_of_neg_of_neg hci hrowneg
  have hsumpos : 0 < ∑ k, c k * (∑ j ∈ s, W k j) :=
    hterm.trans_le (Finset.single_le_sum (fun k _ => hnonneg k) (mem_univ i))
  have hsumzero : (∑ k, c k * (∑ j ∈ s, W k j)) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hkernel, Finset.sum_const_zero]
  linarith

theorem no_mixed_kernel_of_card_le_five_closed
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hsize : Fintype.card ι ≤ 5) (W : ι → ι → ℝ)
    (hdiag : ∀ i, W i i = 1)
    (hoff : ∀ i j, i ≠ j → -1 ≤ W i j ∧ W i j < 0)
    (c : ι → ℝ) (hkernel : ∀ j, ∑ i, c i * W i j = 0)
    (hpositive : ∃ i, 0 < c i) (hnegative : ∃ i, c i < 0) : False := by
  let p := univ.filter fun i => 0 < c i
  let n := univ.filter fun i => c i < 0
  have hdisjoint : Disjoint p n := by
    apply Finset.disjoint_left.mpr
    intro i hp hn
    have hp' : 0 < c i := (mem_filter.mp hp).2
    have hn' : c i < 0 := (mem_filter.mp hn).2
    linarith
  have htotal : p.card + n.card ≤ 5 := by
    rw [← Finset.card_union_of_disjoint hdisjoint]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simpa using hsize)
  by_cases hp : p.card ≤ 2
  · exact no_kernel_with_small_positive_support_closed W hdiag hoff c hkernel hpositive hnegative hp
  · have hn : n.card ≤ 2 := by omega
    have hnegkernel : ∀ j, ∑ i, (-c i) * W i j = 0 := by
      intro j
      simp only [neg_mul, Finset.sum_neg_distrib, hkernel, neg_zero]
    have hnegpositive : ∃ i, 0 < -c i := by
      obtain ⟨i, hi⟩ := hnegative
      exact ⟨i, neg_pos.mpr hi⟩
    have hnegnegative : ∃ i, -c i < 0 := by
      obtain ⟨i, hi⟩ := hpositive
      exact ⟨i, by linarith⟩
    apply no_kernel_with_small_positive_support_closed W hdiag hoff (fun i => -c i)
      hnegkernel hnegpositive hnegnegative
    simpa only [n, neg_pos] using hn

private theorem exists_positive_of_weighted_sum_zero_closed
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a c : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hsum : ∑ i, c i * a i = 0) (hnonzero : ∃ i, c i ≠ 0) :
    ∃ i, 0 < c i := by
  by_contra h
  have hc (i : ι) : c i ≤ 0 := by
    by_contra hi
    exact h ⟨i, lt_of_not_ge hi⟩
  obtain ⟨i, hi⟩ := hnonzero
  have hi' : c i < 0 := lt_of_le_of_ne (hc i) hi
  have hnonneg (j : ι) : 0 ≤ (-c j) * a j :=
    mul_nonneg (neg_nonneg.mpr (hc j)) (ha j).le
  have hpos : 0 < ∑ j, (-c j) * a j :=
    (mul_pos (neg_pos.mpr hi') (ha i)).trans_le
      (Finset.single_le_sum (fun j _ => hnonneg j) (mem_univ i))
  have hzero : (∑ j, (-c j) * a j) = 0 := by
    simp only [neg_mul, Finset.sum_neg_distrib, hsum, neg_zero]
  linarith

/-- The five-vector obstruction also allows the endpoint pairing -1. -/
theorem no_five_vectors_closed {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V ≤ 4)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ell : V →ₗ[ℝ] ℝ)
    (v : Fin 5 → V) (hpos : ∀ i, 0 < ell (v i))
    (hdiag : ∀ i, B (v i) (v i) = 1)
    (hoff : ∀ i j, i ≠ j → -1 ≤ B (v i) (v j) ∧ B (v i) (v j) < 0) :
    False := by
  classical
  have hdependent : ¬ LinearIndependent ℝ v := by
    intro h
    have hcard := h.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨c, hc, hnonzero⟩ := Fintype.not_linearIndependent_iff.mp hdependent
  have hsum : ∑ i, c i * ell (v i) = 0 := by
    simpa using congrArg ell hc
  have hpositive : ∃ i, 0 < c i :=
    exists_positive_of_weighted_sum_zero_closed (fun i => ell (v i)) c hpos hsum hnonzero
  have hnegative : ∃ i, c i < 0 := by
    have hsumneg : ∑ i, (-c i) * ell (v i) = 0 := by
      simp only [neg_mul, Finset.sum_neg_distrib, hsum, neg_zero]
    have hnonzeroneg : ∃ i, -c i ≠ 0 := by
      obtain ⟨i, hi⟩ := hnonzero
      exact ⟨i, neg_ne_zero.mpr hi⟩
    obtain ⟨i, hi⟩ := exists_positive_of_weighted_sum_zero_closed
      (fun i => ell (v i)) (fun i => -c i) hpos hsumneg hnonzeroneg
    exact ⟨i, neg_pos.mp hi⟩
  have hkernel : ∀ j, ∑ i, c i * B (v i) (v j) = 0 := by
    intro j
    simpa using congrArg (fun w => B w (v j)) hc
  exact no_mixed_kernel_of_card_le_five_closed (by simp) (fun i j => B (v i) (v j))
    hdiag hoff c hkernel hpositive hnegative

theorem circleVector_pair_bounds_closed (A B : Lollipop)
    (hsep : A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center)
    (hcross : sqDist A.center B.center ≤ (A.radius + B.radius) ^ 2) :
    -1 ≤ circleBilinear (circleVector A) (circleVector B) ∧
      circleBilinear (circleVector A) (circleVector B) < 0 := by
  have hden : 0 < 2 * A.radius * B.radius :=
    mul_pos (mul_pos (by norm_num) A.radius_pos) B.radius_pos
  rw [circleBilinear_circleVector]
  constructor
  · apply (le_div_iff₀ hden).mpr
    nlinarith only [hcross]
  · exact div_neg_of_neg_of_pos (sub_neg.mpr hsep) hden

def closedCircleGraph {V : Type*} (A : V → Lollipop) : SimpleGraph V where
  Adj i j :=
    (A i).radius ^ 2 + (A j).radius ^ 2 < sqDist (A i).center (A j).center ∧
      sqDist (A i).center (A j).center ≤ ((A i).radius + (A j).radius) ^ 2
  symm := ⟨by
    intro i j h
    constructor
    · simpa only [sqDist_comm, add_comm] using h.1
    · simpa only [sqDist_comm, add_comm] using h.2⟩
  loopless := ⟨by
    intro i h
    have hsep := h.1
    simp only [sqDist, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hsep
    nlinarith only [hsep, sq_nonneg (A i).radius]⟩

theorem closedCircleGraph_cliqueFree {V : Type*} (A : V → Lollipop) :
    (closedCircleGraph A).CliqueFree 5 := by
  classical
  intro s hs
  have hcard : Fintype.card s = 5 := by simpa using hs.card_eq
  let e : Fin 5 ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  apply no_five_vectors_closed circleSpace_finrank.le circleBilinear circleFunctional
    (fun i => circleVector (A (e i)))
  · intro i
    exact circleFunctional_circleVector_pos _
  · intro i
    exact circleBilinear_circleVector_self _
  · intro i j hij
    have hne : (e i : V) ≠ (e j : V) := by
      intro heq
      exact hij (e.injective (Subtype.ext heq))
    have hp := hs.isClique (e i).property (e j).property hne
    exact circleVector_pair_bounds_closed _ _ hp.1 hp.2

theorem geometric_closed_obstruction_score_le {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → Lollipop) :
    _root_.Lollipop.sigma (stemGraph A) (closedCircleGraph A) ≤
      _root_.Lollipop.graphBound (Fintype.card V) :=
  _root_.Lollipop.twoGraph_bound _ _ (stemGraph_cliqueFree A) (closedCircleGraph_cliqueFree A)

end Lollipop.Geometry
