module

public import Lollipop.Support
public import Lollipop.OptimizerStructure
public import Lollipop.BipartiteBound
public import Lollipop.SmallSupport
public import Lollipop.TriangleReduction

@[expose] public section

/-!
# The unrestricted two-graph inequality

The optimization is over integral weights on the original, fixed graphs.
After choosing a maximum with minimal support, zero-weight vertices are
removed by extension-by-zero identities. The intersection is then complete
multipartite. A triangle forces at most four support vertices; without a
triangle the signed two-part identity gives an even smaller bound.
-/

namespace Lollipop

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_le_mass_of_positive {n : ℕ} (m : V → ℤ)
    (hm : ∀ i, 0 < m i) (hsum : (∑ i, m i) = (n : ℤ)) :
    Fintype.card V ≤ n := by
  have h : (∑ _i : V, (1 : ℤ)) ≤ ∑ i : V, m i := by
    apply Finset.sum_le_sum
    intro i _
    have := hm i
    omega
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hsum, Nat.cast_le] using h

/-- The sharp bound for any positive minimum-support optimum. -/
theorem positive_optimal_bound (D E : SimpleGraph V) {n : ℕ} (m : V → ℤ)
    (hD : D.CliqueFree 4) (hE : E.CliqueFree 5)
    (hopt : IsOptimal n (pairWeight D E) m) (hm : ∀ i, 0 < m i) :
    energy (pairWeight D E) m ≤ 2 * (graphBound n : ℤ) := by
  have hcover := complete_union_of_optimal D E hopt hm
  have hpart := intersection_completeMultipartite_of_optimal D E hopt hm
  by_cases hsmall : Fintype.card V ≤ 4
  · exact small_support_bound D E hD hsmall m (fun i => (hm i).le)
      hopt.admissible.2
  · have hfree : (D ⊓ E).CliqueFree 3 := by
      intro s hs
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
      exact hsmall (card_le_four_of_intersection_triangle D E hcover hD hE hpart
        hab hac hbc)
    have hcard := card_le_mass_of_positive m hm hopt.admissible.2
    have hn : 2 ≤ n := by omega
    exact energy_le_graphBound_of_triangleFree D E hcover hpart hfree m hm hn
      hopt.admissible.2

/--
The unrestricted integer-weighted upper bound. Vertices with weight zero are
allowed; no bounded-size assumption, geometric input or extremal-structure
hypothesis appears in this statement.
-/
theorem weighted_twoGraph_bound (D E : SimpleGraph V) {n : ℕ} (m₀ : V → ℤ)
    (hD : D.CliqueFree 4) (hE : E.CliqueFree 5) (hm₀ : admissible n m₀) :
    energy (pairWeight D E) m₀ ≤ 2 * (graphBound n : ℤ) := by
  obtain ⟨m, hopt⟩ := exists_optimal_weight (pairWeight D E) n m₀ hm₀
  let S : Set V := {i | 0 < m i}
  let D' : SimpleGraph (Active m) := D.induce S
  let E' : SimpleGraph (Active m) := E.induce S
  let m' : Active m → ℤ := fun i => m i
  have hD' : D'.CliqueFree 4 :=
    (D.cliqueFree_induce_iff S 4).mpr hD.cliqueFreeOn
  have hE' : E'.CliqueFree 5 :=
    (E.cliqueFree_induce_iff S 5).mpr hE.cliqueFreeOn
  have hweight : (fun i j : Active m => pairWeight D E i j) = pairWeight D' E' := rfl
  have hopt' : IsOptimal n (pairWeight D' E') m' := by
    have h := optimal_active hopt
    rw [hweight] at h
    exact h
  have hm' : ∀ i, 0 < m' i := fun i => i.property
  have hbound := positive_optimal_bound D' E' m' hD' hE' hopt' hm'
  have heq : energy (pairWeight D' E') m' = energy (pairWeight D E) m := by
    rw [← hweight]
    exact energy_active (pairWeight D E) m hopt.admissible.1
  rw [heq] at hbound
  exact (hopt.maximal m₀ hm₀).trans hbound

/-- The adjacency indicator sum counts each undirected edge twice. -/
theorem sum_adjacency_indicator (G : SimpleGraph V) :
    (∑ i : V, ∑ j : V, if G.Adj i j then (1 : ℤ) else 0) =
      2 * (G.edgeFinset.card : ℤ) := by
  have hrow (i : V) :
      (∑ j : V, if G.Adj i j then (1 : ℤ) else 0) = (G.degree i : ℤ) := by
    have hfilter : (univ.filter (fun j : V => G.Adj i j)) = G.neighborFinset i := by
      ext j
      simp
    rw [← Finset.sum_filter, hfilter]
    simp [G.card_neighborFinset_eq_degree]
  simp_rw [hrow]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- The doubled matrix objective agrees with the ordinary edge-count objective. -/
theorem energy_ones_eq_twice_sigma (D E : SimpleGraph V) :
    energy (pairWeight D E) (fun _ : V => 1) = 2 * (sigma D E : ℤ) := by
  unfold energy bilinear pairWeight
  simp only [mul_one, Finset.sum_add_distrib]
  have hI : (∑ i : V, ∑ j : V, if D.Adj i j ∧ E.Adj i j then (1 : ℤ) else 0) =
      2 * ((D ⊓ E).edgeFinset.card : ℤ) := by
    have h := sum_adjacency_indicator (D ⊓ E)
    simp only [SimpleGraph.inf_adj] at h
    -- Intersection graphs admit two equal, but not definitionally equal,
    -- finite-edge instances. Congruence uses subsingletonness to identify them.
    convert! h using 1 <;> congr!
  rw [sum_adjacency_indicator D, sum_adjacency_indicator E, hI]
  simp only [sigma, Nat.cast_add]
  ring_nf <;> congr!

/--
The new all-size two-graph theorem. The graphs have the standard Mathlib
meaning; the right side is the exact integer formula, with its modulo-16
correction proved independently in `IntegerFormula`.
-/
theorem twoGraph_bound (D E : SimpleGraph V)
    (hD : D.CliqueFree 4) (hE : E.CliqueFree 5) :
    sigma D E ≤ graphBound (Fintype.card V) := by
  have hm : admissible (Fintype.card V) (fun _ : V => (1 : ℤ)) := by
    constructor
    · intro i
      norm_num
    · simp
  have h := weighted_twoGraph_bound D E (fun _ : V => (1 : ℤ)) hD hE hm
  rw [energy_ones_eq_twice_sigma] at h
  have hz : (sigma D E : ℤ) ≤ (graphBound (Fintype.card V) : ℤ) := by omega
  exact_mod_cast hz

end Lollipop
