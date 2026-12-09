module

public import Lollipop.Extremal

@[expose] public section

/-!
# Graphs attaining the sharp bound

Replace the four template vertices by independent clusters of arbitrary
natural sizes.  The right graph separates all four colors.  The left graph
merges the first two colors, so it is three-partite.  The exceptional pair
of clusters has weight one and the other five pairs have weight three.

The construction is counted by finite sums, transported to `Fin n`, and
combined with the unrestricted upper bound.  Empty clusters and `n = 0`
are included throughout.
-/

namespace Lollipop

open Finset
open scoped BigOperators

/-- The three-color map which merges exactly the first two template types. -/
def clusterMergeColor : Fin 4 → Fin 3 := ![0, 0, 1, 2]

def clusterTemplateLeft : SimpleGraph (Fin 4) :=
  (⊤ : SimpleGraph (Fin 3)).comap clusterMergeColor

def clusterTemplateRight : SimpleGraph (Fin 4) := ⊤

/-- A vertex records its cluster and its position within that cluster. -/
abbrev ClusterVertex (w : Fin 4 → ℕ) := Σ i : Fin 4, Fin (w i)

def clusterLeft (w : Fin 4 → ℕ) : SimpleGraph (ClusterVertex w) :=
  clusterTemplateLeft.comap Sigma.fst

def clusterRight (w : Fin 4 → ℕ) : SimpleGraph (ClusterVertex w) :=
  clusterTemplateRight.comap Sigma.fst

/-- A clique must have pairwise distinct colors, so it has at most as many
vertices as there are colors. -/
theorem colorGraph_cliqueFree {V : Type*} (k : ℕ) (color : V → Fin k) :
    ((⊤ : SimpleGraph (Fin k)).comap color).CliqueFree (k + 1) := by
  classical
  intro s hs
  have hinj : Function.Injective (fun x : s => color (x : V)) := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    have hcolors : color (x : V) ≠ color (y : V) := by
      simpa only [SimpleGraph.comap_adj, SimpleGraph.top_adj] using
        hs.isClique x.property y.property hne
    exact hcolors hxy
  have hc := Fintype.card_le_of_injective (fun x : s => color (x : V)) hinj
  have hle : s.card ≤ k := by simpa only [Fintype.card_coe, Fintype.card_fin] using hc
  have heq := hs.card_eq
  omega

theorem clusterLeft_cliqueFree (w : Fin 4 → ℕ) : (clusterLeft w).CliqueFree 4 := by
  change ((⊤ : SimpleGraph (Fin 3)).comap
    (fun x : ClusterVertex w => clusterMergeColor x.1)).CliqueFree 4
  exact colorGraph_cliqueFree 3 _

theorem clusterRight_cliqueFree (w : Fin 4 → ℕ) : (clusterRight w).CliqueFree 5 := by
  change ((⊤ : SimpleGraph (Fin 4)).comap
    (fun x : ClusterVertex w => x.1)).CliqueFree 5
  exact colorGraph_cliqueFree 4 _

theorem clusterVertex_card (w : Fin 4 → ℕ) :
    Fintype.card (ClusterVertex w) = w 0 + w 1 + w 2 + w 3 := by
  simp only [ClusterVertex, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_four]

theorem cluster_pairWeight (w : Fin 4 → ℕ) (x y : ClusterVertex w) :
    pairWeight (clusterLeft w) (clusterRight w) x y =
      pairWeight clusterTemplateLeft clusterTemplateRight x.1 y.1 := by
  classical
  simp only [clusterLeft, clusterRight, pairWeight, SimpleGraph.comap_adj]

/-- The unweighted objective of the expanded graphs is the weighted
objective of the four-vertex template. -/
theorem cluster_energy (w : Fin 4 → ℕ) :
    energy (pairWeight (clusterLeft w) (clusterRight w))
        (fun _ : ClusterVertex w => 1) =
      energy (pairWeight clusterTemplateLeft clusterTemplateRight)
        (fun i => (w i : ℤ)) := by
  classical
  unfold energy bilinear
  simp only [mul_one, cluster_pairWeight, Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cluster_template_energy (w : Fin 4 → ℕ) :
    energy (pairWeight clusterTemplateLeft clusterTemplateRight)
        (fun i => (w i : ℤ)) =
      2 * (clusterScore (w 0) (w 1) (w 2) (w 3) : ℤ) := by
  classical
  norm_num [energy, bilinear, pairWeight, clusterTemplateLeft,
    clusterTemplateRight, clusterMergeColor, Fin.sum_univ_four,
    SimpleGraph.comap_adj, SimpleGraph.top_adj, clusterScore] <;> ring

/-- Exact edge counting for every four-cluster blow-up. -/
theorem cluster_sigma (w : Fin 4 → ℕ) :
    sigma (clusterLeft w) (clusterRight w) =
      clusterScore (w 0) (w 1) (w 2) (w 3) := by
  classical
  have h := cluster_energy w
  rw [cluster_template_energy, energy_ones_eq_twice_sigma] at h
  have hz : (sigma (clusterLeft w) (clusterRight w) : ℤ) =
      (clusterScore (w 0) (w 1) (w 2) (w 3) : ℤ) := by omega
  exact_mod_cast hz

/-- The arbitrary quartet construction, stated together with all its
cardinality and clique-freeness properties. -/
theorem fourCluster_realization (a b c d : ℕ) :
    let w : Fin 4 → ℕ := ![a, b, c, d]
    Fintype.card (ClusterVertex w) = a + b + c + d ∧
      (clusterLeft w).CliqueFree 4 ∧ (clusterRight w).CliqueFree 5 ∧
      sigma (clusterLeft w) (clusterRight w) = clusterScore a b c d := by
  dsimp only
  refine ⟨?_, clusterLeft_cliqueFree _, clusterRight_cliqueFree _, ?_⟩
  · simpa using clusterVertex_card ![a, b, c, d]
  · simpa using cluster_sigma ![a, b, c, d]

private theorem cliqueFree_relabel {U V : Type*} (G : SimpleGraph V)
    (e : U ≃ V) {k : ℕ} (hG : G.CliqueFree k) : (G.comap e).CliqueFree k := by
  classical
  intro s hs
  apply hG (s.map e.toEmbedding)
  refine ⟨?_, by simpa only [Finset.card_map] using hs.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  have hij : i ≠ j := fun h => hxy (congrArg e h)
  exact hs.isClique hi hj hij

/-- Relabeling vertices by an equivalence preserves the ordinary graph
objective. -/
theorem sigma_relabel {U V : Type*} [Fintype U] [Fintype V]
    (D E : SimpleGraph V) (e : U ≃ V) :
    sigma (D.comap e) (E.comap e) = sigma D E := by
  classical
  have hweight (x y : U) :
      pairWeight (D.comap e) (E.comap e) x y = pairWeight D E (e x) (e y) := by
    simp only [pairWeight, SimpleGraph.comap_adj]
  have henergy :
      energy (pairWeight (D.comap e) (E.comap e)) (fun _ : U => 1) =
        energy (pairWeight D E) (fun _ : V => 1) := by
    simp only [energy, bilinear, mul_one, hweight]
    calc
      (∑ x : U, ∑ y : U, pairWeight D E (e x) (e y)) =
          ∑ x : U, ∑ y : V, pairWeight D E (e x) y := by
        apply Finset.sum_congr rfl
        intro x _
        exact e.sum_comp (fun y => pairWeight D E (e x) y)
      _ = ∑ x : V, ∑ y : V, pairWeight D E x y :=
        e.sum_comp (fun x => ∑ y : V, pairWeight D E x y)
  rw [energy_ones_eq_twice_sigma, energy_ones_eq_twice_sigma] at henergy
  have hz : (sigma (D.comap e) (E.comap e) : ℤ) = (sigma D E : ℤ) := by omega
  exact_mod_cast hz

/-- For every `n`, two ordinary graphs on exactly `Fin n` attain the
closed-form upper bound. -/
theorem exists_graph_pair_attaining (n : ℕ) :
    ∃ D E : SimpleGraph (Fin n),
      D.CliqueFree 4 ∧ E.CliqueFree 5 ∧ sigma D E = graphBound n := by
  classical
  obtain ⟨a, b, c, d, hsum, hscore⟩ := exists_clusterScore_eq_graphBound n
  let w : Fin 4 → ℕ := ![a, b, c, d]
  have hcard : Fintype.card (ClusterVertex w) = n := by
    rw [clusterVertex_card]
    simpa [w] using hsum
  let e : Fin n ≃ ClusterVertex w := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨(clusterLeft w).comap e, (clusterRight w).comap e, ?_, ?_, ?_⟩
  · exact cliqueFree_relabel _ e (clusterLeft_cliqueFree w)
  · exact cliqueFree_relabel _ e (clusterRight_cliqueFree w)
  · rw [sigma_relabel, cluster_sigma]
    simpa [w] using hscore

/-- The graph extremal problem is solved exactly, with both an upper
bound and genuine attaining graph pairs. -/
theorem graphBound_isGreatest_graphs (n : ℕ) :
    IsGreatest
      {q : ℕ | ∃ D E : SimpleGraph (Fin n),
        D.CliqueFree 4 ∧ E.CliqueFree 5 ∧ sigma D E = q}
      (graphBound n) := by
  constructor
  · exact exists_graph_pair_attaining n
  · rintro q ⟨D, E, hD, hE, rfl⟩
    simpa only [Fintype.card_fin] using twoGraph_bound D E hD hE

end Lollipop
