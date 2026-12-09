module

public import Lollipop.GraphStructure

/-!
# The triangle case reduces to at most four types

If the intersection of the two graphs is complete multipartite and contains
a triangle, every edge of the left graph must already be in the right graph.
Completeness of the union then makes the right graph complete. Its `K5`-free
condition bounds the number of types by four.
-/

@[expose] public section

namespace Lollipop

universe u

variable {V : Type u}

/-- Nonadjacent vertices in a complete multipartite graph have equal
neighborhoods. -/
theorem adj_iff_of_nonadj (H : SimpleGraph V)
    (hpart : H.IsCompleteMultipartite) {x y z : V} (hxy : ¬ H.Adj x y) :
    H.Adj x z ↔ H.Adj y z := by
  constructor
  · intro hxz
    by_contra hyz
    exact hxz (hpart.trans x y z hxy hyz)
  · intro hyz
    by_contra hxz
    exact hyz (hpart.trans y x z (fun hyx => hxy hyx.symm) hxz)

/-- Every vertex has two mutually adjacent neighbors when a complete
multipartite graph contains a triangle. -/
theorem exists_adjacent_neighbor_pair (H : SimpleGraph V)
    (hpart : H.IsCompleteMultipartite)
    {a b c : V} (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c)
    (x : V) :
    ∃ p q : V, H.Adj p q ∧ H.Adj x p ∧ H.Adj x q := by
  by_cases hxa : H.Adj x a
  · by_cases hxb : H.Adj x b
    · exact ⟨a, b, hab, hxa, hxb⟩
    · have hxc : H.Adj x c := by
        by_contra hxc
        exact hbc (hpart.trans b x c (fun hbx => hxb hbx.symm) hxc)
      exact ⟨a, c, hac, hxa, hxc⟩
  · have hxb : H.Adj x b := by
      by_contra hxb
      exact hab (hpart.trans a x b (fun hax => hxa hax.symm) hxb)
    have hxc : H.Adj x c := by
      by_contra hxc
      exact hac (hpart.trans a x c (fun hax => hxa hax.symm) hxc)
    exact ⟨b, c, hbc, hxb, hxc⟩

/-- Six adjacency tests contradict ordinary `K4`-freeness. -/
theorem false_of_four_clique (D : SimpleGraph V) (hfree : D.CliqueFree 4)
    {a b c d : V}
    (hab : D.Adj a b) (hac : D.Adj a c) (had : D.Adj a d)
    (hbc : D.Adj b c) (hbd : D.Adj b d) (hcd : D.Adj c d) : False := by
  classical
  have hthree : D.IsNClique 3 {b, c, d} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hbc, hbd, hcd⟩
  have hfour : D.IsNClique 4 (insert a {b, c, d}) :=
    hthree.insert (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hab
      · exact hac
      · exact had)
  exact hfree _ hfour

/-- A complete union and a triangle in the multipartite intersection force
the right graph to be complete. -/
theorem right_eq_top_of_intersection_triangle (D E : SimpleGraph V)
    (hcover : ∀ x y : V, x ≠ y → D.Adj x y ∨ E.Adj x y)
    (hD : D.CliqueFree 4) (hpart : (D ⊓ E).IsCompleteMultipartite)
    {a b c : V}
    (hab : (D ⊓ E).Adj a b) (hac : (D ⊓ E).Adj a c)
    (hbc : (D ⊓ E).Adj b c) : E = ⊤ := by
  apply E.eq_top_iff_forall_ne_adj.mpr
  intro x y hxy
  by_cases hHxy : (D ⊓ E).Adj x y
  · exact hHxy.2
  · rcases hcover x y hxy with hDxy | hExy
    · obtain ⟨p, q, hpq, hxp, hxq⟩ :=
        exists_adjacent_neighbor_pair (D ⊓ E) hpart hab hac hbc x
      have hyp : (D ⊓ E).Adj y p :=
        (adj_iff_of_nonadj (D ⊓ E) hpart hHxy).mp hxp
      have hyq : (D ⊓ E).Adj y q :=
        (adj_iff_of_nonadj (D ⊓ E) hpart hHxy).mp hxq
      exact (false_of_four_clique D hD hDxy hxp.1 hxq.1 hyp.1 hyq.1 hpq.1).elim
    · exact hExy

/-- A complete `K5`-free finite graph has at most four vertices. -/
theorem card_le_four_of_complete [Fintype V] (E : SimpleGraph V)
    (hE : E.CliqueFree 5) (htop : E = ⊤) : Fintype.card V ≤ 4 := by
  classical
  by_contra hcard
  have hfive : 5 ≤ (Finset.univ : Finset V).card := by
    simp only [Finset.card_univ]
    omega
  obtain ⟨s, _, hs⟩ := (Finset.univ : Finset V).exists_subset_card_eq hfive
  have hclique : E.IsClique (s : Set V) := by
    intro x _ y _ hxy
    exact E.eq_top_iff_forall_ne_adj.mp htop x y hxy
  exact hE s ⟨hclique, hs⟩

/-- The triangle case of the extremal reduction has at most four positive
types, when the vertex type is the positive support. -/
theorem card_le_four_of_intersection_triangle [Fintype V] (D E : SimpleGraph V)
    (hcover : ∀ x y : V, x ≠ y → D.Adj x y ∨ E.Adj x y)
    (hD : D.CliqueFree 4) (hE : E.CliqueFree 5)
    (hpart : (D ⊓ E).IsCompleteMultipartite)
    {a b c : V}
    (hab : (D ⊓ E).Adj a b) (hac : (D ⊓ E).Adj a c)
    (hbc : (D ⊓ E).Adj b c) : Fintype.card V ≤ 4 :=
  card_le_four_of_complete E hE
    (right_eq_top_of_intersection_triangle D E hcover hD hpart hab hac hbc)

end Lollipop
