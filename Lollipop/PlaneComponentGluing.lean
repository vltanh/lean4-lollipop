module

public import Lollipop.PlaneComponentCut
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.Separation.Regular

@[expose] public section

noncomputable section

/-!
# Counting components when compact sets are glued at finitely many points

The vertices of the incidence graph are actual connected components of the
two sets. Every point in the overlap contributes an edge. The quotient by
graph connectivity is a continuous finite coloring of the actual union.
-/

namespace Lollipop.PlaneTopology

open Set Function
open scoped BigOperators Classical

theorem graph_vertices_le_edges_add_components {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    Nat.card V ≤ G.edgeSet.ncard + Nat.card G.ConnectedComponent := by
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  calc
    Nat.card V = ∑ c : G.ConnectedComponent, c.supp.ncard :=
      G.sum_connectedComponent_ncard_supp.symm
    _ ≤ ∑ c : G.ConnectedComponent, (c.toSimpleGraph.edgeSet.ncard + 1) := by
      apply Finset.sum_le_sum
      intro c _
      simpa only [Nat.card_coe_set_eq] using
        c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    _ = G.edgeSet.ncard + Nat.card G.ConnectedComponent := by
      rw [Finset.sum_add_distrib, G.sum_connectedComponent_ncard_edgeSet]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        Nat.card_eq_fintype_card]

def componentUnionLeft (S T : Set ℂ) : ↥S → ↥(S ∪ T) :=
  fun q => ⟨q.val, Or.inl q.property⟩

def componentUnionRight (S T : Set ℂ) : ↥T → ↥(S ∪ T) :=
  fun q => ⟨q.val, Or.inr q.property⟩

theorem continuous_componentUnionLeft (S T : Set ℂ) :
    Continuous (componentUnionLeft S T) := continuous_subtype_val.subtype_mk _

theorem continuous_componentUnionRight (S T : Set ℂ) :
    Continuous (componentUnionRight S T) := continuous_subtype_val.subtype_mk _

theorem finite_components_union (S T : Set ℂ)
    [Finite (ConnectedComponents (↥S))] [Finite (ConnectedComponents (↥T))] :
    Finite (ConnectedComponents (↥(S ∪ T))) := by
  let f : ConnectedComponents (↥S) ⊕ ConnectedComponents (↥T) →
      ConnectedComponents (↥(S ∪ T)) :=
    Sum.elim (continuous_componentUnionLeft S T).connectedComponentsMap
      (continuous_componentUnionRight S T).connectedComponentsMap
  apply Finite.of_surjective f
  intro c
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rcases q.property with hq | hq
  · exact ⟨Sum.inl (ConnectedComponents.mk (⟨q.val, hq⟩ : S)), rfl⟩
  · exact ⟨Sum.inr (ConnectedComponents.mk (⟨q.val, hq⟩ : T)), rfl⟩

theorem components_union_upper_bound (S T : Set ℂ)
    [Finite (ConnectedComponents (↥S))] [Finite (ConnectedComponents (↥T))] :
    Nat.card (ConnectedComponents (↥(S ∪ T))) ≤
      Nat.card (ConnectedComponents (↥S)) + Nat.card (ConnectedComponents (↥T)) := by
  let f : ConnectedComponents (↥S) ⊕ ConnectedComponents (↥T) →
      ConnectedComponents (↥(S ∪ T)) :=
    Sum.elim (continuous_componentUnionLeft S T).connectedComponentsMap
      (continuous_componentUnionRight S T).connectedComponentsMap
  have hf : Surjective f := by
    intro c
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases q.property with hq | hq
    · exact ⟨Sum.inl (ConnectedComponents.mk (⟨q.val, hq⟩ : S)), rfl⟩
    · exact ⟨Sum.inr (ConnectedComponents.mk (⟨q.val, hq⟩ : T)), rfl⟩
  simpa only [Nat.card_sum] using Nat.card_le_card_of_surjective f hf

theorem components_insert_le (S : Set ℂ) (q : ℂ)
    [Finite (ConnectedComponents (↥S))] :
    Finite (ConnectedComponents (↥(insert q S))) ∧
      Nat.card (ConnectedComponents (↥(insert q S))) ≤
        Nat.card (ConnectedComponents (↥S)) + 1 := by
  letI : ConnectedSpace (↥({q} : Set ℂ)) :=
    isConnected_iff_connectedSpace.mp isConnected_singleton
  have he : insert q S = S ∪ {q} := by ext z; simp [or_comm]
  rw [he]
  refine ⟨finite_components_union S {q}, ?_⟩
  simpa only [Nat.card_unique] using components_union_upper_bound S {q}

theorem components_card_pos_of_mem (S : Set ℂ) [Finite (ConnectedComponents (↥S))]
    {q : ℂ} (hq : q ∈ S) : 0 < Nat.card (ConnectedComponents (↥S)) := by
  letI : Nonempty (↥S) := ⟨⟨q, hq⟩⟩
  exact Nat.card_pos

def componentIncidenceGraph (S T : Set ℂ) :
    SimpleGraph (ConnectedComponents (↥S) ⊕ ConnectedComponents (↥T)) where
  Adj a b := match a, b with
    | .inl c, .inr d => ∃ q : ↥(S ∩ T),
        ConnectedComponents.mk (⟨q.val, q.property.1⟩ : S) = c ∧
        ConnectedComponents.mk (⟨q.val, q.property.2⟩ : T) = d
    | .inr d, .inl c => ∃ q : ↥(S ∩ T),
        ConnectedComponents.mk (⟨q.val, q.property.1⟩ : S) = c ∧
        ConnectedComponents.mk (⟨q.val, q.property.2⟩ : T) = d
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

def componentIncidenceEdge (S T : Set ℂ) (q : ↥(S ∩ T)) :
    (componentIncidenceGraph S T).edgeSet :=
  ⟨s(Sum.inl (ConnectedComponents.mk (⟨q.val, q.property.1⟩ : S)),
      Sum.inr (ConnectedComponents.mk (⟨q.val, q.property.2⟩ : T))),
    ⟨q, rfl, rfl⟩⟩

theorem componentIncidenceEdge_surjective (S T : Set ℂ) :
    Surjective (componentIncidenceEdge S T) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with | _ a b =>
  change (componentIncidenceGraph S T).Adj a b at he
  cases a with
  | inl c =>
    cases b with
    | inl d => exact he.elim
    | inr d =>
      obtain ⟨q, hc, hd⟩ := he
      refine ⟨q, Subtype.ext ?_⟩
      change s(_, _) = s(Sum.inl c, Sum.inr d)
      rw [hc, hd]
  | inr d =>
    cases b with
    | inl c =>
      obtain ⟨q, hc, hd⟩ := he
      refine ⟨q, Subtype.ext ?_⟩
      change s(_, _) = s(Sum.inr d, Sum.inl c)
      rw [hc, hd]
      exact Sym2.eq_swap
    | inr c => exact he.elim

def componentUnionColor (S T : Set ℂ) (q : ↥(S ∪ T)) :
    (componentIncidenceGraph S T).ConnectedComponent :=
  if h : q.val ∈ S then
    (componentIncidenceGraph S T).connectedComponentMk
      (.inl (ConnectedComponents.mk (⟨q.val, h⟩ : S)))
  else
    (componentIncidenceGraph S T).connectedComponentMk
      (.inr (ConnectedComponents.mk (⟨q.val, q.property.resolve_left h⟩ : T)))

theorem componentUnionColor_left (S T : Set ℂ) (q : ↥S) :
    componentUnionColor S T (componentUnionLeft S T q) =
      (componentIncidenceGraph S T).connectedComponentMk
        (.inl (ConnectedComponents.mk q)) := by
  simp only [componentUnionColor, componentUnionLeft, dif_pos q.property]

theorem componentUnionColor_right (S T : Set ℂ) (q : ↥T) :
    componentUnionColor S T (componentUnionRight S T q) =
      (componentIncidenceGraph S T).connectedComponentMk
        (.inr (ConnectedComponents.mk q)) := by
  by_cases hq : q.val ∈ S
  · simp only [componentUnionColor, componentUnionRight, dif_pos hq]
    apply SimpleGraph.ConnectedComponent.sound
    apply SimpleGraph.Adj.reachable
    exact ⟨⟨q.val, hq, q.property⟩, rfl, rfl⟩
  · simp only [componentUnionColor, componentUnionRight, dif_neg hq]

theorem componentUnionColor_surjective (S T : Set ℂ) :
    Surjective (componentUnionColor S T) := by
  intro c
  obtain ⟨v, rfl⟩ := c.exists_rep
  cases v with
  | inl d =>
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe d
    exact ⟨componentUnionLeft S T q, componentUnionColor_left S T q⟩
  | inr d =>
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe d
    exact ⟨componentUnionRight S T q, componentUnionColor_right S T q⟩

/-- The finite coloring by incidence-graph components is continuous on the
actual compact union. This is the topological part of the gluing bound. -/
theorem continuous_componentUnionColor (S T : Set ℂ) (hS : IsCompact S) (hT : IsCompact T)
    [Finite (ConnectedComponents (↥S))] [Finite (ConnectedComponents (↥T))] :
    @Continuous _ _ _ ⊥ (componentUnionColor S T) := by
  letI : TopologicalSpace (componentIncidenceGraph S T).ConnectedComponent := ⊥
  letI : DiscreteTopology (componentIncidenceGraph S T).ConnectedComponent := ⟨rfl⟩
  letI : CompactSpace (↥S) := isCompact_iff_compactSpace.mp hS
  letI : CompactSpace (↥T) := isCompact_iff_compactSpace.mp hT
  let f : ↥S ⊕ ↥T → ↥(S ∪ T) := Sum.elim (componentUnionLeft S T) (componentUnionRight S T)
  have hf : Continuous f := continuous_sum_dom.mpr
    ⟨continuous_componentUnionLeft S T, continuous_componentUnionRight S T⟩
  have hfs : Surjective f := by
    rintro ⟨q, hq | hq⟩
    · exact ⟨Sum.inl ⟨q, hq⟩, rfl⟩
    · exact ⟨Sum.inr ⟨q, hq⟩, rfl⟩
  apply (hf.isClosedMap.isQuotientMap hf hfs).continuous_iff.mpr
  apply continuous_sum_dom.mpr
  constructor
  · have heq : componentUnionColor S T ∘ f ∘ Sum.inl =
        (fun c : ConnectedComponents (↥S) =>
          (componentIncidenceGraph S T).connectedComponentMk (Sum.inl c)) ∘
            ConnectedComponents.mk := by
      funext q
      exact componentUnionColor_left S T q
    rw [heq]
    exact continuous_of_discreteTopology.comp ConnectedComponents.continuous_coe
  · have heq : componentUnionColor S T ∘ f ∘ Sum.inr =
        (fun c : ConnectedComponents (↥T) =>
          (componentIncidenceGraph S T).connectedComponentMk (Sum.inr c)) ∘
            ConnectedComponents.mk := by
      funext q
      exact componentUnionColor_right S T q
    rw [heq]
    exact continuous_of_discreteTopology.comp ConnectedComponents.continuous_coe

/-- Gluing two compact sets at finitely many points can identify at most
one pair of old components per common point. -/
theorem components_union_lower_bound (S T : Set ℂ) (hS : IsCompact S) (hT : IsCompact T)
    [Finite (ConnectedComponents (↥S))] [Finite (ConnectedComponents (↥T))]
    (hinter : (S ∩ T).Finite) :
    Nat.card (ConnectedComponents (↥S)) + Nat.card (ConnectedComponents (↥T)) ≤
      Nat.card (ConnectedComponents (↥(S ∪ T))) + (S ∩ T).ncard := by
  let G := componentIncidenceGraph S T
  letI : Finite (↥(S ∩ T)) := hinter.to_subtype
  letI : Finite (ConnectedComponents (↥(S ∪ T))) := finite_components_union S T
  letI : TopologicalSpace G.ConnectedComponent := ⊥
  letI : DiscreteTopology G.ConnectedComponent := ⟨rfl⟩
  have hc : Continuous (componentUnionColor S T) := continuous_componentUnionColor S T hS hT
  have hcs : Surjective hc.connectedComponentsLift := by
    intro c
    obtain ⟨q, hq⟩ := componentUnionColor_surjective S T c
    exact ⟨ConnectedComponents.mk q, hq⟩
  have hcomponents : Nat.card G.ConnectedComponent ≤
      Nat.card (ConnectedComponents (↥(S ∪ T))) :=
    Nat.card_le_card_of_surjective _ hcs
  have hedges : G.edgeSet.ncard ≤ (S ∩ T).ncard := by
    simpa only [Nat.card_coe_set_eq] using
      Nat.card_le_card_of_surjective (componentIncidenceEdge S T)
        (componentIncidenceEdge_surjective S T)
  have hg := graph_vertices_le_edges_add_components G
  rw [Nat.card_sum] at hg
  omega

end Lollipop.PlaneTopology
