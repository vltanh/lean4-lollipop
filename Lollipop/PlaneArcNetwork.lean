module

public import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
public import PaperLib.Topology.Path.Arc

@[expose] public section

noncomputable section

/-!
# Finite networks of actual planar arcs

This interface records only geometric embedding data: finitely many placed
vertices, injective continuous paths, and disjointness of their interiors.
The Euler formula and finiteness of the complementary connected components
are consequences of the continuous planar-drawing theorem in PaperLib.

Parallel arcs are permitted by `ArcNetwork`; the direct graph construction
below requires distinct unordered endpoint pairs. Subdividing each original
arc at a private interior point supplies that condition.
-/

namespace Lollipop.PlaneTopology

open Set Function
open scoped Classical unitInterval

/-- A geometric arc network, with no assumption about its complementary
regions or Euler characteristic. -/
structure ArcNetwork (V E : Type*) where
  point : V → ℂ
  source : E → V
  target : E → V
  arc : ∀ e, Path (point (source e)) (point (target e))
  point_injective : Injective point
  arc_injective : ∀ e, Injective (arc e)
  vertex_avoiding : ∀ e v,
    point v ∉ arc e '' Ioo (0 : unitInterval) 1
  interiors_disjoint : Pairwise fun e f =>
    Disjoint (arc e '' Ioo (0 : unitInterval) 1)
      (arc f '' Ioo (0 : unitInterval) 1)

namespace ArcNetwork

variable {V E : Type*} (N : ArcNetwork V E)

def endpoints (e : E) : Sym2 V := s(N.source e, N.target e)

def support : Set ℂ := range N.point ∪ ⋃ e, range (N.arc e)

theorem source_ne_target (e : E) : N.source e ≠ N.target e := by
  intro h
  exact Path.source_ne_target_of_injective (N.arc_injective e)
    (congrArg N.point h)

/-- The endpoint graph uses the actual incidences of the arcs. -/
def graph : SimpleGraph V where
  Adj u v := ∃ e, N.endpoints e = s(u, v)
  symm := ⟨by
    rintro u v ⟨e, he⟩
    exact ⟨e, he.trans Sym2.eq_swap⟩⟩
  loopless := ⟨by
    rintro v ⟨e, he⟩
    rcases Sym2.eq_iff.mp he with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact N.source_ne_target e (h₀.trans h₁.symm)
    · exact N.source_ne_target e (h₀.trans h₁.symm)⟩

theorem exists_edgePath {u v : V} (h : N.graph.Adj u v) :
    ∃ p : Path (N.point u) (N.point v),
      Injective p ∧ ∃ e, N.endpoints e = s(u, v) ∧ range p = range (N.arc e) := by
  obtain ⟨e, he⟩ := h
  rcases Sym2.eq_iff.mp he with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · subst u
    subst v
    exact ⟨N.arc e, N.arc_injective e, e, rfl, rfl⟩
  · subst v
    subst u
    exact ⟨(N.arc e).symm, (Path.injective_symm_iff _).mpr (N.arc_injective e),
      e, Sym2.eq_swap, Path.symm_range _⟩

noncomputable def edgePath {u v : V} (h : N.graph.Adj u v) :
    Path (N.point u) (N.point v) := Classical.choose (N.exists_edgePath h)

theorem edgePath_injective {u v : V} (h : N.graph.Adj u v) :
    Injective (N.edgePath h) := (Classical.choose_spec (N.exists_edgePath h)).1

theorem edgePath_spec {u v : V} (h : N.graph.Adj u v) :
    ∃ e, N.endpoints e = s(u, v) ∧ range (N.edgePath h) = range (N.arc e) :=
  (Classical.choose_spec (N.exists_edgePath h)).2

theorem endpoint_points {e : E} {u v : V} (h : N.endpoints e = s(u, v)) :
    ({N.point (N.source e), N.point (N.target e)} : Set ℂ) =
      {N.point u, N.point v} := by
  rcases Sym2.eq_iff.mp h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [h₀, h₁]
  · rw [h₀, h₁, pair_comm]

theorem edgePath_interior {u v : V} (h : N.graph.Adj u v) {e : E}
    (he : N.endpoints e = s(u, v))
    (hr : range (N.edgePath h) = range (N.arc e)) :
    N.edgePath h '' Ioo (0 : unitInterval) 1 =
      N.arc e '' Ioo (0 : unitInterval) 1 := by
  rw [← Path.range_sdiff_endpoints_eq_image_Ioo (N.edgePath_injective h),
    ← Path.range_sdiff_endpoints_eq_image_Ioo (N.arc_injective e), hr,
    N.endpoint_points he]

/-- Local embedding properties produce the genuine topological drawing
predicate; no face count is included in the input. -/
theorem isPlanarDrawing (hsimple : Injective N.endpoints) :
    N.graph.IsPlanarDrawing N.point (fun _ _ h => N.edgePath h) := by
  rw [SimpleGraph.isPlanarDrawing_iff]
  refine ⟨N.point_injective, fun _ _ h => N.edgePath_injective h, ?_, ?_, ?_⟩
  · intro u v h
    obtain ⟨e, he, hre⟩ := N.edgePath_spec h
    obtain ⟨f, hf, hrf⟩ := N.edgePath_spec h.symm
    have hfe : f = e := hsimple (hf.trans (Sym2.eq_swap.trans he.symm))
    rw [hrf, hre, hfe]
  · intro u v h w
    obtain ⟨e, he, hr⟩ := N.edgePath_spec h
    rw [N.edgePath_interior h he hr]
    exact N.vertex_avoiding e w
  · intro u v u' v' h h' hne
    obtain ⟨e, he, hr⟩ := N.edgePath_spec h
    obtain ⟨f, hf, hrf⟩ := N.edgePath_spec h'
    rw [N.edgePath_interior h he hr, N.edgePath_interior h' hf hrf]
    apply N.interiors_disjoint
    intro hef
    subst f
    exact hne (he.symm.trans hf)

theorem drawing_support (hsimple : Injective N.endpoints) :
    SimpleGraph.planarDrawingSet N.graph N.point (fun _ _ h => N.edgePath h) =
      N.support := by
  ext z
  simp only [SimpleGraph.mem_planarDrawingSet_iff, support, mem_union, mem_iUnion]
  constructor
  · rintro (hz | ⟨u, v, h, hz⟩)
    · exact Or.inl hz
    · obtain ⟨e, _, he⟩ := N.edgePath_spec h
      exact Or.inr ⟨e, he ▸ hz⟩
  · rintro (hz | ⟨e, hz⟩)
    · exact Or.inl hz
    · let h : N.graph.Adj (N.source e) (N.target e) := ⟨e, rfl⟩
      obtain ⟨f, hf, hrf⟩ := N.edgePath_spec h
      have hfe : f = e := hsimple hf
      refine Or.inr ⟨N.source e, N.target e, h, ?_⟩
      rw [hrf, hfe]
      exact hz

noncomputable def edgeEquiv (hsimple : Injective N.endpoints) :
    E ≃ N.graph.edgeSet := by
  let f : E → N.graph.edgeSet := fun e => ⟨N.endpoints e, by
    change N.graph.Adj (N.source e) (N.target e)
    exact ⟨e, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro e f hef
    exact hsimple (congrArg Subtype.val hef)
  · rintro ⟨p, hp⟩
    induction p using Sym2.ind with | _ u v =>
    obtain ⟨e, he⟩ := hp
    exact ⟨e, Subtype.ext he⟩

theorem edge_card (hsimple : Injective N.endpoints) :
    N.graph.edgeSet.ncard = Nat.card E := by
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr (N.edgeEquiv hsimple)).symm

/-- Actual complementary regions of an embedded finite arc network are finite. -/
theorem finite_regions [Finite V] (hsimple : Injective N.endpoints) :
    Finite (ConnectedComponents (↥N.supportᶜ)) := by
  rw [← N.drawing_support hsimple]
  exact (N.isPlanarDrawing hsimple).finite_connectedComponents_compl

/-- Euler's formula for the actual planar complement, allowing disconnected
networks and isolated vertices. -/
theorem euler [Finite V] (hsimple : Injective N.endpoints) :
    Nat.card V + Nat.card (ConnectedComponents (↥N.supportᶜ)) =
      Nat.card E + 1 + Nat.card N.graph.ConnectedComponent := by
  have h := (N.isPlanarDrawing hsimple).euler_formula
  rw [N.drawing_support hsimple, N.edge_card hsimple] at h
  exact h

/-- For a connected network the bounded and unbounded regions together
satisfy `V + R = E + 2`. -/
theorem euler_connected [Finite V] (hsimple : Injective N.endpoints)
    (hconn : N.graph.Connected) :
    Nat.card V + Nat.card (ConnectedComponents (↥N.supportᶜ)) = Nat.card E + 2 := by
  have h := N.euler hsimple
  rw [SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn] at h
  omega

end ArcNetwork
end Lollipop.PlaneTopology
