module

public import Lollipop.PlaneArcSubdivision

@[expose] public section

noncomputable section

/-!
# Subdividing finitely intersecting arcs at ordered cut parameters

Cut vertices are actual points of the complex plane, so coincident cuts on
several arcs become a single vertex. No transversality condition is needed.
The cuts must include both endpoints and every intersection with another arc.
-/

namespace Lollipop.PlaneTopology

open Set Function
open scoped BigOperators Classical unitInterval

structure ArcFamily (E : Type*) where
  source : E → ℂ
  target : E → ℂ
  arc : ∀ e, Path (source e) (target e)
  injective : ∀ e, Injective (arc e)

namespace ArcFamily

variable {E : Type*} (F : ArcFamily E)

def support : Set ℂ := ⋃ e, range (F.arc e)

/-- Finite, strictly ordered cut parameters. `crossings` concerns equality
of actual points on distinct original arcs, including endpoint intersections. -/
structure Cuts where
  size : E → ℕ
  size_pos : ∀ e, 0 < size e
  parameter : ∀ e, Fin (size e + 1) ↪o unitInterval
  first : ∀ e, parameter e 0 = 0
  last : ∀ e, parameter e (Fin.last (size e)) = 1
  crossings : ∀ e f, e ≠ f → ∀ u v : unitInterval,
    F.arc e u = F.arc f v → ∃ i, parameter e i = u

namespace Cuts

variable {F}
variable (C : F.Cuts)

abbrev CutIndex := Σ e, Fin (C.size e + 1)

abbrev Edge := Σ e, Fin (C.size e)

def cutPoint (k : C.CutIndex) : ℂ := F.arc k.1 (C.parameter k.1 k.2)

def vertexSet : Set ℂ := range C.cutPoint

theorem vertexSet_subset_support : C.vertexSet ⊆ F.support := by
  rintro z ⟨⟨e, i⟩, rfl⟩
  exact mem_iUnion.mpr ⟨e, mem_range_self (C.parameter e i)⟩

abbrev Vertex := ↥C.vertexSet

def vertex (e : E) (i : Fin (C.size e + 1)) : C.Vertex :=
  ⟨F.arc e (C.parameter e i), ⟨⟨e, i⟩, rfl⟩⟩

theorem vertex_first_val (e : E) : (C.vertex e 0).val = F.source e := by
  change F.arc e (C.parameter e 0) = F.source e
  rw [C.first, Path.source]

theorem vertex_last_val (e : E) :
    (C.vertex e (Fin.last (C.size e))).val = F.target e := by
  change F.arc e (C.parameter e (Fin.last (C.size e))) = F.target e
  rw [C.last, Path.target]

instance finite_vertices [Finite E] : Finite C.Vertex := by
  apply Finite.of_surjective (fun k : C.CutIndex => C.vertex k.1 k.2)
  rintro ⟨z, k, hk⟩
  exact ⟨k, Subtype.ext hk⟩

noncomputable instance fintype_vertices [Fintype E] : Fintype C.Vertex :=
  Fintype.ofFinite _

theorem no_parameter_between (e : E) (i : Fin (C.size e)) (j : Fin (C.size e + 1)) :
    ¬ (C.parameter e i.castSucc < C.parameter e j ∧
      C.parameter e j < C.parameter e i.succ) := by
  rintro ⟨h₁, h₂⟩
  have h₁' : i.castSucc < j := (C.parameter e).lt_iff_lt.mp h₁
  have h₂' : j < i.succ := (C.parameter e).lt_iff_lt.mp h₂
  have hval₁ : i.val < j.val := h₁'
  have hval₂ : j.val < i.val + 1 := h₂'
  omega

theorem parameter_of_vertex (e : E) (u : unitInterval)
    (hu : F.arc e u ∈ C.vertexSet) : ∃ i, C.parameter e i = u := by
  obtain ⟨⟨f, j⟩, hj⟩ := hu
  by_cases hef : e = f
  · subst f
    exact ⟨j, F.injective e hj⟩
  · exact C.crossings e f hef u (C.parameter f j) hj.symm

theorem parameter_cover (e : E) (u : unitInterval) :
    ∃ i : Fin (C.size e),
      C.parameter e i.castSucc ≤ u ∧ u ≤ C.parameter e i.succ := by
  have aux : ∀ j : Fin (C.size e + 1), u ≤ C.parameter e j →
      ∃ i : Fin (C.size e),
        C.parameter e i.castSucc ≤ u ∧ u ≤ C.parameter e i.succ := by
    intro j
    induction j using Fin.induction with
    | zero =>
      intro hu
      have hu₀ : u = 0 := le_antisymm (C.first e ▸ hu) (unitInterval.nonneg u)
      refine ⟨⟨0, C.size_pos e⟩, ?_, ?_⟩
      · simpa only [hu₀, show (⟨0, C.size_pos e⟩ : Fin (C.size e)).castSucc = 0 from rfl,
          C.first e] using (le_refl (0 : unitInterval))
      · rw [hu₀]
        exact unitInterval.nonneg _
    | succ j ih =>
      intro hu
      by_cases hj : u ≤ C.parameter e j.castSucc
      · exact ih hj
      · exact ⟨j, (lt_of_not_ge hj).le, hu⟩
  apply aux (Fin.last (C.size e))
  rw [C.last]
  exact unitInterval.le_one u

def edgeSource (k : C.Edge) : C.Vertex := C.vertex k.1 k.2.castSucc

def edgeTarget (k : C.Edge) : C.Vertex := C.vertex k.1 k.2.succ

noncomputable def edgeArc (k : C.Edge) :
    Path (C.edgeSource k).val (C.edgeTarget k).val :=
  (F.arc k.1).subpath (C.parameter k.1 k.2.castSucc) (C.parameter k.1 k.2.succ)

theorem edgeArc_injective (k : C.Edge) : Injective (C.edgeArc k) := by
  apply (Path.injective_subpath_iff (F.injective k.1) _ _).mpr
  apply (C.parameter k.1).injective.ne
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_succ] at hv
  omega

theorem edgeArc_range (k : C.Edge) :
    range (C.edgeArc k) = F.arc k.1 ''
      Icc (C.parameter k.1 k.2.castSucc) (C.parameter k.1 k.2.succ) := by
  apply Path.range_subpath_of_le
  exact (C.parameter k.1).monotone (by
    change k.2.val ≤ k.2.val + 1
    omega)

theorem edgeArc_interior {k : C.Edge} {z : ℂ}
    (hz : z ∈ C.edgeArc k '' Ioo (0 : unitInterval) 1) :
    ∃ u : unitInterval,
      C.parameter k.1 k.2.castSucc < u ∧ u < C.parameter k.1 k.2.succ ∧
        F.arc k.1 u = z := by
  have hr := image_subset_range _ _ hz
  rw [C.edgeArc_range] at hr
  obtain ⟨u, hu, huz⟩ := hr
  have hend := hz
  rw [← Path.range_sdiff_endpoints_eq_image_Ioo (C.edgeArc_injective k)] at hend
  have hu₀ : u ≠ C.parameter k.1 k.2.castSucc := by
    intro h
    apply hend.2
    left
    rw [← huz, h]
    rfl
  have hu₁ : u ≠ C.parameter k.1 k.2.succ := by
    intro h
    apply hend.2
    right
    rw [← huz, h]
    rfl
  exact ⟨u, lt_of_le_of_ne hu.1 hu₀.symm, lt_of_le_of_ne hu.2 hu₁, huz⟩

theorem vertex_avoiding (k : C.Edge) (v : C.Vertex) :
    v.val ∉ C.edgeArc k '' Ioo (0 : unitInterval) 1 := by
  intro hv
  obtain ⟨u, hu₀, hu₁, huv⟩ := C.edgeArc_interior hv
  obtain ⟨j, hj⟩ := C.parameter_of_vertex k.1 u (huv.symm ▸ v.property)
  rw [← hj] at hu₀ hu₁
  exact C.no_parameter_between k.1 k.2 j ⟨hu₀, hu₁⟩

theorem interiors_disjoint : Pairwise fun k l : C.Edge =>
    Disjoint (C.edgeArc k '' Ioo (0 : unitInterval) 1)
      (C.edgeArc l '' Ioo (0 : unitInterval) 1) := by
  rintro ⟨e, i⟩ ⟨f, j⟩ hne
  apply Set.disjoint_left.mpr
  intro z hz hw
  obtain ⟨u, hu₀, hu₁, huz⟩ := C.edgeArc_interior hz
  obtain ⟨v, hv₀, hv₁, hvz⟩ := C.edgeArc_interior hw
  by_cases hef : e = f
  · subst f
    have huv : u = v := F.injective e (huz.trans hvz.symm)
    subst v
    have hij : i ≠ j := fun h => hne (Sigma.ext rfl (heq_of_eq h))
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hstep : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        exact hij
      have hparam := (C.parameter e).monotone hstep
      exact (not_lt_of_ge (hparam.trans hv₀.le)) hu₁
    · have hstep : j.succ ≤ i.castSucc := by
        change j.val + 1 ≤ i.val
        exact hji
      have hparam := (C.parameter e).monotone hstep
      exact (not_lt_of_ge (hparam.trans hu₀.le)) hv₁
  · obtain ⟨l, hl⟩ := C.crossings e f hef u v (huz.trans hvz.symm)
    rw [← hl] at hu₀ hu₁
    exact C.no_parameter_between e i l ⟨hu₀, hu₁⟩

/-- Ordered subdivision turns the original paths into an embedded arc network. -/
noncomputable def network : ArcNetwork C.Vertex C.Edge where
  point := Subtype.val
  source := C.edgeSource
  target := C.edgeTarget
  arc := C.edgeArc
  point_injective := Subtype.val_injective
  arc_injective := C.edgeArc_injective
  vertex_avoiding := C.vertex_avoiding
  interiors_disjoint := C.interiors_disjoint

theorem network_support : C.network.support = F.support := by
  ext z
  simp only [ArcNetwork.support, support, mem_union, mem_iUnion]
  constructor
  · rintro (⟨v, rfl⟩ | ⟨⟨e, i⟩, hz⟩)
    · obtain ⟨⟨e, j⟩, hj⟩ := v.property
      exact ⟨e, C.parameter e j, hj⟩
    · change z ∈ range (C.edgeArc ⟨e, i⟩) at hz
      rw [C.edgeArc_range] at hz
      exact ⟨e, image_subset_range _ _ hz⟩
  · rintro ⟨e, u, huz⟩
    obtain ⟨i, hi⟩ := C.parameter_cover e u
    right
    refine ⟨⟨e, i⟩, ?_⟩
    change z ∈ range (C.edgeArc ⟨e, i⟩)
    rw [C.edgeArc_range]
    exact ⟨u, hi, huz⟩

theorem reachable_first (e : E) (i : Fin (C.size e + 1)) :
    C.network.graph.Reachable (C.vertex e 0) (C.vertex e i) := by
  induction i using Fin.induction with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ i ih =>
    apply ih.trans
    apply SimpleGraph.Adj.reachable
    exact ⟨⟨e, i⟩, rfl⟩

/-- Every two cut vertices on the same original arc are graph-connected. -/
theorem reachable_on_arc (e : E) (i j : Fin (C.size e + 1)) :
    C.network.graph.Reachable (C.vertex e i) (C.vertex e j) :=
  (C.reachable_first e i).symm.trans (C.reachable_first e j)

include C in
theorem finite_regions [Finite E] :
    Finite (ConnectedComponents (↥F.supportᶜ)) := by
  rw [← C.network_support]
  exact C.network.finite_regions_of_finite

/-- Region count after finite subdivision, including all multiple-point
intersections as one actual vertex. -/
theorem euler_connected [Fintype E] (h : C.network.graph.Connected) :
    C.vertexSet.ncard + Nat.card (ConnectedComponents (↥F.supportᶜ)) =
      (∑ e, C.size e) + 2 := by
  have he := C.network.euler_connected_of_finite h
  rw [C.network_support, Nat.card_coe_set_eq] at he
  have hedge : Nat.card C.Edge = ∑ e, C.size e := by
    simp only [Edge, Nat.card_sigma, Nat.card_fin]
  rw [hedge] at he
  exact he

end Cuts
end ArcFamily
end Lollipop.PlaneTopology
