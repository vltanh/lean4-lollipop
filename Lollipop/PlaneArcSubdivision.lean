module

public import Lollipop.PlaneArcNetwork

@[expose] public section

noncomputable section

/-!
# Removing parallel arcs by midpoint subdivision

Every arc receives one private interior vertex. Its two halves therefore
have distinct unordered endpoint pairs, even when the original network
has parallel edges. The subdivision preserves the actual subset of the plane.
-/

namespace Lollipop.PlaneTopology.ArcNetwork

open Set Function
open scoped Classical unitInterval

variable {V E : Type*} (N : ArcNetwork V E)

def midpoint : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

theorem midpoint_pos : (0 : unitInterval) < midpoint := by
  change (0 : ℝ) < 1 / 2
  norm_num

theorem midpoint_lt_one : midpoint < (1 : unitInterval) := by
  change (1 / 2 : ℝ) < 1
  norm_num

def halfEndpoint (e : E) : Bool → V
  | false => N.source e
  | true => N.target e

def splitPoint : V ⊕ E → ℂ
  | .inl v => N.point v
  | .inr e => N.arc e midpoint

def splitSource (k : E × Bool) : V ⊕ E := .inl (N.halfEndpoint k.1 k.2)

def splitTarget (_N : ArcNetwork V E) (k : E × Bool) : V ⊕ E := .inr k.1

noncomputable def splitArc (k : E × Bool) :
    Path (N.splitPoint (N.splitSource k)) (N.splitPoint (N.splitTarget k)) := by
  rcases k with ⟨e, b⟩
  cases b
  · exact ((N.arc e).subpath 0 midpoint).cast (N.arc e).source.symm rfl
  · exact ((N.arc e).subpath 1 midpoint).cast (N.arc e).target.symm rfl

theorem splitArc_range_false (e : E) :
    range (N.splitArc (e, false)) = N.arc e '' Icc 0 midpoint := by
  change range ((N.arc e).subpath 0 midpoint) = _
  exact Path.range_subpath_of_le _ _ _ midpoint_pos.le

theorem splitArc_range_true (e : E) :
    range (N.splitArc (e, true)) = N.arc e '' Icc midpoint 1 := by
  change range ((N.arc e).subpath 1 midpoint) = _
  exact Path.range_subpath_of_ge _ _ _ midpoint_lt_one.le

theorem splitArc_injective (k : E × Bool) : Injective (N.splitArc k) := by
  rcases k with ⟨e, b⟩
  cases b
  · change Injective ((N.arc e).subpath 0 midpoint)
    exact (Path.injective_subpath_iff (N.arc_injective e) _ _).mpr midpoint_pos.ne
  · change Injective ((N.arc e).subpath 1 midpoint)
    exact (Path.injective_subpath_iff (N.arc_injective e) _ _).mpr
      midpoint_lt_one.ne'

theorem splitPoint_injective : Injective N.splitPoint := by
  intro x y hxy
  cases x with
  | inl v =>
    cases y with
    | inl w => exact congrArg Sum.inl (N.point_injective hxy)
    | inr e =>
      exact (N.vertex_avoiding e v
        ⟨midpoint, ⟨midpoint_pos, midpoint_lt_one⟩, hxy.symm⟩).elim
  | inr e =>
    cases y with
    | inl v =>
      exact (N.vertex_avoiding e v
        ⟨midpoint, ⟨midpoint_pos, midpoint_lt_one⟩, hxy⟩).elim
    | inr f =>
      by_cases hef : e = f
      · exact congrArg Sum.inr hef
      · exact (Set.disjoint_left.mp (N.interiors_disjoint hef)
          ⟨midpoint, ⟨midpoint_pos, midpoint_lt_one⟩, rfl⟩
          ⟨midpoint, ⟨midpoint_pos, midpoint_lt_one⟩, hxy.symm⟩).elim

theorem splitArc_interior_false {e : E} {z : ℂ}
    (hz : z ∈ N.splitArc (e, false) '' Ioo (0 : unitInterval) 1) :
    ∃ t : unitInterval, 0 < t ∧ t < midpoint ∧ N.arc e t = z := by
  have hr := image_subset_range _ _ hz
  rw [N.splitArc_range_false] at hr
  obtain ⟨t, ht, htz⟩ := hr
  have hend := hz
  rw [← Path.range_sdiff_endpoints_eq_image_Ioo (N.splitArc_injective (e, false))] at hend
  have ht₀ : t ≠ 0 := by
    intro he
    apply hend.2
    left
    rw [← htz, he]
    exact (N.arc e).source
  have htm : t ≠ midpoint := by
    intro he
    apply hend.2
    right
    rw [← htz, he]
    rfl
  exact ⟨t, lt_of_le_of_ne ht.1 ht₀.symm, lt_of_le_of_ne ht.2 htm, htz⟩

theorem splitArc_interior_true {e : E} {z : ℂ}
    (hz : z ∈ N.splitArc (e, true) '' Ioo (0 : unitInterval) 1) :
    ∃ t : unitInterval, midpoint < t ∧ t < 1 ∧ N.arc e t = z := by
  have hr := image_subset_range _ _ hz
  rw [N.splitArc_range_true] at hr
  obtain ⟨t, ht, htz⟩ := hr
  have hend := hz
  rw [← Path.range_sdiff_endpoints_eq_image_Ioo (N.splitArc_injective (e, true))] at hend
  have htm : t ≠ midpoint := by
    intro he
    apply hend.2
    right
    rw [← htz, he]
    rfl
  have ht₁ : t ≠ 1 := by
    intro he
    apply hend.2
    left
    rw [← htz, he]
    exact (N.arc e).target
  exact ⟨t, lt_of_le_of_ne ht.1 htm.symm, lt_of_le_of_ne ht.2 ht₁, htz⟩

theorem splitArc_interior_subset (k : E × Bool) :
    N.splitArc k '' Ioo (0 : unitInterval) 1 ⊆
      N.arc k.1 '' Ioo (0 : unitInterval) 1 := by
  intro z hz
  rcases k with ⟨e, b⟩
  cases b
  · obtain ⟨t, ht₀, htm, htz⟩ := N.splitArc_interior_false hz
    exact ⟨t, ⟨ht₀, htm.trans midpoint_lt_one⟩, htz⟩
  · obtain ⟨t, htm, ht₁, htz⟩ := N.splitArc_interior_true hz
    exact ⟨t, ⟨midpoint_pos.trans htm, ht₁⟩, htz⟩

theorem midpoint_notMem_splitArc_interior (e : E) (b : Bool) :
    N.arc e midpoint ∉ N.splitArc (e, b) '' Ioo (0 : unitInterval) 1 := by
  intro hz
  cases b
  · obtain ⟨t, _, htm, htz⟩ := N.splitArc_interior_false hz
    exact htm.ne (N.arc_injective e htz)
  · obtain ⟨t, htm, _, htz⟩ := N.splitArc_interior_true hz
    exact htm.ne' (N.arc_injective e htz)

theorem split_vertex_avoiding (k : E × Bool) (v : V ⊕ E) :
    N.splitPoint v ∉ N.splitArc k '' Ioo (0 : unitInterval) 1 := by
  intro hz
  cases v with
  | inl v => exact N.vertex_avoiding k.1 v (N.splitArc_interior_subset k hz)
  | inr e =>
    by_cases he : e = k.1
    · subst e
      exact N.midpoint_notMem_splitArc_interior k.1 k.2 hz
    · exact Set.disjoint_left.mp (N.interiors_disjoint he)
        ⟨midpoint, ⟨midpoint_pos, midpoint_lt_one⟩, rfl⟩
        (N.splitArc_interior_subset k hz)

theorem split_interiors_disjoint : Pairwise fun k l : E × Bool =>
    Disjoint (N.splitArc k '' Ioo (0 : unitInterval) 1)
      (N.splitArc l '' Ioo (0 : unitInterval) 1) := by
  rintro ⟨e, b⟩ ⟨f, c⟩ hne
  by_cases hef : e = f
  · subst f
    cases b <;> cases c
    · exact (hne rfl).elim
    · apply Set.disjoint_left.mpr
      intro z hz hw
      obtain ⟨s, _, hsm, hsz⟩ := N.splitArc_interior_false hz
      obtain ⟨t, hmt, _, htz⟩ := N.splitArc_interior_true hw
      have heq := N.arc_injective e (hsz.trans htz.symm)
      exact (hsm.trans hmt).ne heq
    · apply Set.disjoint_left.mpr
      intro z hz hw
      obtain ⟨s, hms, _, hsz⟩ := N.splitArc_interior_true hz
      obtain ⟨t, _, htm, htz⟩ := N.splitArc_interior_false hw
      have heq := N.arc_injective e (hsz.trans htz.symm)
      exact (htm.trans hms).ne heq.symm
    · exact (hne rfl).elim
  · exact (N.interiors_disjoint hef).mono
      (N.splitArc_interior_subset (e, b)) (N.splitArc_interior_subset (f, c))

/-- Subdivide each arc once at a private interior vertex. -/
noncomputable def subdivision : ArcNetwork (V ⊕ E) (E × Bool) where
  point := N.splitPoint
  source := N.splitSource
  target := N.splitTarget
  arc := N.splitArc
  point_injective := N.splitPoint_injective
  arc_injective := N.splitArc_injective
  vertex_avoiding := N.split_vertex_avoiding
  interiors_disjoint := N.split_interiors_disjoint

theorem subdivision_simple : Injective N.subdivision.endpoints := by
  rintro ⟨e, b⟩ ⟨f, c⟩ h
  rcases Sym2.eq_iff.mp h with ⟨hs, ht⟩ | ⟨hs, _⟩
  · have hef : e = f := Sum.inr.inj ht
    subst f
    have hbc : b = c := by
      have he := Sum.inl.inj hs
      cases b <;> cases c
      · rfl
      · exact (N.source_ne_target e he).elim
      · exact (N.source_ne_target e he.symm).elim
      · rfl
    exact congrArg (fun b => (e, b)) hbc
  · change (Sum.inl (N.halfEndpoint e b) : V ⊕ E) = Sum.inr f at hs
    cases hs

theorem subdivision_support : N.subdivision.support = N.support := by
  ext z
  simp only [support, mem_union, mem_iUnion]
  constructor
  · rintro (⟨v, hv⟩ | ⟨⟨e, b⟩, hz⟩)
    · cases v with
      | inl v => exact Or.inl ⟨v, hv⟩
      | inr e => exact Or.inr ⟨e, midpoint, hv⟩
    · right
      refine ⟨e, ?_⟩
      change z ∈ range (N.splitArc (e, b)) at hz
      cases b
      · rw [N.splitArc_range_false] at hz
        exact image_subset_range _ _ hz
      · rw [N.splitArc_range_true] at hz
        exact image_subset_range _ _ hz
  · rintro (⟨v, hv⟩ | ⟨e, t, htz⟩)
    · exact Or.inl ⟨Sum.inl v, hv⟩
    · right
      by_cases ht : t ≤ midpoint
      · refine ⟨(e, false), ?_⟩
        change z ∈ range (N.splitArc (e, false))
        rw [N.splitArc_range_false]
        exact ⟨t, ⟨unitInterval.nonneg t, ht⟩, htz⟩
      · refine ⟨(e, true), ?_⟩
        change z ∈ range (N.splitArc (e, true))
        rw [N.splitArc_range_true]
        exact ⟨t, ⟨(lt_of_not_ge ht).le, unitInterval.le_one t⟩, htz⟩

/-- Finiteness holds for all finite embedded arc networks, including parallel
arcs; it is a theorem about the actual complement. -/
theorem finite_regions_of_finite [Finite V] [Finite E] :
    Finite (ConnectedComponents (↥N.supportᶜ)) := by
  rw [← N.subdivision_support]
  exact N.subdivision.finite_regions N.subdivision_simple

theorem subdivision_adj_false (e : E) :
    N.subdivision.graph.Adj (.inl (N.source e)) (.inr e) :=
  ⟨(e, false), rfl⟩

theorem subdivision_adj_true (e : E) :
    N.subdivision.graph.Adj (.inl (N.target e)) (.inr e) :=
  ⟨(e, true), rfl⟩

theorem subdivision_reachable_of_adj {v w : V} (h : N.graph.Adj v w) :
    N.subdivision.graph.Reachable (.inl v) (.inl w) := by
  obtain ⟨e, he⟩ := h
  rcases Sym2.eq_iff.mp he with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · subst v
    subst w
    exact (N.subdivision_adj_false e).reachable.trans
      (N.subdivision_adj_true e).symm.reachable
  · subst w
    subst v
    exact (N.subdivision_adj_true e).reachable.trans
      (N.subdivision_adj_false e).symm.reachable

theorem subdivision_reachable {v w : V} (h : N.graph.Reachable v w) :
    N.subdivision.graph.Reachable (.inl v) (.inl w) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h p ih => exact (N.subdivision_reachable_of_adj h).trans ih

theorem subdivision_connected (h : N.graph.Connected) : N.subdivision.graph.Connected := by
  obtain ⟨v⟩ := h.nonempty
  have hreach (y : V ⊕ E) : N.subdivision.graph.Reachable (Sum.inl v) y := by
    cases y with
    | inl w => exact N.subdivision_reachable (h v w)
    | inr e =>
      exact (N.subdivision_reachable (h v (N.source e))).trans
        (N.subdivision_adj_false e).reachable
  exact @SimpleGraph.Connected.mk _ N.subdivision.graph
    (fun a b => (hreach a).symm.trans (hreach b)) ⟨Sum.inl v⟩

/-- The continuous-plane Euler formula for arbitrary finite embedded arcs,
with parallel arcs allowed. -/
theorem euler_connected_of_finite [Finite V] [Finite E] (h : N.graph.Connected) :
    Nat.card V + Nat.card (ConnectedComponents (↥N.supportᶜ)) = Nat.card E + 2 := by
  have he := N.subdivision.euler_connected N.subdivision_simple (N.subdivision_connected h)
  rw [N.subdivision_support, Nat.card_sum, Nat.card_prod] at he
  have hb : Nat.card Bool = 2 := by simp
  rw [hb] at he
  omega

end Lollipop.PlaneTopology.ArcNetwork
