module

public import Mathlib

@[expose] public section

noncomputable section

/-!
# Ordered interval components of a compact set

A compact set in a conditionally complete linear order with finitely many
connected components is the union of exactly that many closed intervals.
The intervals are indexed from left to right, with strict gaps between
successive components. The unit-interval specialization is intended for
preimages of closed planar sets under an injective path.
-/

namespace Lollipop.PlaneTopology

open Set Function
open scoped Classical unitInterval

theorem compact_ordered_components {α : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] (S : Set α) (hS : IsCompact S)
    [Finite (ConnectedComponents (↥S))] :
    ∃ a b : Fin (Nat.card (ConnectedComponents (↥S))) → α,
      (∀ i, a i ≤ b i) ∧ (∀ i j, i < j → b i < a j) ∧ S = ⋃ i, Set.Icc (a i) (b i) := by
  classical
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  letI : Fintype (ConnectedComponents (↥S)) := Fintype.ofFinite _
  let p (q : ConnectedComponents (↥S)) : S := (ConnectedComponents.surjective_coe q).choose
  have hp (q : ConnectedComponents (↥S)) : ConnectedComponents.mk (p q) = q :=
    (ConnectedComponents.surjective_coe q).choose_spec
  let C (q : ConnectedComponents (↥S)) : Set α := Subtype.val '' connectedComponent (p q)
  have hsub (q : ConnectedComponents (↥S)) : C q ⊆ S := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have hnonempty (q : ConnectedComponents (↥S)) : (C q).Nonempty :=
    ⟨(p q).val, ⟨p q, mem_connectedComponent, rfl⟩⟩
  have hpre (q : ConnectedComponents (↥S)) : IsPreconnected (C q) :=
    isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
  have hcompact (q : ConnectedComponents (↥S)) : IsCompact (C q) := by
    have hcomp : IsCompact (connectedComponent (p q)) := isClosed_connectedComponent.isCompact
    exact hcomp.image continuous_subtype_val
  have hlabel (q : ConnectedComponents (↥S)) (x : S) (hx : x.val ∈ C q) :
      ConnectedComponents.mk x = q := by
    obtain ⟨y, hy, hyx⟩ := hx
    have heq : y = x := Subtype.ext hyx
    subst y
    exact (ConnectedComponents.coe_eq_coe'.mpr hy).trans (hp q)
  let lo (q : ConnectedComponents (↥S)) : α := sInf (C q)
  let hi (q : ConnectedComponents (↥S)) : α := sSup (C q)
  have hlo (q : ConnectedComponents (↥S)) : IsLeast (C q) (lo q) :=
    (hcompact q).isLeast_sInf (hnonempty q)
  have hhi (q : ConnectedComponents (↥S)) : IsGreatest (C q) (hi q) :=
    (hcompact q).isGreatest_sSup (hnonempty q)
  have hinterval (q : ConnectedComponents (↥S)) : C q = Set.Icc (lo q) (hi q) := by
    apply Set.Subset.antisymm
    · intro x hx
      exact ⟨(hlo q).2 hx, (hhi q).2 hx⟩
    · exact (hpre q).Icc_subset (hlo q).1 (hhi q).1
  have hlh (q : ConnectedComponents (↥S)) : lo q ≤ hi q := (hlo q).2 (hhi q).1
  have hlo_injective : Function.Injective lo := by
    intro q r hqr
    let x : S := ⟨lo q, hsub q (hlo q).1⟩
    have hxq : x.val ∈ C q := (hlo q).1
    have hxr : x.val ∈ C r := by
      change lo q ∈ C r
      rw [hqr]
      exact (hlo r).1
    exact (hlabel q x hxq).symm.trans (hlabel r x hxr)
  have hgap (q r : ConnectedComponents (↥S)) (hqr : lo q < lo r) : hi q < lo r := by
    by_contra hn
    have hrq : lo r ∈ C q := by
      rw [hinterval]
      exact ⟨hqr.le, le_of_not_gt hn⟩
    let x : S := ⟨lo r, hsub r (hlo r).1⟩
    have heq : q = r := (hlabel q x hrq).symm.trans (hlabel r x (hlo r).1)
    subst r
    exact lt_irrefl _ hqr
  let e₀ : Fin (Nat.card (ConnectedComponents (↥S))) ≃ ConnectedComponents (↥S) :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).symm
  let f : Fin (Nat.card (ConnectedComponents (↥S))) → α := fun i => lo (e₀ i)
  let e : Fin (Nat.card (ConnectedComponents (↥S))) ≃ ConnectedComponents (↥S) :=
    (Tuple.sort f).trans e₀
  let a : Fin (Nat.card (ConnectedComponents (↥S))) → α := fun i => lo (e i)
  let b : Fin (Nat.card (ConnectedComponents (↥S))) → α := fun i => hi (e i)
  have ha_mono : Monotone a := Tuple.monotone_sort f
  have ha_inj : Function.Injective a := hlo_injective.comp e.injective
  have ha_strict : StrictMono a := by
    intro i j hij
    apply lt_of_le_of_ne (ha_mono hij.le)
    exact fun heq => (ne_of_lt hij) (ha_inj heq)
  refine ⟨a, b, fun i => hlh (e i), ?_, ?_⟩
  · intro i j hij
    exact hgap (e i) (e j) (ha_strict hij)
  · ext x
    constructor
    · intro hx
      let y : S := ⟨x, hx⟩
      let q : ConnectedComponents (↥S) := ConnectedComponents.mk y
      have hy : y ∈ connectedComponent (p q) :=
        ConnectedComponents.coe_eq_coe'.mp (hp q).symm
      have hxq : x ∈ C q := ⟨y, hy, rfl⟩
      refine Set.mem_iUnion.mpr ⟨e.symm q, ?_⟩
      change x ∈ Set.Icc (lo (e (e.symm q))) (hi (e (e.symm q)))
      rw [e.apply_symm_apply, ← hinterval]
      exact hxq
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      apply hsub (e i)
      rw [hinterval]
      exact hi

/-- The component intervals have endpoints already in the unit interval,
and their number is exactly the connected-component cardinality. -/
theorem compact_unitInterval_components (S : Set unitInterval) (hS : IsCompact S)
    [Finite (ConnectedComponents (↥S))] :
    ∃ a b : Fin (Nat.card (ConnectedComponents (↥S))) → unitInterval,
      (∀ i, a i ≤ b i) ∧ (∀ i j, i < j → b i < a j) ∧ S = ⋃ i, Set.Icc (a i) (b i) := by
  letI : Fact ((0 : ℝ) ≤ 1) := ⟨by norm_num⟩
  exact compact_ordered_components S hS

end Lollipop.PlaneTopology
