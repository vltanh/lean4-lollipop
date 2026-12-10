module

public import Lollipop.PlaneArcIntervalInsertion
public import Lollipop.PlaneComponentGluing
public import PaperLib.Topology.Path.Arc

@[expose] public section

noncomputable section

/-!
# Inserting a circle with an attached arc

The proof first inserts the attached arc and then the two halves of the
circle. Component gluing at their endpoints gives the exact overlap budget.
The curves may overlap the old compact set along arbitrary closed subsets.
-/

namespace Lollipop.PlaneTopology

open Set Function
open scoped Classical unitInterval

/-- Two arcs forming a circle increase the region number by at most the
number of components in their overlap with the old compact set, provided
their common initial point already belongs to that set. -/
theorem cycle_insertion_le_components (K : Set ℂ)
    [Finite (ConnectedComponents (↥(Kᶜ)))] (hK : IsCompact K)
    {a b : ℂ} (α β : Path a b) (hα : Injective α) (hβ : Injective β)
    (hinter : range α ∩ range β = {a, b}) (ha : a ∈ K)
    [Finite (ConnectedComponents (↥(K ∩ range α)))]
    [Finite (ConnectedComponents (↥(K ∩ range β)))] :
    Finite (ConnectedComponents (↥((K ∪ (range α ∪ range β))ᶜ))) ∧
      Nat.card (ConnectedComponents (↥((K ∪ (range α ∪ range β))ᶜ))) ≤
        Nat.card (ConnectedComponents (↥(Kᶜ))) +
          Nat.card (ConnectedComponents (↥(K ∩ (range α ∪ range β)))) := by
  let P := K ∩ range α
  let Q := K ∩ range β
  have haP : a ∈ P := ⟨ha, 0, α.source⟩
  have haQ : a ∈ Q := ⟨ha, 0, β.source⟩
  have hp : 0 < Nat.card (ConnectedComponents (↥P)) := components_card_pos_of_mem P haP
  have hq : 0 < Nat.card (ConnectedComponents (↥Q)) := components_card_pos_of_mem Q haQ
  have hPQ : P ∪ Q = K ∩ (range α ∪ range β) := by
    ext z
    simp only [P, Q, mem_inter_iff, mem_union]
    tauto
  have hPQsub : P ∩ Q ⊆ {a, b} := by
    intro z hz
    rw [← hinter]
    exact ⟨hz.1.2, hz.2.2⟩
  have hPQfinite := ((Set.finite_singleton b).insert a).subset hPQsub
  have hlower := components_union_lower_bound P Q
    (hK.inter_right (isCompact_range α.continuous).isClosed)
    (hK.inter_right (isCompact_range β.continuous).isClosed) hPQfinite
  rw [hPQ] at hlower
  have hoverlap : (K ∪ range α) ∩ range β = insert b Q := by
    rw [union_inter_distrib_right, hinter]
    change Q ∪ {a, b} = insert b Q
    ext z
    constructor
    · rintro (hz | hz | hz)
      · exact Or.inr hz
      · subst z
        exact Or.inr haQ
      · exact Or.inl hz
    · rintro (hz | hz)
      · exact Or.inr (Or.inr hz)
      · exact Or.inl hz
  obtain ⟨hfirstFinite, hfirst⟩ := arc_insertion_le_components_sub_one K hK α hα
  letI := hfirstFinite
  obtain ⟨hinsertFinite, hinsert⟩ := components_insert_le Q b
  haveI : Finite (ConnectedComponents (↥((K ∪ range α) ∩ range β))) := by
    rw [hoverlap]
    exact hinsertFinite
  obtain ⟨hsecondFinite, hsecond⟩ := arc_insertion_le_components_sub_one
    (K ∪ range α) (hK.union (isCompact_range α.continuous)) β hβ
  rw [hoverlap, union_assoc] at hsecond
  rw [union_assoc] at hsecondFinite
  refine ⟨hsecondFinite, ?_⟩
  by_cases hb : b ∈ K
  · have hbQ : b ∈ Q := ⟨hb, 1, β.target⟩
    rw [Set.insert_eq_of_mem hbQ] at hsecond
    have hcard : (P ∩ Q).ncard ≤ 2 := by
      exact (Set.ncard_le_ncard hPQsub ((Set.finite_singleton b).insert a)).trans
        (by simp [Path.source_ne_target_of_injective hα])
    change Nat.card (ConnectedComponents (↥((K ∪ range α)ᶜ))) ≤
      Nat.card (ConnectedComponents (↥(Kᶜ))) +
        (Nat.card (ConnectedComponents (↥P)) - 1) at hfirst
    omega
  · have hsub : P ∩ Q ⊆ {a} := by
      intro z hz
      rcases hPQsub hz with hza | hzb
      · exact hza
      · exact (hb (hzb ▸ hz.1.1)).elim
    have hcard : (P ∩ Q).ncard ≤ 1 := by
      simpa only [Set.ncard_singleton] using
        Set.ncard_le_ncard hsub (Set.finite_singleton a)
    change Nat.card (ConnectedComponents (↥((K ∪ range α)ᶜ))) ≤
      Nat.card (ConnectedComponents (↥(Kᶜ))) +
        (Nat.card (ConnectedComponents (↥P)) - 1) at hfirst
    omega

/-- Adding a circle with an attached injective arc has an overlap-component
budget, including arbitrary overlaps with the old compact set. -/
theorem lollipop_insertion_le_components (K : Set ℂ)
    [Finite (ConnectedComponents (↥(Kᶜ)))] (hK : IsCompact K)
    {o a b : ℂ} (δ : Path o a) (α β : Path a b)
    (hδ : Injective δ) (hα : Injective α) (hβ : Injective β)
    (hcycle : range α ∩ range β = {a, b})
    (htail : range δ ∩ (range α ∪ range β) = {a}) (ho : o ∈ K)
    [Finite (ConnectedComponents (↥(K ∩ range δ)))]
    [Finite (ConnectedComponents (↥(K ∩ range α)))]
    [Finite (ConnectedComponents (↥(K ∩ range β)))] :
    Finite (ConnectedComponents (↥((K ∪ (range δ ∪ (range α ∪ range β)))ᶜ))) ∧
      Nat.card (ConnectedComponents (↥((K ∪ (range δ ∪ (range α ∪ range β)))ᶜ))) ≤
        Nat.card (ConnectedComponents (↥(Kᶜ))) +
          Nat.card (ConnectedComponents (↥(K ∩ (range δ ∪ (range α ∪ range β))))) := by
  let L := range α ∪ range β
  let P := K ∩ range δ
  let Q := K ∩ L
  have hL : IsCompact L := (isCompact_range α.continuous).union (isCompact_range β.continuous)
  have hQ : Q = (K ∩ range α) ∪ (K ∩ range β) := by
    ext z
    simp only [Q, L, mem_inter_iff, mem_union]
    tauto
  haveI : Finite (ConnectedComponents (↥Q)) := by
    rw [hQ]
    exact finite_components_union _ _
  have hoP : o ∈ P := ⟨ho, 0, δ.source⟩
  have hp : 0 < Nat.card (ConnectedComponents (↥P)) := components_card_pos_of_mem P hoP
  have hPa : a ∈ range δ := ⟨1, δ.target⟩
  have hQa : a ∈ L := Or.inl ⟨0, α.source⟩
  have hPQ : P ∪ Q = K ∩ (range δ ∪ L) := by
    ext z
    simp only [P, Q, mem_inter_iff, mem_union]
    tauto
  have hPQsub : P ∩ Q ⊆ {a} := by
    intro z hz
    rw [← htail]
    exact ⟨hz.1.2, hz.2.2⟩
  have hlower := components_union_lower_bound P Q
    (hK.inter_right (isCompact_range δ.continuous).isClosed)
    (hK.inter_right hL.isClosed) ((Set.finite_singleton a).subset hPQsub)
  rw [hPQ] at hlower
  have hoverlap : (K ∪ range δ) ∩ L = insert a Q := by
    rw [union_inter_distrib_right, htail]
    change Q ∪ {a} = insert a Q
    ext z
    simp only [mem_union, mem_singleton_iff, mem_insert_iff]
    tauto
  have harc (γ : Path a b) (hsub : range γ ⊆ L) :
      (K ∪ range δ) ∩ range γ = insert a (K ∩ range γ) := by
    ext z
    constructor
    · rintro ⟨hz | hz, hγz⟩
      · exact Or.inr ⟨hz, hγz⟩
      · have hz' : z ∈ ({a} : Set ℂ) := htail ▸ (show z ∈ range δ ∩ L from ⟨hz, hsub hγz⟩)
        exact Or.inl hz'
    · rintro (hz | hz)
      · subst z
        exact ⟨Or.inr hPa, 0, γ.source⟩
      · exact ⟨Or.inl hz.1, hz.2⟩
  have hαsub : range α ⊆ L := subset_union_left
  have hβsub : range β ⊆ L := subset_union_right
  haveI : Finite (ConnectedComponents (↥((K ∪ range δ) ∩ range α))) := by
    rw [harc α hαsub]
    exact (components_insert_le (K ∩ range α) a).1
  haveI : Finite (ConnectedComponents (↥((K ∪ range δ) ∩ range β))) := by
    rw [harc β hβsub]
    exact (components_insert_le (K ∩ range β) a).1
  obtain ⟨hfirstFinite, hfirst⟩ := arc_insertion_le_components_sub_one K hK δ hδ
  letI := hfirstFinite
  obtain ⟨hsecondFinite, hsecond⟩ := cycle_insertion_le_components
    (K ∪ range δ) (hK.union (isCompact_range δ.continuous)) α β hα hβ hcycle
      (Or.inr hPa)
  change Finite (ConnectedComponents (↥(((K ∪ range δ) ∪ L)ᶜ))) at hsecondFinite
  change Nat.card (ConnectedComponents (↥(((K ∪ range δ) ∪ L)ᶜ))) ≤
    Nat.card (ConnectedComponents (↥((K ∪ range δ)ᶜ))) +
      Nat.card (ConnectedComponents (↥((K ∪ range δ) ∩ L))) at hsecond
  rw [hoverlap, union_assoc] at hsecond
  rw [union_assoc] at hsecondFinite
  refine ⟨hsecondFinite, ?_⟩
  change Nat.card (ConnectedComponents (↥((K ∪ (range δ ∪ L))ᶜ))) ≤
    Nat.card (ConnectedComponents (↥(Kᶜ))) +
      Nat.card (ConnectedComponents (↥(K ∩ (range δ ∪ L))))
  change Nat.card (ConnectedComponents (↥((K ∪ range δ)ᶜ))) ≤
    Nat.card (ConnectedComponents (↥(Kᶜ))) +
      (Nat.card (ConnectedComponents (↥P)) - 1) at hfirst
  by_cases ha : a ∈ K
  · have haQ : a ∈ Q := ⟨ha, hQa⟩
    rw [Set.insert_eq_of_mem haQ] at hsecond
    have hcard : (P ∩ Q).ncard ≤ 1 := by
      simpa only [Set.ncard_singleton] using
        Set.ncard_le_ncard hPQsub (Set.finite_singleton a)
    omega
  · have hempty : P ∩ Q = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hza : z = a := hPQsub hz
      exact ha (hza ▸ hz.1.1)
    rw [hempty, Set.ncard_empty] at hlower
    have hinsert := (components_insert_le Q a).2
    omega

end Lollipop.PlaneTopology
