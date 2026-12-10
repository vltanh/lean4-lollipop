module

public import Lollipop.PlaneComponentCut
public import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
public import Lollipop.PlaneIntervalComponents
public import PaperLib.Topology.Path.Arc

@[expose] public section

noncomputable section

namespace Lollipop.PlaneTopology

open Set Function
open scoped unitInterval

def unionComplementInclusion (K S : Set ℂ) : ↥((K ∪ S)ᶜ) → ↥(Kᶜ) :=
  fun x => ⟨x.val, fun hx => x.property (Or.inl hx)⟩

theorem continuous_unionComplementInclusion (K S : Set ℂ) :
    Continuous (unionComplementInclusion K S) :=
  continuous_subtype_val.subtype_mk _

/-- Janiszewski's theorem in a component-count form. Adding a nonseparating
compact set with preconnected overlap cannot split any old region. -/
theorem unionComplement_componentsMap_injective (K S : Set ℂ)
    (hK : IsCompact K) (hS : IsCompact S)
    (hScompl : IsPreconnected Sᶜ) (hinter : IsPreconnected (K ∩ S)) :
    Function.Injective (continuous_unionComplementInclusion K S).connectedComponentsMap := by
  intro C D hCD
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe D
  change ConnectedComponents.mk (unionComplementInclusion K S x) =
    ConnectedComponents.mk (unionComplementInclusion K S y) at hCD
  have hKsep : x.val ∈ connectedComponentIn Kᶜ y.val :=
    ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mp hCD
  have hxS : x.val ∈ Sᶜ := fun hx => x.property (Or.inr hx)
  have hyS : y.val ∈ Sᶜ := fun hy => y.property (Or.inr hy)
  have hSsep : x.val ∈ connectedComponentIn Sᶜ y.val :=
    hScompl.subset_connectedComponentIn hyS (Subset.refl _) hxS
  apply ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr
  exact TauCeti.janiszewski hK.isClosed hS.isClosed hK.isBounded hS.isBounded
    hinter hKsep hSsep

theorem union_insertion_le_of_preconnected_intersection (K S : Set ℂ)
    [Finite (ConnectedComponents (↥(Kᶜ)))] (hK : IsCompact K) (hS : IsCompact S)
    (hScompl : IsPreconnected Sᶜ) (hinter : IsPreconnected (K ∩ S)) :
    Finite (ConnectedComponents (↥((K ∪ S)ᶜ))) ∧
      Nat.card (ConnectedComponents (↥((K ∪ S)ᶜ))) ≤ Nat.card (ConnectedComponents (↥(Kᶜ))) := by
  have hinj := unionComplement_componentsMap_injective K S hK hS hScompl hinter
  refine ⟨Finite.of_injective _ hinj, ?_⟩
  exact Nat.card_le_card_of_injective _ hinj

/-- An embedded arc with empty or connected overlap, including an arc
attached at just one endpoint, does not increase the region count. -/
theorem arc_insertion_le_of_preconnected_intersection (K : Set ℂ)
    [Finite (ConnectedComponents (↥(Kᶜ)))] (hK : IsCompact K)
    {x y : ℂ} (γ : Path x y) (hγ : Function.Injective γ)
    (hinter : IsPreconnected (K ∩ Set.range γ)) :
    Finite (ConnectedComponents (↥((K ∪ Set.range γ)ᶜ))) ∧
      Nat.card (ConnectedComponents (↥((K ∪ Set.range γ)ᶜ))) ≤
        Nat.card (ConnectedComponents (↥(Kᶜ))) :=
  union_insertion_le_of_preconnected_intersection K (Set.range γ) hK
    (isCompact_range γ.continuous) (γ.isConnected_compl_range_of_injective hγ).isPreconnected
    hinter

/-- An embedded arc whose endpoints lie in the old set and whose interior
is disjoint from it is a crosscut of one old complementary component. -/
theorem exists_crosscut_of_interior_disjoint (K : Set ℂ) (hK : IsClosed K)
    {x y : ℂ} (γ : Path x y) (hγ : Function.Injective γ)
    (hx : x ∈ K) (hy : y ∈ K)
    (hinter : ∀ t ∈ Set.Ioo (0 : unitInterval) 1, γ t ∉ K) :
    ∃ C : ConnectedComponents (↥(Kᶜ)), Path.IsCrosscut γ C.carrierIn := by
  let t₀ : unitInterval := ⟨1 / 2, by norm_num⟩
  have ht₀ : t₀ ∈ Set.Ioo (0 : unitInterval) 1 := by
    constructor
    · change (0 : ℝ) < 1 / 2
      norm_num
    · change (1 / 2 : ℝ) < 1
      norm_num
  let z : ↥(Kᶜ) := ⟨γ t₀, hinter t₀ ht₀⟩
  let C : ConnectedComponents (↥(Kᶜ)) := ConnectedComponents.mk z
  have hzC : γ t₀ ∈ C.carrierIn :=
    ConnectedComponents.mem_carrierIn_iff.mpr ⟨z.property, rfl⟩
  have hpre : IsPreconnected (γ '' Set.Ioo (0 : unitInterval) 1) :=
    isPreconnected_Ioo.image γ γ.continuous.continuousOn
  have hsub : γ '' Set.Ioo (0 : unitInterval) 1 ⊆ Kᶜ := by
    rintro p ⟨t, ht, rfl⟩
    exact hinter t ht
  have hC : γ '' Set.Ioo (0 : unitInterval) 1 ⊆ C.carrierIn :=
    hpre.subset_carrierIn hsub ⟨t₀, ht₀, rfl⟩ hzC
  have hclosure : Set.range γ ⊆ closure C.carrierIn := by
    rintro p ⟨t, rfl⟩
    apply closure_mono hC
    apply image_closure_subset_closure_image γ.continuous
    refine ⟨t, ?_, rfl⟩
    rw [closure_Ioo (show (0 : unitInterval) ≠ 1 from zero_ne_one)]
    exact ⟨unitInterval.nonneg t, unitInterval.le_one t⟩
  have hCo : IsOpen C.carrierIn := isOpen_component_carrier hK.isOpen_compl C
  refine ⟨C, ?_⟩
  rw [Path.isCrosscut_def]
  refine ⟨hγ, ?_, ?_, ?_⟩
  · rw [frontier, hCo.interior_eq]
    refine ⟨hclosure ⟨0, γ.source⟩, ?_⟩
    intro h
    exact C.carrierIn_subset h hx
  · rw [frontier, hCo.interior_eq]
    refine ⟨hclosure ⟨1, γ.target⟩, ?_⟩
    intro h
    exact C.carrierIn_subset h hy
  · intro t ht
    exact hC ⟨t, ht, rfl⟩

/-- Adding one gap between two old intersection components costs at most one
new complementary component. -/
theorem arc_insertion_le_add_one_of_interior_disjoint (K : Set ℂ)
    [Finite (ConnectedComponents (↥(Kᶜ)))] (hK : IsClosed K)
    {x y : ℂ} (γ : Path x y) (hγ : Function.Injective γ)
    (hx : x ∈ K) (hy : y ∈ K)
    (hinter : ∀ t ∈ Set.Ioo (0 : unitInterval) 1, γ t ∉ K) :
    Finite (ConnectedComponents (↥((K ∪ Set.range γ)ᶜ))) ∧
      Nat.card (ConnectedComponents (↥((K ∪ Set.range γ)ᶜ))) ≤
        Nat.card (ConnectedComponents (↥(Kᶜ))) + 1 := by
  obtain ⟨C, hC⟩ := exists_crosscut_of_interior_disjoint K hK γ hγ hx hy hinter
  have hresult := crosscut_insertion_le_add_one hK.isOpen_compl C γ hC
  have heq : Kᶜ \ Set.range γ = (K ∪ Set.range γ)ᶜ := by
    ext p
    simp only [mem_sdiff, mem_compl_iff, mem_union, not_or]
  rwa [heq] at hresult

end Lollipop.PlaneTopology
