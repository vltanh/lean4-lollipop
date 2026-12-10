module

public import Lollipop.PlaneComponentCut
public import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve

@[expose] public section

noncomputable section

namespace Lollipop.PlaneTopology

open Set Function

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

end Lollipop.PlaneTopology
