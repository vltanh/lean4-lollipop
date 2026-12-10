module

public import Lollipop.PlaneCompactification
public import TauCeti.Topology.ConnectedComponents
public import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.TwoSides

@[expose] public section

noncomputable section

namespace Lollipop.PlaneTopology

open Set Function

variable {X : Type*} [TopologicalSpace X]

def cutComponentFiber (s t : Set X) (C : ConnectedComponents (↥s)) : Set (↥(s \ t)) :=
  {x | ConnectedComponents.mk (⟨x.val, x.property.1⟩ : ↥s) = C}

theorem isClopen_cutComponentFiber (s t : Set X) [Finite (ConnectedComponents (↥s))]
    (C : ConnectedComponents (↥s)) : IsClopen (cutComponentFiber s t C) := by
  have hf : Continuous (fun x : ↥(s \ t) =>
      ConnectedComponents.mk (⟨x.val, x.property.1⟩ : ↥s)) :=
    ConnectedComponents.continuous_coe.comp (continuous_subtype_val.subtype_mk _)
  exact (show IsClopen ({C} : Set (ConnectedComponents (↥s))) from
    ⟨isClosed_discrete _, isOpen_discrete _⟩).preimage hf

theorem cutComponentFiber_pairwise (s t : Set X) :
    Pairwise (Disjoint on (cutComponentFiber s t)) := by
  intro C D hCD
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hCD (hx.symm.trans hy)

theorem iUnion_cutComponentFiber (s t : Set X) :
    (⋃ C : ConnectedComponents (↥s), cutComponentFiber s t C) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨ConnectedComponents.mk (⟨x.val, x.property.1⟩ : ↥s), rfl⟩

def cutComponentFiberHomeomorph (s t : Set X) (C : ConnectedComponents (↥s)) :
    ↥(cutComponentFiber s t C) ≃ₜ ↥(C.carrierIn \ t) where
  toFun x := ⟨x.val.val,
    ⟨ConnectedComponents.mem_carrierIn_iff.mpr ⟨x.val.property.1, x.property⟩,
      x.val.property.2⟩⟩
  invFun x := ⟨⟨x.val, ⟨C.carrierIn_subset x.property.1, x.property.2⟩⟩,
    (ConnectedComponents.mem_carrierIn_iff.mp x.property.1).choose_spec⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Cutting a set partitions its new components according to the old
component containing them. Finiteness of the old quotient makes the
component fibers clopen, without any boundary regularity assumption. -/
def componentsCutEquivSigma (s t : Set X) [Finite (ConnectedComponents (↥s))] :
    ConnectedComponents (↥(s \ t)) ≃
      Σ C : ConnectedComponents (↥s), ConnectedComponents (↥(C.carrierIn \ t)) :=
  (ConnectedComponents.equivOfIsClopen (isClopen_cutComponentFiber s t)
    (cutComponentFiber_pairwise s t) (iUnion_cutComponentFiber s t)).trans
      (Equiv.sigmaCongrRight (fun C => componentsEquiv (cutComponentFiberHomeomorph s t C)))

theorem finite_components_cut (s t : Set X) [Finite (ConnectedComponents (↥s))]
    (hfinite : ∀ C : ConnectedComponents (↥s), Finite (ConnectedComponents (↥(C.carrierIn \ t)))) :
    Finite (ConnectedComponents (↥(s \ t))) := by
  letI (C : ConnectedComponents (↥s)) := hfinite C
  exact Finite.of_equiv _ (componentsCutEquivSigma s t).symm

/-- Exact summation of the components left in each old region. -/
theorem natCard_components_cut (s t : Set X) [Fintype (ConnectedComponents (↥s))]
    (hfinite : ∀ C : ConnectedComponents (↥s), Finite (ConnectedComponents (↥(C.carrierIn \ t)))) :
    Nat.card (ConnectedComponents (↥(s \ t))) =
      ∑ C : ConnectedComponents (↥s), Nat.card (ConnectedComponents (↥(C.carrierIn \ t))) := by
  letI (C : ConnectedComponents (↥s)) := hfinite C
  letI (C : ConnectedComponents (↥s)) := Fintype.ofFinite (ConnectedComponents (↥(C.carrierIn \ t)))
  rw [Nat.card_congr (componentsCutEquivSigma s t), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp only [Nat.card_eq_fintype_card]

/-- If one old region leaves at most two pieces and every other old region
leaves at most one, the total number of regions increases by at most one. -/
theorem natCard_components_cut_le_add_one (s t : Set X)
    [Finite (ConnectedComponents (↥s))] (C₀ : ConnectedComponents (↥s))
    (hpieces : ∀ C : ConnectedComponents (↥s),
      ENat.card (ConnectedComponents (↥(C.carrierIn \ t))) ≤ if C = C₀ then 2 else 1) :
    Finite (ConnectedComponents (↥(s \ t))) ∧
      Nat.card (ConnectedComponents (↥(s \ t))) ≤ Nat.card (ConnectedComponents (↥s)) + 1 := by
  classical
  have hf (C : ConnectedComponents (↥s)) : Finite (ConnectedComponents (↥(C.carrierIn \ t))) := by
    apply ENat.card_lt_top.mp
    apply (hpieces C).trans_lt
    split_ifs <;> decide
  letI : Fintype (ConnectedComponents (↥s)) := Fintype.ofFinite _
  letI (C : ConnectedComponents (↥s)) := hf C
  refine ⟨finite_components_cut s t hf, ?_⟩
  rw [natCard_components_cut s t hf]
  have hnat (C : ConnectedComponents (↥s)) :
      Nat.card (ConnectedComponents (↥(C.carrierIn \ t))) ≤ if C = C₀ then 2 else 1 := by
    have h := hpieces C
    rw [ENat.card_eq_coe_natCard] at h
    by_cases hC : C = C₀
    · simp only [if_pos hC] at h ⊢
      exact_mod_cast h
    · simp only [if_neg hC] at h ⊢
      exact_mod_cast h
  calc
    _ ≤ ∑ C : ConnectedComponents (↥s), if C = C₀ then (2 : ℕ) else 1 :=
      Finset.sum_le_sum (fun C _ => hnat C)
    _ = Nat.card (ConnectedComponents (↥s)) + 1 := by
      have hp (C : ConnectedComponents (↥s)) :
          (if C = C₀ then (2 : ℕ) else 1) = 1 + (if C = C₀ then 1 else 0) := by
        by_cases hC : C = C₀ <;> simp [hC]
      simp_rw [hp]
      simp [Finset.sum_add_distrib, Nat.card_eq_fintype_card]

theorem isOpen_component_carrier [LocallyConnectedSpace X] {s : Set X}
    (hs : IsOpen s) (C : ConnectedComponents (↥s)) : IsOpen C.carrierIn := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  rw [ConnectedComponents.carrierIn_mk]
  exact hs.connectedComponentIn

/-- A crosscut of one old component cannot meet a different old component:
the latter is open and disjoint from the former's closure inside the open
ambient set. -/
theorem crosscut_disjoint_other_component {s : Set ℂ} (hs : IsOpen s)
    (C D : ConnectedComponents (↥s)) {x y : ℂ} {γ : Path x y}
    (hγ : Path.IsCrosscut γ C.carrierIn) (hne : D ≠ C) :
    Disjoint D.carrierIn (Set.range γ) := by
  apply Set.disjoint_left.mpr
  intro p hp hprange
  have hcl : p ∈ closure C.carrierIn := hγ.range_subset_closure hprange
  obtain ⟨q, hqD, hqC⟩ := mem_closure_iff_nhds.mp hcl D.carrierIn
    ((isOpen_component_carrier hs D).mem_nhds hp)
  exact hne (ConnectedComponents.eq_of_mem_carrierIn hqD hqC)

/-- Global crosscut insertion in an arbitrary open set with finitely many
regions. Simple connectivity of the affected region is not required. -/
theorem crosscut_insertion_le_add_one {s : Set ℂ} (hs : IsOpen s)
    [Finite (ConnectedComponents (↥s))] (C : ConnectedComponents (↥s))
    {x y : ℂ} (γ : Path x y) (hγ : Path.IsCrosscut γ C.carrierIn) :
    Finite (ConnectedComponents (↥(s \ Set.range γ))) ∧
      Nat.card (ConnectedComponents (↥(s \ Set.range γ))) ≤
        Nat.card (ConnectedComponents (↥s)) + 1 := by
  classical
  apply natCard_components_cut_le_add_one s (Set.range γ) C
  intro D
  by_cases hD : D = C
  · subst D
    rw [if_pos rfl]
    exact hγ.enatCard_connectedComponents_sdiff_range_le_two
      (isOpen_component_carrier hs C) C.isPreconnected_carrierIn
  · rw [if_neg hD, (crosscut_disjoint_other_component hs C D hγ hD).sdiff_eq_left]
    letI : PreconnectedSpace (↥(D.carrierIn)) :=
      isPreconnected_iff_preconnectedSpace.mp D.isPreconnected_carrierIn
    exact ENat.card_le_one

end Lollipop.PlaneTopology
