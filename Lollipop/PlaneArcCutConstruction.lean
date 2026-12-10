module

public import Lollipop.PlaneArcCuts
public import Mathlib.Data.Finset.Sort

@[expose] public section

noncomputable section

/-!
# Finite intersections supply the ordered cuts

The construction includes exactly the two endpoints and every preimage of
an intersection with another original arc. Sorting those finite parameter
sets supplies the subdivision used by the planar Euler theorem.
-/

namespace Lollipop.PlaneTopology.ArcFamily

open Set Function
open scoped Classical unitInterval

variable {E : Type*} (F : ArcFamily E)

theorem two_le_card_cuts (S : Finset unitInterval) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) :
    2 ≤ S.card := by
  have hsub : ({0, 1} : Finset unitInterval) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact h₀
    · exact h₁
  have h := Finset.card_le_card hsub
  simpa using h

noncomputable def cutsOfFinsets (S : E → Finset unitInterval)
    (h₀ : ∀ e, 0 ∈ S e) (h₁ : ∀ e, 1 ∈ S e)
    (hcross : ∀ e f, e ≠ f → ∀ u v : unitInterval,
      F.arc e u = F.arc f v → u ∈ S e) : F.Cuts where
  size e := (S e).card - 1
  size_pos e := by have := two_le_card_cuts (S e) (h₀ e) (h₁ e); omega
  parameter e := (S e).orderEmbOfFin (by
    have := two_le_card_cuts (S e) (h₀ e) (h₁ e)
    omega)
  first e := by
    let hcard : (S e).card = (S e).card - 1 + 1 := by
      have := two_le_card_cuts (S e) (h₀ e) (h₁ e)
      omega
    let p := (S e).orderEmbOfFin hcard
    have hzero : (0 : unitInterval) ∈ range p := by
      rw [Finset.range_orderEmbOfFin]
      exact h₀ e
    obtain ⟨i, hi⟩ := hzero
    change p 0 = 0
    apply le_antisymm
    · calc
        p 0 ≤ p i := p.monotone (Fin.zero_le i)
        _ = 0 := hi
    · exact unitInterval.nonneg _
  last e := by
    let hcard : (S e).card = (S e).card - 1 + 1 := by
      have := two_le_card_cuts (S e) (h₀ e) (h₁ e)
      omega
    let p := (S e).orderEmbOfFin hcard
    have hone : (1 : unitInterval) ∈ range p := by
      rw [Finset.range_orderEmbOfFin]
      exact h₁ e
    obtain ⟨i, hi⟩ := hone
    change p (Fin.last ((S e).card - 1)) = 1
    apply le_antisymm
    · exact unitInterval.le_one _
    · calc
        1 = p i := hi.symm
        _ ≤ p (Fin.last ((S e).card - 1)) := p.monotone (Fin.le_last i)
  crossings e f hef u v huv := by
    have hu := hcross e f hef u v huv
    have hr : u ∈ range ((S e).orderEmbOfFin (show (S e).card = (S e).card - 1 + 1 by
        have := two_le_card_cuts (S e) (h₀ e) (h₁ e)
        omega)) := by
      rw [Finset.range_orderEmbOfFin]
      exact hu
    exact hr

theorem cutsOfFinsets_parameter_range (S : E → Finset unitInterval)
    (h₀ : ∀ e, 0 ∈ S e) (h₁ : ∀ e, 1 ∈ S e)
    (hcross : ∀ e f, e ≠ f → ∀ u v : unitInterval,
      F.arc e u = F.arc f v → u ∈ S e) (e : E) :
    range ((F.cutsOfFinsets S h₀ h₁ hcross).parameter e) = (S e : Set unitInterval) :=
  Finset.range_orderEmbOfFin _ _

def intersectionParameters (e f : E) : Set unitInterval :=
  {u | F.arc e u ∈ range (F.arc f)}

theorem finite_intersectionParameters {e f : E}
    (h : (range (F.arc e) ∩ range (F.arc f)).Finite) :
    (F.intersectionParameters e f).Finite := by
  have hp := h.preimage (F.injective e).injOn
  have heq : (F.arc e) ⁻¹' (range (F.arc e) ∩ range (F.arc f)) =
      F.intersectionParameters e f := by
    ext u
    simp only [intersectionParameters, mem_preimage, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨mem_range_self u, h⟩⟩
  exact heq ▸ hp

noncomputable def otherParameters
    (hfinite : Pairwise fun e f => (range (F.arc e) ∩ range (F.arc f)).Finite)
    (e f : E) : Finset unitInterval := by
  classical
  exact if h : e ≠ f then (F.finite_intersectionParameters (hfinite h)).toFinset else ∅

theorem mem_otherParameters
    (hfinite : Pairwise fun e f => (range (F.arc e) ∩ range (F.arc f)).Finite)
    (e f : E) (u : unitInterval) :
    u ∈ F.otherParameters hfinite e f ↔ e ≠ f ∧ F.arc e u ∈ range (F.arc f) := by
  classical
  by_cases hef : e ≠ f
  · simp only [otherParameters, dif_pos hef, Set.mem_toFinset,
      intersectionParameters, mem_setOf_eq, true_and, hef]
  · simp [otherParameters, hef]

noncomputable def cutParameters [Fintype E]
    (hfinite : Pairwise fun e f => (range (F.arc e) ∩ range (F.arc f)).Finite)
    (e : E) : Finset unitInterval := by
  classical
  exact insert 0 (insert 1 (Finset.univ.biUnion (F.otherParameters hfinite e)))

theorem mem_cutParameters [Fintype E]
    (hfinite : Pairwise fun e f => (range (F.arc e) ∩ range (F.arc f)).Finite)
    (e : E) (u : unitInterval) :
    u ∈ F.cutParameters hfinite e ↔
      u = 0 ∨ u = 1 ∨ ∃ f, e ≠ f ∧ F.arc e u ∈ range (F.arc f) := by
  classical
  simp only [cutParameters, Finset.mem_insert, Finset.mem_biUnion,
    Finset.mem_univ, true_and, F.mem_otherParameters]

noncomputable def cutsOfFiniteIntersections [Fintype E]
    (hfinite : Pairwise fun e f => (range (F.arc e) ∩ range (F.arc f)).Finite) : F.Cuts :=
  F.cutsOfFinsets (F.cutParameters hfinite)
    (fun e => (F.mem_cutParameters hfinite e 0).mpr (Or.inl rfl))
    (fun e => (F.mem_cutParameters hfinite e 1).mpr (Or.inr (Or.inl rfl)))
    (fun e f hef u v huv => (F.mem_cutParameters hfinite e u).mpr
      (Or.inr (Or.inr ⟨f, hef, v, huv.symm⟩)))

theorem cutsOfFiniteIntersections_parameter_range [Fintype E]
    (hfinite : Pairwise fun e f => (range (F.arc e) ∩ range (F.arc f)).Finite)
    (e : E) (u : unitInterval) :
    u ∈ range ((F.cutsOfFiniteIntersections hfinite).parameter e) ↔
      u = 0 ∨ u = 1 ∨ ∃ f, e ≠ f ∧ F.arc e u ∈ range (F.arc f) := by
  rw [cutsOfFiniteIntersections, F.cutsOfFinsets_parameter_range]
  exact F.mem_cutParameters hfinite e u

/-- Actual complements of finite, finitely intersecting injective path families
have finitely many connected components. -/
theorem finite_regions_of_finite_intersections [Fintype E]
    (hfinite : Pairwise fun e f => (range (F.arc e) ∩ range (F.arc f)).Finite) :
    Finite (ConnectedComponents (↥F.supportᶜ)) :=
  (F.cutsOfFiniteIntersections hfinite).finite_regions

end Lollipop.PlaneTopology.ArcFamily
