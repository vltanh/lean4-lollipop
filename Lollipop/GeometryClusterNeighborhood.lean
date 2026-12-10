module

public import Lollipop.GeometryBaseConstruction
public import Lollipop.GeometryCloning
public import Lollipop.GeometryStrictPairs

@[expose] public section

noncomputable section

namespace Lollipop.Geometry

open Filter Topology

def BasePairCondition (i j : Fin 4) (A B : Lollipop) : Prop :=
  if i = 0 ∧ j = 1 then FivePairCondition A B
  else if i = 1 ∧ j = 0 then FivePairCondition B A
  else SevenPairCondition A B

theorem base_pair_condition (i j : Fin 4) (hij : i ≠ j) :
    BasePairCondition i j (baseLollipop i) (baseLollipop j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [BasePairCondition, FivePairCondition, SevenPairCondition,
      StrictCircleCrossing, StrictStemCrossing, RayTwoHitCondition,
      RayAwayCondition, baseLollipop, sqDist, radialPoint, projectedCenter,
      rayDiscriminant, stemNumerator, stemDet] at *

theorem BasePairCondition.encard_eq {i j : Fin 4} {A B : Lollipop}
    (h : BasePairCondition i j A B) :
    (carrier A ∩ carrier B).encard =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 5 else 7 := by
  unfold BasePairCondition at h
  split_ifs at h with h01 h10
  · rw [ite_eq_left (Or.inl h01)]
    exact h.encard_eq_five
  · rw [ite_eq_left (Or.inr h10), Set.inter_comm]
    exact h.encard_eq_five
  · rw [ite_eq_right (not_or.mpr ⟨h01, h10⟩)]
    exact h.encard_eq_seven

theorem isOpen_basePairCondition (i j : Fin 4) :
    IsOpen {p : Lollipop × Lollipop | BasePairCondition i j p.1 p.2} := by
  unfold BasePairCondition
  split_ifs
  · exact isOpen_fivePairCondition
  · exact isOpen_fivePairCondition.preimage continuous_swap
  · exact isOpen_sevenPairCondition

/-- One neighborhood works for all six base pairs simultaneously. The
conditions are strict polynomials in centers, radii and unit directions. -/
theorem exists_cluster_neighborhood :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j : Fin 4, i ≠ j →
      ∀ s t : ℝ, s ∈ Set.Ioo (-ε) ε → t ∈ Set.Ioo (-ε) ε →
        BasePairCondition i j (tiltedCopy (baseLollipop i) s)
          (tiltedCopy (baseLollipop j) t) := by
  have hneighborhood (i j : Fin 4) (hij : i ≠ j) :
      ∀ᶠ p : ℝ × ℝ in nhds (0, 0),
        BasePairCondition i j (tiltedCopy (baseLollipop i) p.1)
          (tiltedCopy (baseLollipop j) p.2) := by
    have hc : Continuous (fun p : ℝ × ℝ =>
        (tiltedCopy (baseLollipop i) p.1, tiltedCopy (baseLollipop j) p.2)) := by
      fun_prop
    have ho := (isOpen_basePairCondition i j).preimage hc
    apply ho.mem_nhds
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, tiltedCopy_zero] using
      base_pair_condition i j hij
  have hall : ∀ᶠ p : ℝ × ℝ in nhds (0, 0),
      ∀ i j : Fin 4, i ≠ j →
        BasePairCondition i j (tiltedCopy (baseLollipop i) p.1)
          (tiltedCopy (baseLollipop j) p.2) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun _ h => (h hij).elim)
    · exact (hneighborhood i j hij).mono (fun _ h _ => h)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨ε, hε, ?_⟩
  intro i j hij s t hs ht
  have hp : (s, t) ∈ Metric.ball ((0, 0) : ℝ × ℝ) ε := by
    simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero,
      max_lt_iff, abs_lt, Set.mem_Ioo] using And.intro hs ht
  exact hball hp i j hij

theorem finite_cluster_pair (ε : ℝ)
    (hε : ∀ i j : Fin 4, i ≠ j → ∀ s t : ℝ,
      s ∈ Set.Ioo (-ε) ε → t ∈ Set.Ioo (-ε) ε →
        BasePairCondition i j (tiltedCopy (baseLollipop i) s)
          (tiltedCopy (baseLollipop j) t))
    (i j : Fin 4) (s t : ℝ) (hs : s ∈ Set.Ioo (-ε) ε)
    (ht : t ∈ Set.Ioo (-ε) ε) (hne : s ≠ t) :
    (carrier (tiltedCopy (baseLollipop i) s) ∩
      carrier (tiltedCopy (baseLollipop j) t)).Finite := by
  by_cases hij : i = j
  · subst j
    apply Set.finite_of_encard_le_coe (k := 4)
    exact le_of_eq (tiltedCopy_pair_crossings _ s t hne)
  · have heq := (hε i j hij s t hs ht).encard_eq
    apply Set.finite_of_encard_le_coe (k := 7)
    rw [heq]
    split_ifs <;> norm_num

end Lollipop.Geometry
