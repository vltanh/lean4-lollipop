module

public import Lollipop.Definitions
public import Lollipop.GraphStructure
public import Lollipop.Transfers

/-!
# Structure forced by integral optimality

The vertex type in this module is the positive support of the chosen
minimum-support maximum. Its graph union is complete: a missing union edge
would have zero transfer curvature. In that complete union, the intersection
has no induced `P4` and no induced `2K2`, because their four-coordinate
curvatures are respectively zero and four. Finally, ordinary one-unit
optimality and the local graph lemma force complete multipartiteness.
-/

@[expose] public section

namespace Lollipop

open Finset
open scoped BigOperators Classical

universe u

variable {V : Type u} [Fintype V]

/-- Two positive types in a minimum-support optimum cannot be nonadjacent
in both graphs. -/
theorem complete_union_of_optimal (D E : SimpleGraph V) {n : ℕ} {m : V → ℤ}
    (hopt : IsOptimal n (pairWeight D E) m) (hm : ∀ x, 0 < m x) :
    ∀ a b : V, a ≠ b → D.Adj a b ∨ E.Adj a b := by
  intro a b hab
  by_contra hcover
  have hD : ¬ D.Adj a b := fun h => hcover (Or.inl h)
  have hE : ¬ E.Adj a b := fun h => hcover (Or.inr h)
  have hnegative : energy (pairWeight D E) (unitDirection a b) < 0 :=
    no_convex_direction hopt (unitDirection_ternary a b) (sum_unitDirection a b)
      (fun i hi => False.elim ((ne_of_gt (hm i)) hi))
      ⟨b, by simp [unitDirection, basis, hab.symm]⟩
      ⟨a, by simp [unitDirection, basis, hab]⟩
  rw [energy_unitDirection (pairWeight_symm D E) (pairWeight_self D E),
    pairWeight_eq_zero D E a b hD hE] at hnegative
  norm_num at hnegative

/-- The four-coordinate direction has negative curvature at a positive
minimum-support maximum. -/
theorem fourDirection_negative_of_optimal (D E : SimpleGraph V)
    {n : ℕ} {m : V → ℤ} (hopt : IsOptimal n (pairWeight D E) m)
    (hm : ∀ x, 0 < m x) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    energy (pairWeight D E) (fourDirection a b c d) < 0 :=
  no_convex_direction hopt (fourDirection_ternary hab hac had hbc hbd hcd)
    (sum_fourDirection a b c d)
    (fun i hi => False.elim ((ne_of_gt (hm i)) hi))
    ⟨a, by simp [fourDirection, basis, hab, hac, had]⟩
    ⟨c, by simp [fourDirection, basis, hac.symm, hbc.symm, hcd]⟩

/-- An induced four-vertex path has zero curvature, so it cannot occur in
the intersection at the chosen optimum. -/
theorem inducedP4Free_of_optimal (D E : SimpleGraph V) {n : ℕ} {m : V → ℤ}
    (hopt : IsOptimal n (pairWeight D E) m) (hm : ∀ x, 0 < m x) :
    InducedP4Free (D ⊓ E) := by
  intro a b c d hab hbc hcd hnac hnad hnbd
  have hU := complete_union_of_optimal D E hopt hm
  have hab' : a ≠ b := hab.ne
  have hbc' : b ≠ c := hbc.ne
  have hcd' : c ≠ d := hcd.ne
  have hac' : a ≠ c := by
    intro h
    subst c
    exact hnad hcd
  have had' : a ≠ d := by
    intro h
    subst d
    exact hnbd hab.symm
  have hbd' : b ≠ d := by
    intro h
    subst d
    exact hnad hab
  have hnegative := fourDirection_negative_of_optimal D E hopt hm
    hab' hac' had' hbc' hbd' hcd'
  rw [energy_fourDirection (pairWeight_symm D E) (pairWeight_self D E)] at hnegative
  rw [pairWeight_eq_three D E a b hab.1 hab.2,
    pairWeight_eq_three D E c d hcd.1 hcd.2,
    pairWeight_eq_one D E a c (hU a c hac') hnac,
    pairWeight_eq_one D E a d (hU a d had') hnad,
    pairWeight_eq_three D E b c hbc.1 hbc.2,
    pairWeight_eq_one D E b d (hU b d hbd') hnbd] at hnegative
  norm_num at hnegative

/-- Two induced disjoint edges have positive curvature, so they cannot
occur in the intersection at the chosen optimum. -/
theorem inducedTwoK2Free_of_optimal (D E : SimpleGraph V) {n : ℕ} {m : V → ℤ}
    (hopt : IsOptimal n (pairWeight D E) m) (hm : ∀ x, 0 < m x) :
    InducedTwoK2Free (D ⊓ E) := by
  intro a b c d hab hcd hnac hnad hnbc hnbd
  have hU := complete_union_of_optimal D E hopt hm
  have hab' : a ≠ b := hab.ne
  have hcd' : c ≠ d := hcd.ne
  have hac' : a ≠ c := by
    intro h
    subst c
    exact hnbc hab.symm
  have had' : a ≠ d := by
    intro h
    subst d
    exact hnbd hab.symm
  have hbc' : b ≠ c := by
    intro h
    subst c
    exact hnac hab
  have hbd' : b ≠ d := by
    intro h
    subst d
    exact hnad hab
  have hnegative := fourDirection_negative_of_optimal D E hopt hm
    hab' hac' had' hbc' hbd' hcd'
  rw [energy_fourDirection (pairWeight_symm D E) (pairWeight_self D E)] at hnegative
  rw [pairWeight_eq_three D E a b hab.1 hab.2,
    pairWeight_eq_three D E c d hcd.1 hcd.2,
    pairWeight_eq_one D E a c (hU a c hac') hnac,
    pairWeight_eq_one D E a d (hU a d had') hnad,
    pairWeight_eq_one D E b c (hU b c hbc') hnbc,
    pairWeight_eq_one D E b d (hU b d hbd') hnbd] at hnegative
  norm_num at hnegative

/-- Under complete union, the matrix row is the total mass minus the
vertex's own mass, plus twice its intersection-neighbor mass. -/
theorem rowWeight_complete_union (D E : SimpleGraph V)
    (hcover : ∀ x y : V, x ≠ y → D.Adj x y ∨ E.Adj x y)
    (m : V → ℤ) (x : V) :
    rowWeight (pairWeight D E) m x =
      (∑ y, m y) - m x + 2 * weightedDegree (D ⊓ E) m x := by
  have hterm (y : V) :
      pairWeight D E x y * m y =
        m y - (if x = y then m y else 0) +
          2 * (if (D ⊓ E).Adj x y then m y else 0) := by
    rw [pairWeight_complete_union D E x y (hcover x y)]
    split_ifs <;> ring
  unfold rowWeight
  simp_rw [hterm]
  simp [weightedDegree, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]

/-- Global weight optimality implies the explicit one-unit inequality
used by the local structure lemma. -/
theorem unitTransferOptimal_of_optimal (D E : SimpleGraph V)
    {n : ℕ} {m : V → ℤ} (hopt : IsOptimal n (pairWeight D E) m)
    (hm : ∀ x, 0 < m x) : UnitTransferOptimal (D ⊓ E) m := by
  have hcover := complete_union_of_optimal D E hopt hm
  intro x b hxb hHxb
  have hadmissible := admissible_transfer_one hopt.admissible hxb (hm x)
  have hmax := hopt.maximal _ hadmissible
  rw [energy_transfer_one (pairWeight_symm D E) (pairWeight_self D E)] at hmax
  rw [pairWeight_eq_one D E x b (hcover x b hxb) hHxb,
    rowWeight_complete_union D E hcover m b,
    rowWeight_complete_union D E hcover m x] at hmax
  linarith

/-- The intersection graph on all positive types is complete multipartite
at a maximum of minimum support. -/
theorem intersection_completeMultipartite_of_optimal (D E : SimpleGraph V)
    {n : ℕ} {m : V → ℤ} (hopt : IsOptimal n (pairWeight D E) m)
    (hm : ∀ x, 0 < m x) : (D ⊓ E).IsCompleteMultipartite :=
  isCompleteMultipartite_of_unitTransferOptimal (D ⊓ E)
    (inducedP4Free_of_optimal D E hopt hm)
    (inducedTwoK2Free_of_optimal D E hopt hm)
    m hm (unitTransferOptimal_of_optimal D E hopt hm)

end Lollipop
