module

public import Lollipop.GeometryCircleVectors
public import Lollipop.GeometryObstructions

@[expose] public section

/-!
# The actual circle obstruction graph is K5-free

The adjacency relation is given by the two strict squared-distance
inequalities for crossing circles at obtuse consistently oriented angle.
The positive-radius circle representation, together with the general
five-vector obstruction, rules out five pairwise adjacent circles.
-/

namespace Lollipop.Geometry

theorem sqDist_comm (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

/-- Five positive-radius circles cannot satisfy both nonintriguing-pair
inequalities for every distinct pair. -/
theorem no_five_pairwise_nonintriguing (A : Fin 5 → Lollipop)
    (h : ∀ i j, i ≠ j →
      (A i).radius ^ 2 + (A j).radius ^ 2 < sqDist (A i).center (A j).center ∧
        sqDist (A i).center (A j).center < ((A i).radius + (A j).radius) ^ 2) :
    False := by
  apply no_five_vectors circleSpace_finrank.le circleBilinear circleFunctional
    (fun i => circleVector (A i))
  · intro i
    exact circleFunctional_circleVector_pos (A i)
  · intro i
    exact circleBilinear_circleVector_self (A i)
  · intro i j hij
    exact circleVector_pair_bounds (A i) (A j) (h i j hij).1 (h i j hij).2

/-- The nonintriguing-circle graph defined directly from centers and radii. -/
def circleGraph {V : Type*} (A : V → Lollipop) : SimpleGraph V where
  Adj i j :=
    (A i).radius ^ 2 + (A j).radius ^ 2 < sqDist (A i).center (A j).center ∧
      sqDist (A i).center (A j).center < ((A i).radius + (A j).radius) ^ 2
  symm := by
    constructor
    intro i j h
    constructor
    · calc
        (A j).radius ^ 2 + (A i).radius ^ 2 =
            (A i).radius ^ 2 + (A j).radius ^ 2 := by ring
        _ < sqDist (A i).center (A j).center := h.1
        _ = sqDist (A j).center (A i).center := sqDist_comm _ _
    · calc
        sqDist (A j).center (A i).center =
            sqDist (A i).center (A j).center := sqDist_comm _ _
        _ < ((A i).radius + (A j).radius) ^ 2 := h.2
        _ = ((A j).radius + (A i).radius) ^ 2 := by ring
  loopless := by
    constructor
    intro i h
    have hsep := h.1
    simp only [sqDist, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_add] at hsep
    nlinarith only [hsep, sq_nonneg (A i).radius]

/-- The geometric circle graph of any family of lollipops is K5-free. -/
theorem circleGraph_cliqueFree {V : Type*} (A : V → Lollipop) :
    (circleGraph A).CliqueFree 5 := by
  classical
  intro s hs
  have hcard : Fintype.card s = 5 := by simpa using hs.card_eq
  let e : Fin 5 ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  apply no_five_pairwise_nonintriguing (fun i => A (e i))
  intro i j hij
  have hne : (e i : V) ≠ (e j : V) := by
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  exact hs.isClique (e i).property (e j).property hne

/-- Among five circles some distinct pair fails the nonintriguing test. -/
theorem five_circles_have_nonedge (A : Fin 5 → Lollipop) :
    ∃ i j : Fin 5, i ≠ j ∧ ¬ (circleGraph A).Adj i j := by
  classical
  by_contra h
  apply no_five_pairwise_nonintriguing A
  intro i j hij
  by_contra hpair
  exact h ⟨i, j, hij, hpair⟩

end Lollipop.Geometry
