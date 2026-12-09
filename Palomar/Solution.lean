module

public import Lollipop.GraphAttainment

/-!
# Proof entry points for the two-graph Challenge

This module imports the substantive development, repeats the Challenge's
ordinary definitions, and supplies its selected theorems. It does not import
the Challenge or any of its deliberate statement placeholders.
-/

@[expose] public section

namespace LollipopChallenge

-- BEGIN SHARED DEFINITIONS

/-- The exceptional residues of the exact four-type maximum. -/
def correction (n : ℕ) : ℕ :=
  if n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 8 ∨
      n % 16 = 14 ∨ n % 16 = 15 then 1 else 0

/-- Integer division is the floor, and natural subtraction is truncated at
zero. This expression is nonnegative for every input, including zero. -/
def graphBound (n : ℕ) : ℕ := 33 * n ^ 2 / 32 - correction n

/-- The four-type objective: one pair contributes one and five contribute
three. All four multiplicities may be zero. -/
def clusterScore (a b c d : ℕ) : ℕ :=
  a * b + 3 * (a * c + a * d + b * c + b * d + c * d)

/-- Each undirected edge is counted once in its own graph; edges common to
both graphs receive a third count. -/
noncomputable def sigma {V : Type*} [Fintype V] (D E : SimpleGraph V) : ℕ := by
  classical
  exact D.edgeFinset.card + E.edgeFinset.card + (D ⊓ E).edgeFinset.card

-- END SHARED DEFINITIONS

/-- The unrestricted graph bound, supplied by the integer-transfer proof. -/
theorem twoGraph_bound {V : Type*} [Fintype V] [DecidableEq V]
    (D E : SimpleGraph V) (hD : D.CliqueFree 4) (hE : E.CliqueFree 5) :
    sigma D E ≤ graphBound (Fintype.card V) := by
  simpa only [sigma, graphBound, correction, Lollipop.sigma,
    Lollipop.graphBound, Lollipop.correction] using Lollipop.twoGraph_bound D E hD hE

/-- The exact arithmetic optimization, supplied by the square-defect proof
and sixteen explicit translated quartets. -/
theorem graphBound_isGreatest (n : ℕ) :
    IsGreatest
      {q : ℕ | ∃ a b c d : ℕ,
        a + b + c + d = n ∧ q = clusterScore a b c d}
      (graphBound n) := by
  simpa only [clusterScore, graphBound, correction, Lollipop.clusterScore,
    Lollipop.graphBound, Lollipop.correction] using Lollipop.graphBound_isGreatest n

/-- The exact graph maximum, including attaining graphs on every `Fin n`. -/
theorem graphBound_isGreatest_graphs (n : ℕ) :
    IsGreatest
      {q : ℕ | ∃ D E : SimpleGraph (Fin n),
        D.CliqueFree 4 ∧ E.CliqueFree 5 ∧ sigma D E = q}
      (graphBound n) := by
  simpa only [sigma, graphBound, correction, Lollipop.sigma,
    Lollipop.graphBound, Lollipop.correction] using
    Lollipop.graphBound_isGreatest_graphs n

end LollipopChallenge
