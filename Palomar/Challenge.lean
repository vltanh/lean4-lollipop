module

public import Mathlib

/-!
# The unrestricted two-graph lollipop bound

The selected result concerns two ordinary finite simple graphs on the same
vertex set. The first graph has no four-clique, and the second has no
five-clique. Their total number of edges, counting a common edge once more,
is at most `floor (33 n^2 / 32)` minus an explicit residue correction.

The second statement evaluates the four-type integer optimization exactly.
One pair of types has coefficient one, and the other five pairs coefficient
three. The third statement supplies attaining graph pairs on `Fin n`.
All statements quantify over every size, including zero.

These are combinatorial and arithmetic claims. The Euclidean statement about
the number of complementary regions of arbitrary lollipops additionally
requires geometric and topological bridges. This Challenge does not state
or assume those bridges, nor claim they are already formalized.

The theorem placeholders below belong only to the statement of record.
The Solution must supply matching proofs without a dependency on `sorryAx`.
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

/-- The all-size upper bound for a `K4`-free graph and a `K5`-free graph on
the same finite vertex set. There are no geometric realizability assumptions. -/
theorem twoGraph_bound {V : Type*} [Fintype V] [DecidableEq V]
    (D E : SimpleGraph V) (hD : D.CliqueFree 4) (hE : E.CliqueFree 5) :
    sigma D E ≤ graphBound (Fintype.card V) := by
  sorry

/-- The four-type integer maximum equals the stated residue formula; this
includes attainment by nonnegative integer multiplicities for every `n`. -/
theorem graphBound_isGreatest (n : ℕ) :
    IsGreatest
      {q : ℕ | ∃ a b c d : ℕ,
        a + b + c + d = n ∧ q = clusterScore a b c d}
      (graphBound n) := by
  sorry

/-- The exact graph maximum, including attaining graphs on every `Fin n`. -/
theorem graphBound_isGreatest_graphs (n : ℕ) :
    IsGreatest
      {q : ℕ | ∃ D E : SimpleGraph (Fin n),
        D.CliqueFree 4 ∧ E.CliqueFree 5 ∧ sigma D E = q}
      (graphBound n) := by
  sorry

end LollipopChallenge
