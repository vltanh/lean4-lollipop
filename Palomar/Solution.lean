module

public import Lollipop.GraphAttainment
public import Lollipop.GeometrySolution

/-!
# Proof entry points for the full lollipop Challenge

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


/-- The exact number asserted for actual Euclidean arrangements. -/
def regionFormula (n : ℕ) : ℕ := 97 * n ^ 2 / 32 - n + 1 - correction n

/-- A circle together with an outward radial ray. The center, positive
radius and unit direction are arbitrary real data. -/
structure EuclideanLollipop where
  center : ℝ × ℝ
  radius : ℝ
  direction : ℝ × ℝ
  radius_pos : 0 < radius
  direction_unit : direction.1 ^ 2 + direction.2 ^ 2 = 1

def euclideanCarrier (A : EuclideanLollipop) : Set (ℝ × ℝ) :=
  {p | (p.1 - A.center.1) ^ 2 + (p.2 - A.center.2) ^ 2 = A.radius ^ 2} ∪
    {p | ∃ t : ℝ, A.radius ≤ t ∧
      p = (A.center.1 + t * A.direction.1, A.center.2 + t * A.direction.2)}

def euclideanArrangement {n : ℕ} (A : Fin n → EuclideanLollipop) : Set (ℝ × ℝ) :=
  ⋃ i, euclideanCarrier (A i)

abbrev EuclideanRegions {n : ℕ} (A : Fin n → EuclideanLollipop) :=
  ConnectedComponents (↥((euclideanArrangement A)ᶜ))

/-- Finiteness is explicit in both clauses. The maximum is characterized
by a universal upper bound and actual geometric attainment. -/
def HasEuclideanRegionMaximum (n k : ℕ) : Prop :=
  (∀ A : Fin n → EuclideanLollipop,
    Finite (EuclideanRegions A) ∧ Nat.card (EuclideanRegions A) ≤ k) ∧
  ∃ A : Fin n → EuclideanLollipop,
    Finite (EuclideanRegions A) ∧ Nat.card (EuclideanRegions A) = k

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

/-- The full Euclidean statement, with ordinary definitions matching the
independent Challenge. The coordinate conversion preserves every carrier. -/
theorem regionFormula_isEuclideanMaximum (n : ℕ) :
    HasEuclideanRegionMaximum n (regionFormula n) := by
  let toGeometry : EuclideanLollipop → _root_.Lollipop.Geometry.Lollipop := fun A =>
    ⟨A.center, A.radius, A.direction, A.radius_pos, A.direction_unit⟩
  let fromGeometry : _root_.Lollipop.Geometry.Lollipop → EuclideanLollipop := fun A =>
    ⟨A.center, A.radius, A.direction, A.radius_pos, A.direction_unit⟩
  have hmax := _root_.Lollipop.Geometry.hasRegionMaximum n
  constructor
  · intro A
    exact hmax.1 (fun i => toGeometry (A i))
  · obtain ⟨A, hfinite, hcard⟩ := hmax.2
    exact ⟨fun i => fromGeometry (A i), hfinite, hcard⟩

end LollipopChallenge
