module

public import Lollipop.GraphAttainment
public import Lollipop.GeometrySolution
public import Lollipop.GeneratorExecution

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

/-- The cluster sizes selected by the residue table in the generator. -/
def generatorSizes (n : ℕ) : Fin 4 → ℕ :=
  let p : ℕ × ℕ × ℕ × ℕ :=
    match n % 16 with
    | 0 => (0, 0, 0, 0)
    | 1 => (1, 0, 0, 0)
    | 2 => (1, 0, 1, 0)
    | 3 => (1, 0, 1, 1)
    | 4 => (1, 1, 1, 1)
    | 5 => (1, 1, 2, 1)
    | 6 => (1, 1, 2, 2)
    | 7 => (2, 1, 2, 2)
    | 8 => (2, 1, 3, 2)
    | 9 => (2, 1, 3, 3)
    | 10 => (2, 2, 3, 3)
    | 11 => (2, 2, 4, 3)
    | 12 => (2, 2, 4, 4)
    | 13 => (3, 2, 4, 4)
    | 14 => (3, 3, 4, 4)
    | _ => (3, 3, 5, 4)
  let q := n / 16
  ![3 * q + p.1, 3 * q + p.2.1, 5 * q + p.2.2.1, 5 * q + p.2.2.2]

/-- Interpret the generator's rational coordinates in the real plane. -/
noncomputable def generatorArrangement {n : ℕ} (c : Fin n → Fin 4) (d : Fin n → ℕ) :
    Fin n → EuclideanLollipop := fun j =>
  let A := Lollipop.Generator.rationalFamily c d j
  { center := (A.center.1, A.center.2)
    radius := A.radius
    direction := (A.direction.1, A.direction.2)
    radius_pos := by exact_mod_cast A.radius_pos
    direction_unit := by
      dsimp
      exact_mod_cast A.direction_unit }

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

/-- The rational placement loop terminates for any order of the prescribed
cluster labels. Every completed execution avoids triple carrier points and
reports the exact maximum for its arrangement. -/
theorem rationalGenerator_correct (n : ℕ) :
    let V := Σ i : Fin 4, Fin (generatorSizes n i)
    Nonempty (Fin n ≃ V) ∧
      ∀ e : Fin n ≃ V,
        let c : Fin n → Fin 4 := fun j => (e j).1
        (∃ (d : Fin n → ℕ) (next : ℕ), Lollipop.Generator.RationalRun c d next) ∧
        ∀ d next, Lollipop.Generator.RationalRun c d next →
          let A := generatorArrangement c d
          Finite (EuclideanRegions A) ∧ Nat.card (EuclideanRegions A) = regionFormula n ∧
            (Lollipop.Generator.reportedRegions c d : ℤ) =
              97 * (n : ℤ) ^ 2 / 32 - n + 1 - correction n ∧
            (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ p : ℝ × ℝ,
              p ∈ euclideanCarrier (A i) → p ∈ euclideanCarrier (A j) →
                p ∈ euclideanCarrier (A k) → False) := by
  constructor
  · obtain ⟨e, _, _, _, _⟩ := Lollipop.Generator.generator_correct n
    exact ⟨e⟩
  · intro e
    constructor
    · obtain ⟨d, next, r, _, _, _⟩ := Lollipop.Generator.rational_generator_correct n e
      exact ⟨d, next, r⟩
    · intro d next r
      obtain ⟨hf, hregions, hreported⟩ := r.correct e
      refine ⟨hf, hregions, ?_, ?_⟩
      · exact (congrArg (fun k : ℕ => (k : ℤ)) hreported).trans
          (Lollipop.Generator.regionFormula_integer n)
      · let c : Fin n → Fin 4 := fun j => (e j).1
        have h := r.toRun.prefix
        have carrier_eq (i : Fin n) : euclideanCarrier (generatorArrangement c d i) =
            Lollipop.Geometry.carrier (Lollipop.Generator.family c d i) := by
          change Lollipop.Geometry.carrier (Lollipop.Generator.rationalFamily c d i).realize = _
          rw [Lollipop.Generator.rationalFamily,
            Lollipop.Generator.realize_rationalCopy (c i) (h.denominator_ge i)]
          rfl
        intro i j k hij hik hjk p hi hj hk
        exact h.noTriple i j k hij hik hjk p
          (carrier_eq i ▸ hi) (carrier_eq j ▸ hj) (carrier_eq k ▸ hk)

end LollipopChallenge
