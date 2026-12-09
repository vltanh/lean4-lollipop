module

public import Lollipop.RegionFormula

@[expose] public section

/-!
# The actual Euclidean target and one geometric lemma

The target counts connected components of the complement of circles and
outward radial rays in the real plane. It is deliberately distinct from the
proved graph theorem. `GeometricClaim` is a proposition, not a theorem.

The quadratic lemma below is a proved ingredient from the geometric argument;
it does not claim to establish all pair bounds or the topological bridges.
-/

namespace Lollipop.Geometry

abbrev Point := ℝ × ℝ

structure Lollipop where
  center : Point
  radius : ℝ
  direction : Point
  radius_pos : 0 < radius
  direction_unit : direction.1 ^ 2 + direction.2 ^ 2 = 1

def sqDist (p q : Point) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def radialPoint (A : Lollipop) (t : ℝ) : Point :=
  (A.center.1 + t * A.direction.1, A.center.2 + t * A.direction.2)

def carrier (A : Lollipop) : Set Point :=
  {p | sqDist p A.center = A.radius ^ 2} ∪
    {p | ∃ t : ℝ, A.radius ≤ t ∧ p = radialPoint A t}

def arrangement {n : ℕ} (A : Fin n → Lollipop) : Set Point :=
  ⋃ i, carrier (A i)

abbrev Regions {n : ℕ} (A : Fin n → Lollipop) :=
  ConnectedComponents (↥((arrangement A)ᶜ))

/-- The candidate number, not a definition of the geometric optimum. -/
abbrev regionFormula := _root_.Lollipop.regionFormula

/-- Explicit finiteness prevents `Nat.card` on an infinite type from making
the upper-bound clause vacuous. -/
def HasRegionMaximum (n k : ℕ) : Prop :=
  (∀ A : Fin n → Lollipop, Finite (Regions A) ∧ Nat.card (Regions A) ≤ k) ∧
  ∃ A : Fin n → Lollipop, Finite (Regions A) ∧ Nat.card (Regions A) = k

/-- The full original problem. No theorem proving this proposition is
asserted by the graph-only Palomar package. -/
def GeometricClaim : Prop := ∀ n : ℕ, HasRegionMaximum n (regionFormula n)

def projectedCenter (A B : Lollipop) : ℝ :=
  (B.center.1 - A.center.1) * A.direction.1 +
    (B.center.2 - A.center.2) * A.direction.2

theorem ray_circle_polynomial (A B : Lollipop) (t : ℝ) :
    sqDist (radialPoint A t) B.center - B.radius ^ 2 =
      t ^ 2 - 2 * projectedCenter A B * t +
        sqDist A.center B.center - B.radius ^ 2 := by
  dsimp [sqDist, radialPoint, projectedCenter]
  linear_combination t ^ 2 * A.direction_unit

/-- Two distinct roots beyond the positive radius force the product of the
roots to exceed the squared radius. -/
theorem two_roots_force_separation (r s b d x y : ℝ)
    (hr : 0 < r) (hx : r < x) (hy : r < y) (hne : x ≠ y)
    (hqx : x ^ 2 - 2 * b * x + d - s ^ 2 = 0)
    (hqy : y ^ 2 - 2 * b * y + d - s ^ 2 = 0) :
    r ^ 2 + s ^ 2 < d := by
  have hfactor : (x - y) * (x + y - 2 * b) = 0 := by
    nlinarith only [hqx, hqy]
  have hsum : x + y - 2 * b = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hne)
  have hproduct : d - s ^ 2 = x * y := by
    linear_combination hqx - x * hsum
  have hp : r ^ 2 < x * y := by
    have h1 := mul_lt_mul_of_pos_right hx (lt_trans hr hy)
    have h2 := mul_lt_mul_of_pos_left hy hr
    nlinarith only [h1, h2]
  linarith

/-- A ray meeting the other circle twice beyond its anchor forces the
center-distance condition used in Paulsen's intriguing-pair bound. -/
theorem two_outward_hits_force_separation (A B : Lollipop) (x y : ℝ)
    (hx : A.radius < x) (hy : A.radius < y) (hne : x ≠ y)
    (hqx : sqDist (radialPoint A x) B.center = B.radius ^ 2)
    (hqy : sqDist (radialPoint A y) B.center = B.radius ^ 2) :
    A.radius ^ 2 + B.radius ^ 2 < sqDist A.center B.center := by
  apply two_roots_force_separation A.radius B.radius (projectedCenter A B)
    (sqDist A.center B.center) x y A.radius_pos hx hy hne
  · have h := ray_circle_polynomial A B x
    rw [hqx] at h
    linarith
  · have h := ray_circle_polynomial A B y
    rw [hqy] at h
    linarith

end Lollipop.Geometry
