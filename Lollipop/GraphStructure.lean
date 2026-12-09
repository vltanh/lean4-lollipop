module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Tactic

/-!
# Local structure of a minimal-support weighted maximizer

An induced `P4` or two disjoint induced edges permits a convex weight
transfer. Once those patterns have been excluded, the elementary neighborhood
lemma below replaces the longer connected-complement argument in the original
manuscript. An isolated vertex of an induced edge plus a vertex has its entire
neighborhood in the common neighborhood of the edge. Moving one unit of weight
to the lighter endpoint strictly improves the objective.

All arguments in this module are about ordinary `SimpleGraph`s and finite
integer sums. They do not assume any geometric interpretation.
-/

@[expose] public section

namespace Lollipop

open scoped BigOperators

universe u

variable {V : Type u} (H : SimpleGraph V)

/-- Absence of an induced four-vertex path, written as its six pair tests.
The adjacency and nonadjacency tests force the four vertices to be distinct. -/
def InducedP4Free : Prop :=
  ∀ a b c d : V, H.Adj a b → H.Adj b c → H.Adj c d →
    ¬ H.Adj a c → ¬ H.Adj a d → ¬ H.Adj b d → False

/-- Absence of two disjoint induced edges, written as its six pair tests.
The adjacency and nonadjacency tests force the four vertices to be distinct. -/
def InducedTwoK2Free : Prop :=
  ∀ a b c d : V, H.Adj a b → H.Adj c d →
    ¬ H.Adj a c → ¬ H.Adj a d → ¬ H.Adj b c → ¬ H.Adj b d → False

/-- If `x` misses both endpoints of an edge, every neighbor of `x` is a
common neighbor of those endpoints, unless an induced `P4` or `2K2` occurs. -/
theorem neighbor_inclusion_of_induced_free
    (hP4 : InducedP4Free H) (hTwo : InducedTwoK2Free H)
    {x b c y : V} (hxb : ¬ H.Adj x b) (hxc : ¬ H.Adj x c)
    (hbc : H.Adj b c) (hxy : H.Adj x y) :
    H.Adj b y ∧ H.Adj c y := by
  by_cases hby : H.Adj b y
  · refine ⟨hby, ?_⟩
    by_contra hcy
    exact hP4 x y b c hxy hby.symm hbc hxb hxc
      (fun hyc => hcy hyc.symm)
  · by_cases hcy : H.Adj c y
    · exact (hP4 x y c b hxy hcy.symm hbc.symm hxc hxb
        (fun hyb => hby hyb.symm)).elim
    · exact (hTwo x y b c hxy hbc hxb hxc
        (fun hyb => hby hyb.symm) (fun hyc => hcy hyc.symm)).elim

section FiniteWeights

variable [Fintype V]

/-- The sum of the integer weights of the neighbors of `x`. -/
noncomputable def weightedDegree (m : V → ℤ) (x : V) : ℤ := by
  classical
  exact ∑ y : V, if H.Adj x y then m y else 0

/-- A missing neighbor contributes its full weight to a difference of
weighted degrees when the smaller neighborhood is included in the larger. -/
theorem weightedDegree_sub_ge_of_neighbor_inclusion
    (m : V → ℤ) (hm : ∀ v, 0 ≤ m v)
    {x b c : V} (hinc : ∀ y, H.Adj x y → H.Adj b y)
    (hbc : H.Adj b c) (hxc : ¬ H.Adj x c) :
    m c ≤ weightedDegree H m b - weightedDegree H m x := by
  classical
  let f : V → ℤ := fun y =>
    (if H.Adj b y then m y else 0) - (if H.Adj x y then m y else 0)
  have hf : ∀ y, 0 ≤ f y := by
    intro y
    by_cases hxy : H.Adj x y
    · have hby := hinc y hxy
      simp [f, hxy, hby]
    · by_cases hby : H.Adj b y
      · simpa [f, hxy, hby] using hm y
      · simp [f, hxy, hby]
  calc
    m c = f c := by simp [f, hbc, hxc]
    _ ≤ ∑ y : V, f y :=
      Finset.single_le_sum (fun y _ => hf y) (Finset.mem_univ c)
    _ = weightedDegree H m b - weightedDegree H m x := by
      simp [f, weightedDegree, Finset.sum_sub_distrib]

/-- The structural neighborhood lemma gives a quantitative degree gain. -/
theorem weightedDegree_sub_ge_of_induced_free
    (hP4 : InducedP4Free H) (hTwo : InducedTwoK2Free H)
    (m : V → ℤ) (hm : ∀ v, 0 ≤ m v)
    {x b c : V} (hxb : ¬ H.Adj x b) (hxc : ¬ H.Adj x c)
    (hbc : H.Adj b c) :
    m c ≤ weightedDegree H m b - weightedDegree H m x :=
  weightedDegree_sub_ge_of_neighbor_inclusion H m hm
    (fun y hxy =>
      (neighbor_inclusion_of_induced_free H hP4 hTwo hxb hxc hbc hxy).1)
    hbc hxc

/-- No allowed one-unit transfer along a nonedge improves the objective
whose pair weights are `1 + 2 * indicator H.Adj` off the diagonal. -/
def UnitTransferOptimal (m : V → ℤ) : Prop :=
  ∀ x b : V, x ≠ b → ¬ H.Adj x b →
    m x - m b - 1 +
      2 * (weightedDegree H m b - weightedDegree H m x) ≤ 0

/-- Positive weights and one-unit optimality exclude an induced edge plus
an isolated vertex once the two four-vertex transfer patterns are absent. -/
theorem not_isPathGraph3Compl_of_unitTransferOptimal
    (hP4 : InducedP4Free H) (hTwo : InducedTwoK2Free H)
    (m : V → ℤ) (hm : ∀ v, 0 < m v)
    (hopt : UnitTransferOptimal H m) (x b c : V) :
    ¬ H.IsPathGraph3Compl x b c := by
  intro hbad
  have hnonneg : ∀ v, 0 ≤ m v := fun v => le_of_lt (hm v)
  rcases le_total (m b) (m c) with hle | hle
  · have hgain := weightedDegree_sub_ge_of_induced_free H hP4 hTwo m hnonneg
      hbad.not_adj_fst hbad.not_adj_snd hbad.adj
    have hbound := hopt x b hbad.ne_fst hbad.not_adj_fst
    have hx := hm x
    have hc := hm c
    omega
  · have hgain := weightedDegree_sub_ge_of_induced_free H hP4 hTwo m hnonneg
      hbad.not_adj_snd hbad.not_adj_fst hbad.adj.symm
    have hbound := hopt x c hbad.ne_snd hbad.not_adj_snd
    have hx := hm x
    have hb := hm b
    omega

/-- Nonadjacency is transitive at a positive one-unit optimum with neither
of the convex-transfer patterns. This is Mathlib's ordinary definition of a
complete multipartite graph. -/
theorem isCompleteMultipartite_of_unitTransferOptimal
    (hP4 : InducedP4Free H) (hTwo : InducedTwoK2Free H)
    (m : V → ℤ) (hm : ∀ v, 0 < m v)
    (hopt : UnitTransferOptimal H m) :
    H.IsCompleteMultipartite := by
  refine ⟨?_⟩
  intro a b c hab hbc hac
  exact not_isPathGraph3Compl_of_unitTransferOptimal H hP4 hTwo m hm hopt b a c
    ⟨hac, fun hba => hab hba.symm, hbc⟩

end FiniteWeights

/-- A clique-free complete multipartite graph has a finite coloring which
identifies exactly its parts, including graphs with empty vertex type. -/
theorem exists_exact_coloring_of_completeMultipartite
    {k : ℕ} (hpart : H.IsCompleteMultipartite) (hfree : H.CliqueFree (k + 1)) :
    ∃ color : V → Fin k, ∀ x y, H.Adj x y ↔ color x ≠ color y := by
  classical
  obtain ⟨C⟩ : H.Colorable k := by
    simpa using hpart.colorable_of_cliqueFree hfree
  let q : V → Quotient hpart.setoid := Quotient.mk hpart.setoid
  refine ⟨fun v => C (q v).out, ?_⟩
  intro x y
  constructor
  · intro hxy heq
    have hx : ¬ H.Adj (q x).out x := @Quotient.mk_out V hpart.setoid x
    have hy : ¬ H.Adj (q y).out y := @Quotient.mk_out V hpart.setoid y
    have hout : H.Adj (q x).out (q y).out := by
      by_contra hno
      have hleft : ¬ H.Adj x (q y).out :=
        hpart.trans x (q x).out (q y).out (fun h => hx h.symm) hno
      exact (hpart.trans x (q y).out y hleft hy) hxy
    exact C.valid hout heq
  · intro hne
    by_contra hxy
    have hq : q x = q y := Quotient.sound hxy
    exact hne (congrArg (fun z : Quotient hpart.setoid => C z.out) hq)

/-- The three-part representation needed in the two-graph theorem. -/
theorem exists_exact_three_coloring
    (hpart : H.IsCompleteMultipartite) (hfree : H.CliqueFree 4) :
    ∃ color : V → Fin 3, ∀ x y, H.Adj x y ↔ color x ≠ color y :=
  exists_exact_coloring_of_completeMultipartite H hpart hfree

/-- The triangle-free case needs at most two parts. -/
theorem exists_exact_two_coloring
    (hpart : H.IsCompleteMultipartite) (hfree : H.CliqueFree 3) :
    ∃ color : V → Fin 2, ∀ x y, H.Adj x y ↔ color x ≠ color y :=
  exists_exact_coloring_of_completeMultipartite H hpart hfree

end Lollipop
