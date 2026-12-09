module

public import Lollipop.Extremal
public import Lollipop.GeometryStemObstruction
public import Lollipop.GeometryCircleObstruction

@[expose] public section

/-!
# Applying the exact graph bound to actual Euclidean lollipops

Both obstruction graphs are constructed from the actual directions, centers,
and radii. Their clique-freeness is proved, so the extremal bound applies
without hypotheses about clique-freeness or geometric general position.
Relating this score to crossings and complementary regions remains separate.
-/

namespace Lollipop.Geometry

theorem geometric_obstruction_score_le {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → Lollipop) :
    _root_.Lollipop.sigma (stemGraph A) (circleGraph A) ≤
      _root_.Lollipop.graphBound (Fintype.card V) := by
  exact _root_.Lollipop.twoGraph_bound _ _
    (stemGraph_cliqueFree A) (circleGraph_cliqueFree A)

end Lollipop.Geometry
