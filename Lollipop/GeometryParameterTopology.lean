module

public import Lollipop.GeometryStatement

@[expose] public section

noncomputable section

namespace Lollipop.Geometry

/-- The ordinary coordinate topology on centers, positive radii and unit
directions. The constraints in `Lollipop` are propositions. -/
def lollipopCoordinates (A : Lollipop) : Point × ℝ × Point :=
  (A.center, A.radius, A.direction)

instance : TopologicalSpace Lollipop :=
  TopologicalSpace.induced lollipopCoordinates inferInstance

@[fun_prop]
theorem continuous_lollipop_center : Continuous (fun A : Lollipop => A.center) :=
  (continuous_induced_dom : Continuous lollipopCoordinates).fst

@[fun_prop]
theorem continuous_lollipop_radius : Continuous (fun A : Lollipop => A.radius) :=
  (continuous_induced_dom : Continuous lollipopCoordinates).snd.fst

@[fun_prop]
theorem continuous_lollipop_direction : Continuous (fun A : Lollipop => A.direction) :=
  (continuous_induced_dom : Continuous lollipopCoordinates).snd.snd

end Lollipop.Geometry
