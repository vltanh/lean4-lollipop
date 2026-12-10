module

public meta import Lean.Elab.Command
import all Lollipop.BipartiteBound
import all Lollipop.Definitions
import all Lollipop.Extremal
import all Lollipop.GeneratorArithmetic
import all Lollipop.GeneratorCorrectness
import all Lollipop.GeneratorDefs
import all Lollipop.GeneratorExecution
import all Lollipop.GeneratorIntersections
import all Lollipop.GeneratorSearch
import all Lollipop.GeometryArcFamily
import all Lollipop.GeometryArcIncidence
import all Lollipop.GeometryArcIntersectionFiniteness
import all Lollipop.GeometryArcIntersections
import all Lollipop.GeometryArcNetwork
import all Lollipop.GeometryArcPaths
import all Lollipop.GeometryAttainment
import all Lollipop.GeometryBaseConstruction
import all Lollipop.GeometryCircleObstruction
import all Lollipop.GeometryCircleVectors
import all Lollipop.GeometryCloning
import all Lollipop.GeometryClosedCircleObstruction
import all Lollipop.GeometryClusterConstruction
import all Lollipop.GeometryClusterNeighborhood
import all Lollipop.GeometryCompactifiedSets
import all Lollipop.GeometryCrossingAdditivity
import all Lollipop.GeometryFinitePairCrossings
import all Lollipop.GeometryFiniteTotalCrossings
import all Lollipop.GeometryFiniteness
import all Lollipop.GeometryGraphBound
import all Lollipop.GeometryLollipopInsertion
import all Lollipop.GeometryLowerBounds
import all Lollipop.GeometryMaximum
import all Lollipop.GeometryMultiplicity
import all Lollipop.GeometryObstructions
import all Lollipop.GeometryOutside
import all Lollipop.GeometryPairComponents
import all Lollipop.GeometryPairCrossings
import all Lollipop.GeometryPairInduction
import all Lollipop.GeometryParameterTopology
import all Lollipop.GeometryRegionCount
import all Lollipop.GeometryRegionInduction
import all Lollipop.GeometryRegionVertices
import all Lollipop.GeometrySolution
import all Lollipop.GeometryStatement
import all Lollipop.GeometryStemObstruction
import all Lollipop.GeometryStrictPairs
import all Lollipop.GeometryTotalCrossings
import all Lollipop.GeometryUpperBound
import all Lollipop.GraphAttainment
import all Lollipop.GraphStructure
import all Lollipop.IntegerFormula
import all Lollipop.OptimizerStructure
import all Lollipop.PlaneArcCounting
import all Lollipop.PlaneArcCutConstruction
import all Lollipop.PlaneArcCuts
import all Lollipop.PlaneArcFamily
import all Lollipop.PlaneArcInsertion
import all Lollipop.PlaneArcIntervalInsertion
import all Lollipop.PlaneArcNetwork
import all Lollipop.PlaneArcSubdivision
import all Lollipop.PlaneCompactification
import all Lollipop.PlaneComponentCut
import all Lollipop.PlaneComponentGluing
import all Lollipop.PlaneIntervalComponents
import all Lollipop.PlaneLollipopInsertion
import all Lollipop.RegionFormula
import all Lollipop.SmallSupport
import all Lollipop.Support
import all Lollipop.Transfers
import all Lollipop.TriangleReduction
import all Lollipop
import all Palomar.Solution
import all PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
import all PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
import all PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import all PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces
import all PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import all PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import all PaperLib.Topology.Path.Arc

/-! Audit the axioms of the proof library, PaperLib sources, and Palomar Solution.
Each module is imported with `import all` to expose its proof bodies. -/

open Lean Elab Command

elab "#audit" : command => do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut failures : Array String := #[]
  for moduleName in env.header.moduleNames, moduleData in env.header.moduleData do
    if (`Lollipop).isPrefixOf moduleName || (`PaperLib).isPrefixOf moduleName ||
        moduleName == `Palomar.Solution then
      for decl in moduleData.constNames do
        let axioms ← liftCoreM <| collectAxioms decl
        let unexpected := axioms.filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          failures := failures.push s!"{decl}: {unexpected.toList}"
  unless failures.isEmpty do
    throwError ("Unexpected axioms:\n" ++ "\n".intercalate failures.toList)
  logInfo "The proof library, PaperLib sources, and Solution use only Lean's standard axioms."

#audit
