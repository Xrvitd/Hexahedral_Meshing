import Bridge
import Cone
import Cone.Adaptive
import Cone.Ahead
import Cone.Align
import Cone.AllJoin
import Cone.Area
import Cone.Around
import Cone.Assignment
import Cone.Back
import Cone.Balance
import Cone.BarAngle
import Cone.BarBound
import Cone.BarFlow
import Cone.BarLight
import Cone.Barrier
import Cone.Bars
import Cone.Barycentric
import Cone.Beam
import Cone.Belt.Checked
import Cone.Belt.Checks.G00
import Cone.Belt.Data
import Cone.Belt.Ports
import Cone.Belt.cells
import Cone.Belt.planes
import Cone.Belt.points
import Cone.Belt.rim
import Cone.Boundary
import Cone.Box
import Cone.Bricks
import Cone.BridgeBound
import Cone.BridgeCharts
import Cone.BridgeFaces
import Cone.BridgeFrame
import Cone.BridgeJoin
import Cone.BridgeLaw
import Cone.BridgeMatch
import Cone.BridgePoles
import Cone.BridgeVolumes
import Cone.BridgeWindow
import Cone.Canopy
import Cone.ChainMesh
import Cone.Change
import Cone.Chart
import Cone.Charting
import Cone.Check
import Cone.Checks
import Cone.Choices
import Cone.Chord
import Cone.Circulation
import Cone.Closest
import Cone.Collapse
import Cone.ColumnProduct
import Cone.Compass
import Cone.Compatibility
import Cone.ConeEdge
import Cone.ConeGate
import Cone.ConeTest
import Cone.Coning
import Cone.Contact
import Cone.Convex
import Cone.Coordinates
import Cone.Core.Checked
import Cone.Core.Checks.G00
import Cone.Core.Checks.G01
import Cone.Core.Checks.G02
import Cone.Core.Checks.G03
import Cone.Core.Checks.G04
import Cone.Core.Checks.G05
import Cone.Core.Checks.G06
import Cone.Core.Checks.G07
import Cone.Core.Checks.G08
import Cone.Core.Checks.G09
import Cone.Core.Checks.G10
import Cone.Core.Checks.G11
import Cone.Core.Checks.G12
import Cone.Core.Checks.G13
import Cone.Core.Checks.G14
import Cone.Core.Checks.G15
import Cone.Core.Checks.G16
import Cone.Core.Checks.G17
import Cone.Core.Checks.G18
import Cone.Core.Checks.G19
import Cone.Core.Checks.G20
import Cone.Core.Checks.G21
import Cone.Core.Checks.G22
import Cone.Core.Checks.G23
import Cone.Core.Checks.G24
import Cone.Core.Checks.G25
import Cone.Core.Checks.G26
import Cone.Core.Checks.G27
import Cone.Core.Data
import Cone.Core.Ports
import Cone.Core.cells
import Cone.Core.planes
import Cone.Core.points
import Cone.Core.rim
import Cone.CornerAim
import Cone.CornerBound
import Cone.CornerFlow
import Cone.CornerLight
import Cone.CornerMesh
import Cone.Corners
import Cone.Cotransfer
import Cone.Coupling
import Cone.Cover
import Cone.Crossing
import Cone.Crown
import Cone.CrownAim
import Cone.CrownBound
import Cone.CrownJoin
import Cone.CrownMove
import Cone.CrownRatio
import Cone.CrownSides
import Cone.CubeMiddle
import Cone.CubeMinors
import Cone.Current
import Cone.Cut
import Cone.Deck
import Cone.Dense
import Cone.Directed
import Cone.Dispatch
import Cone.Distance
import Cone.Drift
import Cone.DriftBound
import Cone.DriftFrame
import Cone.DriftLayer
import Cone.DriftMotion
import Cone.DriftPlanes
import Cone.EdgeLengths
import Cone.ElementMap
import Cone.Envelope
import Cone.Equator
import Cone.FaceChoice
import Cone.Fan
import Cone.Ferry
import Cone.Flap
import Cone.FlapCover
import Cone.FlapPort
import Cone.FlapRim
import Cone.FlapRoute
import Cone.FlapSolid
import Cone.FlatCycle
import Cone.FlexRing
import Cone.Flight
import Cone.FluxMesh
import Cone.Focused
import Cone.FoldBound
import Cone.FoldChart
import Cone.FoldDouble
import Cone.FoldFill
import Cone.FoldNet
import Cone.FoldRing
import Cone.FoldSix
import Cone.FoldSum
import Cone.FoldTabs
import Cone.FoldTriple
import Cone.FoldWeights
import Cone.Follow
import Cone.Forest
import Cone.Fork
import Cone.Fragment
import Cone.Glide
import Cone.GlideCap
import Cone.GuideRay
import Cone.Guides
import Cone.Halves
import Cone.Healing
import Cone.Hinge
import Cone.HingeMark
import Cone.HingeRay
import Cone.Inside
import Cone.Invariant
import Cone.Landing
import Cone.LastAxis
import Cone.Layer
import Cone.Layout
import Cone.LayoutDet
import Cone.LayoutPos
import Cone.Ledge
import Cone.LedgeLight
import Cone.LedgeRoute
import Cone.LedgeSide
import Cone.Lens
import Cone.LensCap
import Cone.LensLow
import Cone.LensMove
import Cone.LensView
import Cone.Light
import Cone.Local
import Cone.Locked
import Cone.Looking
import Cone.Loop
import Cone.LowAim
import Cone.LowFan
import Cone.LowMove
import Cone.Mantle
import Cone.Margin00
import Cone.Margin01
import Cone.Margin10
import Cone.Margin11
import Cone.Margin20
import Cone.Margin21
import Cone.Meaning
import Cone.Mesh
import Cone.MeshChange
import Cone.Motion
import Cone.Motor
import Cone.NetBound
import Cone.NetCircuit
import Cone.NetLedger
import Cone.NetPair
import Cone.Normalize
import Cone.OneAxis
import Cone.Order
import Cone.Orientation
import Cone.Outer
import Cone.Panel
import Cone.Parallel
import Cone.ParallelQuad
import Cone.ParamCube
import Cone.Patch
import Cone.Pattern
import Cone.Physical
import Cone.PhysicalMap
import Cone.Place
import Cone.PlainBound
import Cone.PlainCore.Checked
import Cone.PlainCore.Checks.G00
import Cone.PlainCore.Checks.G01
import Cone.PlainCore.Checks.G02
import Cone.PlainCore.Checks.G03
import Cone.PlainCore.Checks.G04
import Cone.PlainCore.Checks.G05
import Cone.PlainCore.Checks.G06
import Cone.PlainCore.Checks.G07
import Cone.PlainCore.Checks.G08
import Cone.PlainCore.Checks.G09
import Cone.PlainCore.Checks.G10
import Cone.PlainCore.Checks.G11
import Cone.PlainCore.Checks.G12
import Cone.PlainCore.Checks.G13
import Cone.PlainCore.Checks.G14
import Cone.PlainCore.Checks.G15
import Cone.PlainCore.Checks.G16
import Cone.PlainCore.Checks.G17
import Cone.PlainCore.Checks.G18
import Cone.PlainCore.Checks.G19
import Cone.PlainCore.Checks.G20
import Cone.PlainCore.Checks.G21
import Cone.PlainCore.Checks.G22
import Cone.PlainCore.Checks.G23
import Cone.PlainCore.Checks.G24
import Cone.PlainCore.Checks.G25
import Cone.PlainCore.Checks.G26
import Cone.PlainCore.Checks.G27
import Cone.PlainCore.Checks.G28
import Cone.PlainCore.Checks.G29
import Cone.PlainCore.Data
import Cone.PlainCore.Ports
import Cone.PlainCore.cells
import Cone.PlainCore.planes
import Cone.PlainCore.points
import Cone.PlainCore.rim
import Cone.PlainPairs
import Cone.PlaneSide
import Cone.Plate
import Cone.PolarCube
import Cone.PoleOrbit
import Cone.Poles
import Cone.Poly
import Cone.PortBound
import Cone.PortJoin
import Cone.PortMesh
import Cone.PowerCheck
import Cone.Projective
import Cone.Pull
import Cone.PyramidShape
import Cone.QualityBound
import Cone.Radial
import Cone.Rail
import Cone.RatioTest
import Cone.Rays
import Cone.Ready
import Cone.Real
import Cone.Rigidity
import Cone.RimChart
import Cone.RimLight
import Cone.RimRun
import Cone.RingRays
import Cone.Rise
import Cone.Rising
import Cone.Rotate
import Cone.Ruling
import Cone.ScaledBound
import Cone.Seams
import Cone.SecantWalk
import Cone.Sector
import Cone.Sequence
import Cone.Shadow
import Cone.ShapeAdj
import Cone.ShapeBound
import Cone.ShapeBox
import Cone.ShapeColumns
import Cone.ShapeCubic
import Cone.ShapeGap
import Cone.ShapePrism
import Cone.ShapeThickness
import Cone.ShapeWall
import Cone.ShapeWeights
import Cone.Shared
import Cone.Shell
import Cone.Shutter
import Cone.Sides
import Cone.Sight
import Cone.SingleBound
import Cone.SingleDial
import Cone.SkewBar
import Cone.Slide
import Cone.Slip
import Cone.Slopes
import Cone.Span
import Cone.Spokes
import Cone.Stacks
import Cone.Star
import Cone.Straight
import Cone.StrandBound
import Cone.StrandFour
import Cone.StrandSum
import Cone.Strides
import Cone.Strut
import Cone.Swatch
import Cone.SweepBlocks
import Cone.Sync
import Cone.ThreeRatios
import Cone.Tight
import Cone.Tiny
import Cone.Transport
import Cone.TriBaseChart
import Cone.TriBottom
import Cone.TriBound
import Cone.TriCap
import Cone.TriChain
import Cone.TriCharts
import Cone.TriDuo
import Cone.TriEdge
import Cone.TriFront
import Cone.TriGate
import Cone.TriHinge
import Cone.TriJoin
import Cone.TriLift
import Cone.TriLights
import Cone.TriMesh
import Cone.TriPattern
import Cone.TriReady
import Cone.TriRefund
import Cone.TriRoof
import Cone.TriRun
import Cone.TriSeam
import Cone.TriSeven
import Cone.TriSigns
import Cone.TriSingle
import Cone.TriSolid
import Cone.TriTune
import Cone.TriWest
import Cone.Triple
import Cone.Tune
import Cone.Twin
import Cone.TwinSweep
import Cone.TwoEnds
import Cone.TwoOrders
import Cone.TwoStep
import Cone.United
import Cone.Volume
import Cone.WallSteps
import Cone.Warp
import Cone.Wing.Checked
import Cone.Wing.Checks.G00
import Cone.Wing.Checks.G01
import Cone.Wing.Checks.G02
import Cone.Wing.Checks.G03
import Cone.Wing.Checks.G04
import Cone.Wing.Checks.G05
import Cone.Wing.Checks.G06
import Cone.Wing.Checks.G07
import Cone.Wing.Checks.G08
import Cone.Wing.Checks.G09
import Cone.Wing.Checks.G10
import Cone.Wing.Checks.G11
import Cone.Wing.Checks.G12
import Cone.Wing.Checks.G13
import Cone.Wing.Checks.G14
import Cone.Wing.Checks.G15
import Cone.Wing.Checks.G16
import Cone.Wing.Checks.G17
import Cone.Wing.Checks.G18
import Cone.Wing.Checks.G19
import Cone.Wing.Checks.G20
import Cone.Wing.Checks.G21
import Cone.Wing.Checks.G22
import Cone.Wing.Checks.G23
import Cone.Wing.Checks.G24
import Cone.Wing.Checks.G25
import Cone.Wing.Data
import Cone.Wing.Ports
import Cone.Wing.cells
import Cone.Wing.planes
import Cone.Wing.points
import Cone.Wing.rim
import Cone.Wrap
import CornerFloor
import FaceLattice
import FiniteOrbit
import Geometry
import LargeRows
import Partition
import PlainAudit
import Polytopes
import Reading
import Relayer
import Solid
import ThinSample
import Lean.Util.CollectAxioms

open Lean
set_option maxHeartbeats 400000000
set_option maxRecDepth 32768

-- This inspects declarations from the original imported modules only.
-- It adds no theorem or axiom to their proofs.
run_elab do
  let env ← getEnv
  let wanted : List String := ["Bridge",
    "Cone",
    "Cone.Adaptive",
    "Cone.Ahead",
    "Cone.Align",
    "Cone.AllJoin",
    "Cone.Area",
    "Cone.Around",
    "Cone.Assignment",
    "Cone.Back",
    "Cone.Balance",
    "Cone.BarAngle",
    "Cone.BarBound",
    "Cone.BarFlow",
    "Cone.BarLight",
    "Cone.Barrier",
    "Cone.Bars",
    "Cone.Barycentric",
    "Cone.Beam",
    "Cone.Belt.Checked",
    "Cone.Belt.Checks.G00",
    "Cone.Belt.Data",
    "Cone.Belt.Ports",
    "Cone.Belt.cells",
    "Cone.Belt.planes",
    "Cone.Belt.points",
    "Cone.Belt.rim",
    "Cone.Boundary",
    "Cone.Box",
    "Cone.Bricks",
    "Cone.BridgeBound",
    "Cone.BridgeCharts",
    "Cone.BridgeFaces",
    "Cone.BridgeFrame",
    "Cone.BridgeJoin",
    "Cone.BridgeLaw",
    "Cone.BridgeMatch",
    "Cone.BridgePoles",
    "Cone.BridgeVolumes",
    "Cone.BridgeWindow",
    "Cone.Canopy",
    "Cone.ChainMesh",
    "Cone.Change",
    "Cone.Chart",
    "Cone.Charting",
    "Cone.Check",
    "Cone.Checks",
    "Cone.Choices",
    "Cone.Chord",
    "Cone.Circulation",
    "Cone.Closest",
    "Cone.Collapse",
    "Cone.ColumnProduct",
    "Cone.Compass",
    "Cone.Compatibility",
    "Cone.ConeEdge",
    "Cone.ConeGate",
    "Cone.ConeTest",
    "Cone.Coning",
    "Cone.Contact",
    "Cone.Convex",
    "Cone.Coordinates",
    "Cone.Core.Checked",
    "Cone.Core.Checks.G00",
    "Cone.Core.Checks.G01",
    "Cone.Core.Checks.G02",
    "Cone.Core.Checks.G03",
    "Cone.Core.Checks.G04",
    "Cone.Core.Checks.G05",
    "Cone.Core.Checks.G06",
    "Cone.Core.Checks.G07",
    "Cone.Core.Checks.G08",
    "Cone.Core.Checks.G09",
    "Cone.Core.Checks.G10",
    "Cone.Core.Checks.G11",
    "Cone.Core.Checks.G12",
    "Cone.Core.Checks.G13",
    "Cone.Core.Checks.G14",
    "Cone.Core.Checks.G15",
    "Cone.Core.Checks.G16",
    "Cone.Core.Checks.G17",
    "Cone.Core.Checks.G18",
    "Cone.Core.Checks.G19",
    "Cone.Core.Checks.G20",
    "Cone.Core.Checks.G21",
    "Cone.Core.Checks.G22",
    "Cone.Core.Checks.G23",
    "Cone.Core.Checks.G24",
    "Cone.Core.Checks.G25",
    "Cone.Core.Checks.G26",
    "Cone.Core.Checks.G27",
    "Cone.Core.Data",
    "Cone.Core.Ports",
    "Cone.Core.cells",
    "Cone.Core.planes",
    "Cone.Core.points",
    "Cone.Core.rim",
    "Cone.CornerAim",
    "Cone.CornerBound",
    "Cone.CornerFlow",
    "Cone.CornerLight",
    "Cone.CornerMesh",
    "Cone.Corners",
    "Cone.Cotransfer",
    "Cone.Coupling",
    "Cone.Cover",
    "Cone.Crossing",
    "Cone.Crown",
    "Cone.CrownAim",
    "Cone.CrownBound",
    "Cone.CrownJoin",
    "Cone.CrownMove",
    "Cone.CrownRatio",
    "Cone.CrownSides",
    "Cone.CubeMiddle",
    "Cone.CubeMinors",
    "Cone.Current",
    "Cone.Cut",
    "Cone.Deck",
    "Cone.Dense",
    "Cone.Directed",
    "Cone.Dispatch",
    "Cone.Distance",
    "Cone.Drift",
    "Cone.DriftBound",
    "Cone.DriftFrame",
    "Cone.DriftLayer",
    "Cone.DriftMotion",
    "Cone.DriftPlanes",
    "Cone.EdgeLengths",
    "Cone.ElementMap",
    "Cone.Envelope",
    "Cone.Equator",
    "Cone.FaceChoice",
    "Cone.Fan",
    "Cone.Ferry",
    "Cone.Flap",
    "Cone.FlapCover",
    "Cone.FlapPort",
    "Cone.FlapRim",
    "Cone.FlapRoute",
    "Cone.FlapSolid",
    "Cone.FlatCycle",
    "Cone.FlexRing",
    "Cone.Flight",
    "Cone.FluxMesh",
    "Cone.Focused",
    "Cone.FoldBound",
    "Cone.FoldChart",
    "Cone.FoldDouble",
    "Cone.FoldFill",
    "Cone.FoldNet",
    "Cone.FoldRing",
    "Cone.FoldSix",
    "Cone.FoldSum",
    "Cone.FoldTabs",
    "Cone.FoldTriple",
    "Cone.FoldWeights",
    "Cone.Follow",
    "Cone.Forest",
    "Cone.Fork",
    "Cone.Fragment",
    "Cone.Glide",
    "Cone.GlideCap",
    "Cone.GuideRay",
    "Cone.Guides",
    "Cone.Halves",
    "Cone.Healing",
    "Cone.Hinge",
    "Cone.HingeMark",
    "Cone.HingeRay",
    "Cone.Inside",
    "Cone.Invariant",
    "Cone.Landing",
    "Cone.LastAxis",
    "Cone.Layer",
    "Cone.Layout",
    "Cone.LayoutDet",
    "Cone.LayoutPos",
    "Cone.Ledge",
    "Cone.LedgeLight",
    "Cone.LedgeRoute",
    "Cone.LedgeSide",
    "Cone.Lens",
    "Cone.LensCap",
    "Cone.LensLow",
    "Cone.LensMove",
    "Cone.LensView",
    "Cone.Light",
    "Cone.Local",
    "Cone.Locked",
    "Cone.Looking",
    "Cone.Loop",
    "Cone.LowAim",
    "Cone.LowFan",
    "Cone.LowMove",
    "Cone.Mantle",
    "Cone.Margin00",
    "Cone.Margin01",
    "Cone.Margin10",
    "Cone.Margin11",
    "Cone.Margin20",
    "Cone.Margin21",
    "Cone.Meaning",
    "Cone.Mesh",
    "Cone.MeshChange",
    "Cone.Motion",
    "Cone.Motor",
    "Cone.NetBound",
    "Cone.NetCircuit",
    "Cone.NetLedger",
    "Cone.NetPair",
    "Cone.Normalize",
    "Cone.OneAxis",
    "Cone.Order",
    "Cone.Orientation",
    "Cone.Outer",
    "Cone.Panel",
    "Cone.Parallel",
    "Cone.ParallelQuad",
    "Cone.ParamCube",
    "Cone.Patch",
    "Cone.Pattern",
    "Cone.Physical",
    "Cone.PhysicalMap",
    "Cone.Place",
    "Cone.PlainBound",
    "Cone.PlainCore.Checked",
    "Cone.PlainCore.Checks.G00",
    "Cone.PlainCore.Checks.G01",
    "Cone.PlainCore.Checks.G02",
    "Cone.PlainCore.Checks.G03",
    "Cone.PlainCore.Checks.G04",
    "Cone.PlainCore.Checks.G05",
    "Cone.PlainCore.Checks.G06",
    "Cone.PlainCore.Checks.G07",
    "Cone.PlainCore.Checks.G08",
    "Cone.PlainCore.Checks.G09",
    "Cone.PlainCore.Checks.G10",
    "Cone.PlainCore.Checks.G11",
    "Cone.PlainCore.Checks.G12",
    "Cone.PlainCore.Checks.G13",
    "Cone.PlainCore.Checks.G14",
    "Cone.PlainCore.Checks.G15",
    "Cone.PlainCore.Checks.G16",
    "Cone.PlainCore.Checks.G17",
    "Cone.PlainCore.Checks.G18",
    "Cone.PlainCore.Checks.G19",
    "Cone.PlainCore.Checks.G20",
    "Cone.PlainCore.Checks.G21",
    "Cone.PlainCore.Checks.G22",
    "Cone.PlainCore.Checks.G23",
    "Cone.PlainCore.Checks.G24",
    "Cone.PlainCore.Checks.G25",
    "Cone.PlainCore.Checks.G26",
    "Cone.PlainCore.Checks.G27",
    "Cone.PlainCore.Checks.G28",
    "Cone.PlainCore.Checks.G29",
    "Cone.PlainCore.Data",
    "Cone.PlainCore.Ports",
    "Cone.PlainCore.cells",
    "Cone.PlainCore.planes",
    "Cone.PlainCore.points",
    "Cone.PlainCore.rim",
    "Cone.PlainPairs",
    "Cone.PlaneSide",
    "Cone.Plate",
    "Cone.PolarCube",
    "Cone.PoleOrbit",
    "Cone.Poles",
    "Cone.Poly",
    "Cone.PortBound",
    "Cone.PortJoin",
    "Cone.PortMesh",
    "Cone.PowerCheck",
    "Cone.Projective",
    "Cone.Pull",
    "Cone.PyramidShape",
    "Cone.QualityBound",
    "Cone.Radial",
    "Cone.Rail",
    "Cone.RatioTest",
    "Cone.Rays",
    "Cone.Ready",
    "Cone.Real",
    "Cone.Rigidity",
    "Cone.RimChart",
    "Cone.RimLight",
    "Cone.RimRun",
    "Cone.RingRays",
    "Cone.Rise",
    "Cone.Rising",
    "Cone.Rotate",
    "Cone.Ruling",
    "Cone.ScaledBound",
    "Cone.Seams",
    "Cone.SecantWalk",
    "Cone.Sector",
    "Cone.Sequence",
    "Cone.Shadow",
    "Cone.ShapeAdj",
    "Cone.ShapeBound",
    "Cone.ShapeBox",
    "Cone.ShapeColumns",
    "Cone.ShapeCubic",
    "Cone.ShapeGap",
    "Cone.ShapePrism",
    "Cone.ShapeThickness",
    "Cone.ShapeWall",
    "Cone.ShapeWeights",
    "Cone.Shared",
    "Cone.Shell",
    "Cone.Shutter",
    "Cone.Sides",
    "Cone.Sight",
    "Cone.SingleBound",
    "Cone.SingleDial",
    "Cone.SkewBar",
    "Cone.Slide",
    "Cone.Slip",
    "Cone.Slopes",
    "Cone.Span",
    "Cone.Spokes",
    "Cone.Stacks",
    "Cone.Star",
    "Cone.Straight",
    "Cone.StrandBound",
    "Cone.StrandFour",
    "Cone.StrandSum",
    "Cone.Strides",
    "Cone.Strut",
    "Cone.Swatch",
    "Cone.SweepBlocks",
    "Cone.Sync",
    "Cone.ThreeRatios",
    "Cone.Tight",
    "Cone.Tiny",
    "Cone.Transport",
    "Cone.TriBaseChart",
    "Cone.TriBottom",
    "Cone.TriBound",
    "Cone.TriCap",
    "Cone.TriChain",
    "Cone.TriCharts",
    "Cone.TriDuo",
    "Cone.TriEdge",
    "Cone.TriFront",
    "Cone.TriGate",
    "Cone.TriHinge",
    "Cone.TriJoin",
    "Cone.TriLift",
    "Cone.TriLights",
    "Cone.TriMesh",
    "Cone.TriPattern",
    "Cone.TriReady",
    "Cone.TriRefund",
    "Cone.TriRoof",
    "Cone.TriRun",
    "Cone.TriSeam",
    "Cone.TriSeven",
    "Cone.TriSigns",
    "Cone.TriSingle",
    "Cone.TriSolid",
    "Cone.TriTune",
    "Cone.TriWest",
    "Cone.Triple",
    "Cone.Tune",
    "Cone.Twin",
    "Cone.TwinSweep",
    "Cone.TwoEnds",
    "Cone.TwoOrders",
    "Cone.TwoStep",
    "Cone.United",
    "Cone.Volume",
    "Cone.WallSteps",
    "Cone.Warp",
    "Cone.Wing.Checked",
    "Cone.Wing.Checks.G00",
    "Cone.Wing.Checks.G01",
    "Cone.Wing.Checks.G02",
    "Cone.Wing.Checks.G03",
    "Cone.Wing.Checks.G04",
    "Cone.Wing.Checks.G05",
    "Cone.Wing.Checks.G06",
    "Cone.Wing.Checks.G07",
    "Cone.Wing.Checks.G08",
    "Cone.Wing.Checks.G09",
    "Cone.Wing.Checks.G10",
    "Cone.Wing.Checks.G11",
    "Cone.Wing.Checks.G12",
    "Cone.Wing.Checks.G13",
    "Cone.Wing.Checks.G14",
    "Cone.Wing.Checks.G15",
    "Cone.Wing.Checks.G16",
    "Cone.Wing.Checks.G17",
    "Cone.Wing.Checks.G18",
    "Cone.Wing.Checks.G19",
    "Cone.Wing.Checks.G20",
    "Cone.Wing.Checks.G21",
    "Cone.Wing.Checks.G22",
    "Cone.Wing.Checks.G23",
    "Cone.Wing.Checks.G24",
    "Cone.Wing.Checks.G25",
    "Cone.Wing.Data",
    "Cone.Wing.Ports",
    "Cone.Wing.cells",
    "Cone.Wing.planes",
    "Cone.Wing.points",
    "Cone.Wing.rim",
    "Cone.Wrap",
    "CornerFloor",
    "FaceLattice",
    "FiniteOrbit",
    "Geometry",
    "LargeRows",
    "Partition",
    "PlainAudit",
    "Polytopes",
    "Reading",
    "Relayer",
    "Solid",
    "ThinSample"]
  let roots : List String := ["HexMesh.Cone.Shell.Original.trident_intact",
    "HexMesh.Cone.Shell.Original.plain544_intact",
    "HexMesh.Cone.Shell.Original.common_bounds",
    "HexMesh.Cone.Collar.Window.rawPairs",
    "HexMesh.Cone.Collar.Window.twoCores",
    "HexMesh.Cone.Collar.Window.paired_shells",
    "HexMesh.Cone.Collar.Window.triCore",
    "HexMesh.Cone.Collar.Window.tridentJoin",
    "HexMesh.Cone.Shell.Original.quality_finish",
    "HexMesh.Cone.Paper.common_point_iff",
    "HexMesh.Cone.Paper.one_tick_iff",
    "HexMesh.Cone.Paper.agreement",
    "HexMesh.Cone.Paper.counts",
    "HexMesh.Cone.Trilinear.Shape.wall_limit",
    "HexMesh.Cone.Trilinear.Shape.Cols.face_floor",
    "HexMesh.Cone.Trilinear.Shape.Cols.bound_at_face",
    "HexMesh.Cone.Trilinear.Shape.Cols.s08_corner",
    "HexMesh.Cone.Trilinear.Shape.Cols.normal_corner",
    "HexMesh.Cone.Trilinear.Shape.Cols.optimal_completion",
    "HexMesh.Cone.Relayer.on_new_cap",
    "HexMesh.Cone.Relayer.pull_scale",
    "HexMesh.Cone.Relayer.moved_corner",
    "HexMesh.Cone.Relayer.two_steps",
    "HexMesh.Cone.Relayer.pull_row",
    "HexMesh.Cone.Relayer.coherent",
    "HexMesh.Cone.Relayer.carry_mesh",
    "HexMesh.Cone.Relayer.relayer",
    "FiniteOrbit.allFinite",
    "FiniteOrbit.signatureCounts",
    "FiniteOrbit.witnessChecks",
    "ThinSample.slab",
    "ThinSample.spanRatio",
    "LargeRows.positive_determinants",
    "LargeRows.conjugate",
    "LargeRows.twelve_rays",
    "LargeRows.collar_rows",
    "LargeRows.first_collar",
    "LargeRows.second_collar",
    "LargeRows.nested"]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let names := env.header.moduleNames
  let mut reached := 0
  let mut declarations := 0
  let mut proofs := 0
  let mut helpers : List Name := []
  let mut localNames : NameSet := {}
  let mut summary : CollectAxioms.State := {}
  for i in [0:names.size] do
    let mod := names[i]!
    if wanted.contains mod.toString then
      reached := reached + 1
      let contents := env.header.moduleData[i]!.constants
      for c in contents do
        declarations := declarations + 1
        localNames := localNames.insert c.name
        if c.isUnsafe || c.isPartial then
          let .str base "_unsafe_rec" := c.name |
            throwError "unexpected unsafe declaration {c.name}"
          let some d := env.checked.get.find? base | throwError "missing parent {base}"
          if d.isUnsafe || d.isPartial then throwError "invalid recursion parent {base}"
          logInfo m!"COMPILER helper {c.name}"
          helpers := c.name :: helpers
          continue
        if let .axiomInfo _ := c then
          throwError "unexpected axiom in {mod}: {c.name}"
        if let .thmInfo _ := c then
          proofs := proofs + 1
        let (_, r) := ((CollectAxioms.collect c.name).run env).run summary
        summary := r
  unless reached == wanted.length do
    throwError "incomplete coverage {reached}/{wanted.length} modules"
  let mut graph := 0
  for z in summary.visited do
    let some e := env.checked.get.find? z | throwError "missing dependency {z}"
    if e.isUnsafe || e.isPartial then throwError "unsafe or partial dependency {z}"
    graph := graph + 1
  for n in helpers do
    if summary.visited.contains n then throwError "compiler helper in a checked proof: {n}"
  for n in summary.axioms do
    unless allowed.contains n do throwError "unexpected axiom in combined dependency graph: {n}"
  logInfo m!"ALL modules {reached}, local constants {declarations}, theorem declarations {proofs}"
  logInfo m!"ALL generated recursion helpers {helpers.length}, dependencies on these helpers 0"
  logInfo m!"ALL dependency graph {graph}, unsafe or partial dependencies 0"
  logInfo m!"ALL transitive axioms {summary.axioms}"
  for label in roots do
    let root := label.toName
    unless localNames.contains root do throwError "missing local theorem {root}"
    let some (.thmInfo _) := env.checked.get.find? root | throwError "not a theorem: {root}"
    let (_, s) := ((CollectAxioms.collect root).run env).run {}
    for ax in s.axioms do
      unless allowed.contains ax do throwError "unexpected axiom for {root}: {ax}"
    logInfo m!"ROOT {root}  axioms {s.axioms}"
    for (owner, must, avoid) in [("HexMesh.Cone.Shell.Original.trident_intact", ["HexMesh.Cone.Axes.cross", "HexMesh.Cone.Shell.Adaptive.weights", "HexMesh.Cone.Collar.Window.triCore", "HexMesh.Cone.Collar.Window.tridentJoin", "HexMesh.Cone.Shell.Adaptive.Double.merged", "HexMesh.Cone.Shell.Original.quality_finish"], ["HexMesh.Cone.Axes.pairedFull", "HexMesh.Cone.Shell.Adaptive.Plain.project", "HexMesh.Cone.Collar.Window.rawPairs"]),
        ("HexMesh.Cone.Collar.Window.rawPairs", ["HexMesh.Cone.Axes.cross", "HexMesh.Cone.Shell.Adaptive.weights", "HexMesh.Cone.Axes.pairedFull", "HexMesh.Cone.Shell.Adaptive.Plain.project"], ["HexMesh.Cone.Collar.Window.triCore", "HexMesh.Cone.Collar.Window.tridentJoin", "HexMesh.Cone.Shell.Adaptive.Double.merged"]),
        ("HexMesh.Cone.Shell.Original.plain544_intact", ["HexMesh.Cone.Axes.cross", "HexMesh.Cone.Shell.Adaptive.weights", "HexMesh.Cone.Axes.pairedFull", "HexMesh.Cone.Shell.Adaptive.Plain.project", "HexMesh.Cone.Shell.Original.finish"], ["HexMesh.Cone.Collar.Window.triCore", "HexMesh.Cone.Collar.Window.tridentJoin", "HexMesh.Cone.Shell.Adaptive.Double.merged", "HexMesh.Cone.Shell.Original.quality_finish"]),
        ("HexMesh.Cone.Shell.Original.common_bounds", ["HexMesh.Cone.Axes.cross", "HexMesh.Cone.Shell.Adaptive.weights", "HexMesh.Cone.Axes.pairedFull", "HexMesh.Cone.Shell.Adaptive.Plain.project", "HexMesh.Cone.Collar.Window.triCore", "HexMesh.Cone.Collar.Window.tridentJoin", "HexMesh.Cone.Shell.Adaptive.Double.merged", "HexMesh.Cone.Collar.Window.rawPairs", "HexMesh.Cone.Shell.Original.trident_intact", "HexMesh.Cone.Shell.Original.quality_finish"], []),
        ("HexMesh.Cone.Collar.Window.twoCores", ["HexMesh.Cone.Axes.cross", "HexMesh.Cone.Shell.Adaptive.weights", "HexMesh.Cone.Axes.pairedFull", "HexMesh.Cone.Shell.Adaptive.Plain.project", "HexMesh.Cone.Collar.Window.triCore", "HexMesh.Cone.Collar.Window.tridentJoin", "HexMesh.Cone.Shell.Adaptive.Double.merged"], []),
        ("HexMesh.Cone.Relayer.relayer", ["HexMesh.Cone.Relayer.carry_mesh", "HexMesh.Cone.Mesh.transport", "HexMesh.Cone.Relayer.pull_row"], ["HexMesh.Cone.Shell.Original.trident_intact"])] do
      if label == owner then
        for name in (must : List String) do
          unless s.visited.contains name.toName do
            throwError "missing dependency of {root}: {name}"
          logInfo m!"  REQUIRED {name}"
        for name in (avoid : List String) do
          if s.visited.contains name.toName then
            throwError "unwanted dependency of {root}: {name}"
          logInfo m!"  ABSENT {name}"
