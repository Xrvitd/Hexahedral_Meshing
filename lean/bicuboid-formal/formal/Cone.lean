import Cone.TriSeven
import Cone.TriPattern
import Cone.ShapeGap
import Cone.TriSingle
import Cone.ShapeWall
import Cone.TriBound
import Cone.StrandFour
import Cone.BridgeBound
import Cone.FoldSix
import Cone.FoldNet
import Cone.FoldBound
import Cone.PhysicalMap
import Cone.ScaledBound
import Cone.NetBound
import Cone.SingleBound
import Cone.PortBound
import Cone.BarBound
import Cone.CornerBound
import Cone.CrownBound
import Cone.DriftBound
import Cone.Shared
import Cone.Align
import Cone.Directed
import Cone.Focused
import Cone.OneAxis
import Cone.Halves
import Cone.Parallel
import Cone.Triple
import Cone.Stacks
import Cone.Twin
import Cone.Mantle
import Cone.Adaptive
open HexMesh.Cone
#print HexMesh.Cone.Mesh
#print HexMesh.Cone.Shell.Original.Embedded
#print HexMesh.Cone.Shell.Original.Regular
#check HexMesh.Cone.Shell.convex_intact
#check HexMesh.Cone.Shell.Original.convex_intact
#print axioms HexMesh.Cone.Core.fill
#print axioms HexMesh.Cone.Wing.fill
#print axioms HexMesh.Cone.Belt.fill
#print axioms HexMesh.Cone.Axes.cross
#print axioms HexMesh.Cone.Axes.paired
#print axioms HexMesh.Cone.Shell.tree_solvable
#print axioms HexMesh.Cone.Shell.coherent
#print axioms HexMesh.Cone.Shell.five_pairs
#print axioms HexMesh.Cone.mesh_of_trace
#print axioms HexMesh.Cone.Shell.intact
#print axioms HexMesh.Cone.Shell.convex_intact
#print axioms HexMesh.Cone.Shell.Original.convex_intact
#check HexMesh.Cone.Shell.Original.switched_intact
#check HexMesh.Cone.Shell.Original.adaptive_intact
#check HexMesh.Cone.Shell.Original.balanced_intact
#print axioms HexMesh.Cone.Shell.Ratios.solve
#print axioms HexMesh.Cone.Shell.Sheet.straight
#print axioms HexMesh.Cone.Shell.Adaptive.weights
#print axioms HexMesh.Cone.Shell.Adaptive.exact_test
#print axioms HexMesh.Cone.Shell.Adaptive.assemble
#print axioms HexMesh.Cone.Shell.Original.switched_intact
#print axioms HexMesh.Cone.Shell.Original.adaptive_intact
#print axioms HexMesh.Cone.Shell.Original.balanced_intact
#check HexMesh.Cone.Shell.Original.mantle_intact
#print axioms HexMesh.Cone.Collar.ring_frame
#print axioms HexMesh.Cone.Collar.Roof.exists_steps
#print axioms HexMesh.Cone.Collar.Roof.cap
#print axioms HexMesh.Cone.Collar.Layer.realizes
#print axioms HexMesh.Cone.Collar.alternatives
#print axioms HexMesh.Cone.Shell.Adaptive.project
#print axioms HexMesh.Cone.Shell.Original.mantle_intact
#check HexMesh.Cone.Shell.Original.double_intact
#print axioms HexMesh.Cone.Collar.again
#print axioms HexMesh.Cone.Collar.twin
#print axioms HexMesh.Cone.Shell.Original.double_intact
#check HexMesh.Cone.Shell.Original.stack_intact
#print axioms HexMesh.Cone.Collar.Stack.use
#print axioms HexMesh.Cone.Shell.Original.stack_intact
#check HexMesh.Cone.Shell.Original.compass_intact
#check HexMesh.Cone.Shell.Original.triple_intact
#print axioms HexMesh.Cone.Collar.Glide.cap
#print axioms HexMesh.Cone.Collar.beam
#print axioms HexMesh.Cone.Collar.strides
#print axioms HexMesh.Cone.Collar.Motor.layer
#print axioms HexMesh.Cone.Collar.Picture.quarter_eq
#print axioms HexMesh.Cone.Collar.Picture.swapEnds_eq
#print axioms HexMesh.Cone.Collar.Heading.single
#print axioms HexMesh.Cone.Shell.Original.compass_intact
#print axioms HexMesh.Cone.Collar.Motor.follow
#print axioms HexMesh.Cone.Collar.Motor.sync
#print axioms HexMesh.Cone.Collar.Heading.dual
#print axioms HexMesh.Cone.Shell.Original.triple_intact
#check HexMesh.Cone.Shell.Original.ruled_intact
#print axioms HexMesh.Cone.Collar.top_zero
#print axioms HexMesh.Cone.Collar.bottom_zero
#print axioms HexMesh.Cone.Collar.Motor.longitudinal
#print axioms HexMesh.Cone.Collar.lower_axis
#print axioms HexMesh.Cone.Collar.Heading.five
#print axioms HexMesh.Cone.Shell.Original.ruled_intact
#check HexMesh.Cone.Shell.Original.halves_intact
#print axioms HexMesh.Cone.Collar.Roof.flat_waist
#print axioms HexMesh.Cone.Collar.plate
#print axioms HexMesh.Cone.Collar.halves
#print axioms HexMesh.Cone.Shell.Original.halves_intact
#check HexMesh.Cone.Collar.Stack.persistent
#check HexMesh.Cone.Collar.Stack.limit
#check HexMesh.Cone.Shell.Original.spoke_intact
#check HexMesh.Cone.Shell.Original.one_axis_intact
#print axioms HexMesh.Cone.Collar.Layer.rays
#print axioms HexMesh.Cone.Collar.Layer.invariant
#print axioms HexMesh.Cone.Collar.Layer.limit
#print axioms HexMesh.Cone.Collar.zero_ring
#print axioms HexMesh.Cone.Collar.cap_collapse
#print axioms HexMesh.Cone.Collar.Admissible.thick
#print axioms HexMesh.Cone.Collar.Layer.warp
#print axioms HexMesh.Cone.Collar.Stack.persistent
#print axioms HexMesh.Cone.Collar.Stack.limit
#print axioms HexMesh.Cone.Collar.Heading.spoke
#print axioms HexMesh.Cone.Collar.Heading.oneAxis
#print axioms HexMesh.Cone.Shell.Original.spoke_intact
#print axioms HexMesh.Cone.Shell.Original.one_axis_intact
#check HexMesh.Cone.Shell.Original.focused_intact
#check HexMesh.Cone.Shell.Original.focused₂_intact
#print axioms HexMesh.Cone.Sweep.run
#print axioms HexMesh.Cone.Sweep.Frame4.certify
#print axioms HexMesh.Cone.Sweep.parameters
#print axioms HexMesh.Cone.Sweep.Params.margin00
#print axioms HexMesh.Cone.Sweep.Params.margin01
#print axioms HexMesh.Cone.Sweep.Params.margin10
#print axioms HexMesh.Cone.Sweep.Params.margin11
#print axioms HexMesh.Cone.Sweep.Params.margin20
#print axioms HexMesh.Cone.Sweep.Params.margin21
#print axioms HexMesh.Cone.Sweep.Layout.blocks
#print axioms HexMesh.Cone.Sweep.Layout.heal
#print axioms HexMesh.Cone.Sweep.Layout.unified
#print axioms HexMesh.Cone.Axes.paired_tight
#print axioms HexMesh.Cone.Shell.Sheet.tight
#print axioms HexMesh.Cone.Collar.Motor.ahead
#print axioms HexMesh.Cone.Shell.Adaptive.dispatch
#print axioms HexMesh.Cone.Collar.Heading.focus
#print axioms HexMesh.Cone.Collar.Heading.focus₂
#print axioms HexMesh.Cone.Shell.Original.focused_intact
#print axioms HexMesh.Cone.Shell.Original.focused₂_intact
#check HexMesh.Cone.Shell.Original.directed_intact
#print axioms HexMesh.Cone.Collar.Picture.mirror_eq
#print axioms HexMesh.Cone.Collar.rotate_rising
#print axioms HexMesh.Cone.Shell.Adaptive.chain_acyclic
#print axioms HexMesh.Cone.Shell.Adaptive.chain_mesh
#print axioms HexMesh.Cone.Collar.Heading.directed
#print axioms HexMesh.Cone.Shell.Original.directed_intact
#print axioms HexMesh.Cone.Shell.Adaptive.slide_acyclic
#print axioms HexMesh.Cone.Shell.Adaptive.slide_mesh
#print axioms HexMesh.Cone.Collar.Heading.slide
#check HexMesh.Cone.Shell.Original.slide_intact
#print axioms HexMesh.Cone.Shell.Original.slide_intact
#print axioms HexMesh.Cone.Collar.Heading.finishFirst
#check HexMesh.Cone.Shell.Original.align_intact
#print axioms HexMesh.Cone.Shell.Original.align_intact
#print axioms HexMesh.Cone.Sweep.Equator.Route.travel
#print axioms HexMesh.Cone.Shell.Adaptive.Double.merged
#print axioms HexMesh.Cone.Collar.Floor.fan
#print axioms HexMesh.Cone.Collar.Motor.open_center
#print axioms HexMesh.Cone.Shell.Adaptive.unite_mesh
#print axioms HexMesh.Cone.Shell.Adaptive.thread_mesh
#print axioms HexMesh.Cone.Collar.Heading.shared
#check HexMesh.Cone.Shell.Original.shared_intact
#print axioms HexMesh.Cone.Shell.Original.shared_intact
#check HexMesh.Cone.Shell.Original.glue_first_intact
#print axioms HexMesh.Cone.Shell.Original.glue_first_intact
#print axioms HexMesh.Cone.Collar.Redraw.closes_iff
#print axioms HexMesh.Cone.Collar.Redraw.corrected
#print axioms HexMesh.Cone.Collar.Redraw.charts
#print axioms HexMesh.Cone.Collar.Redraw.Chart.Motion.safe
#print axioms HexMesh.Cone.Collar.Redraw.Chart.Safe.layer
#print axioms HexMesh.Cone.Collar.Redraw.Chart.Safe.frame
#print axioms HexMesh.Cone.Collar.Redraw.Chart.of_gap
#print axioms HexMesh.Cone.Collar.Redraw.Chart.fill
#check HexMesh.Cone.Shell.Original.redraw_intact
#print axioms HexMesh.Cone.Shell.Original.redraw_intact
#check HexMesh.Cone.Shell.Original.crown_intact
#print axioms HexMesh.Cone.Shell.Original.crown_intact
#check HexMesh.Cone.Shell.Original.crown_flat_intact
#print axioms HexMesh.Cone.Shell.Original.crown_flat_intact
#print axioms HexMesh.Cone.Collar.Crown.Setting.dial
#print axioms HexMesh.Cone.Collar.Crown.Dial.inside
#print axioms HexMesh.Cone.Collar.Crown.Inside.admissible
#print axioms HexMesh.Cone.Collar.Crown.Inside.six
#print axioms HexMesh.Cone.Collar.Crown.Dial.fill
#print axioms HexMesh.Cone.Collar.Crown.Setting.solve
#print axioms HexMesh.Cone.Collar.Crown.solve
#check HexMesh.Cone.Shell.Original.window_intact
#print axioms HexMesh.Cone.Shell.Original.window_intact
#print axioms HexMesh.Cone.Collar.Window.by_both
#print axioms HexMesh.Cone.Collar.Window.view
#print axioms HexMesh.Cone.Collar.Window.compress
#print axioms HexMesh.Cone.Collar.Window.aim
#print axioms HexMesh.Cone.Collar.Window.merged
#print axioms HexMesh.Cone.Collar.Window.flat_ray
#print axioms HexMesh.Cone.Collar.Window.flow
#print axioms HexMesh.Cone.Collar.Window.Lens.view
#print axioms HexMesh.Cone.Collar.Window.Lens.flat
#print axioms HexMesh.Cone.Collar.Window.separator
#print axioms HexMesh.Cone.Collar.Window.through
#print axioms HexMesh.Cone.Collar.Window.low_view
#print axioms HexMesh.Cone.Collar.Window.last_axis
#check HexMesh.Cone.Shell.Original.bar_one_intact
#print axioms HexMesh.Cone.Shell.Original.bar_one_intact
#check HexMesh.Cone.Shell.Original.bar_two_intact
#print axioms HexMesh.Cone.Shell.Original.bar_two_intact
#print axioms HexMesh.Cone.Collar.Window.joined_all
#print axioms HexMesh.Cone.Collar.Window.bar_level
#print axioms HexMesh.Cone.Collar.Window.not_blocked
#print axioms HexMesh.Cone.Collar.Window.shift_bars
#print axioms HexMesh.Cone.Collar.Window.lower
#print axioms HexMesh.Cone.Sweep.Flap.cover
#print axioms HexMesh.Cone.Shell.Sheet.port
#print axioms HexMesh.Cone.Collar.Window.skew_free
#print axioms HexMesh.Cone.Collar.Window.ledge
#print axioms HexMesh.Cone.Collar.Window.positive_b
#print axioms HexMesh.Cone.Collar.Window.guides
#print axioms HexMesh.Cone.Collar.Window.double_aim
#print axioms HexMesh.Cone.Collar.Window.cross_interval
#print axioms HexMesh.Cone.Collar.Window.landing
#print axioms HexMesh.Cone.Collar.Window.facing
#print axioms HexMesh.Cone.Collar.Window.lower_route
#print axioms HexMesh.Cone.Collar.Window.open_face
#print axioms HexMesh.Cone.Collar.Window.front_route
#print axioms HexMesh.Cone.Collar.Window.port_join
#print axioms HexMesh.Cone.Collar.Window.two_joints
#print axioms HexMesh.Cone.Collar.Window.either_end
#print axioms HexMesh.Cone.Collar.Window.port_solve
#check HexMesh.Cone.Shell.Original.port_intact
#print axioms HexMesh.Cone.Shell.Original.port_intact
#check HexMesh.Cone.Shell.Original.single_intact
#print axioms HexMesh.Cone.Shell.Original.single_intact
#check HexMesh.Cone.Shell.Original.quality_intact
#print axioms HexMesh.Cone.Shell.Original.quality_intact
#print axioms HexMesh.Cone.Collar.Window.Dial.single
#print axioms HexMesh.Cone.Collar.Window.measured_join
#print axioms HexMesh.Cone.Trilinear.difference
#print axioms HexMesh.Cone.Trilinear.signed
#print axioms HexMesh.Cone.Trilinear.signs
#print axioms HexMesh.Cone.Trilinear.all_pos
#print axioms HexMesh.Cone.Trilinear.expansion
#print axioms HexMesh.Cone.Trilinear.nonzero
#check HexMesh.Cone.Shell.Original.six_intact
#print axioms HexMesh.Cone.Shell.Original.six_intact
#check HexMesh.Cone.Shell.Original.net_intact
#print axioms HexMesh.Cone.Shell.Original.net_intact
#print axioms HexMesh.Cone.Sweep.Net.Marking.join
#print axioms HexMesh.Cone.Sweep.Net.Marking.credit
#print axioms HexMesh.Cone.Sweep.Net.Marking.circuit
#print axioms HexMesh.Cone.Sweep.Net.layered
#print axioms HexMesh.Cone.Trilinear.scaled_bound
#print axioms HexMesh.Cone.Trilinear.product_le
#print axioms HexMesh.Cone.Trilinear.majorize
#print axioms HexMesh.Cone.Trilinear.univalent
#print axioms HexMesh.Cone.Trilinear.pair_turn
#print axioms HexMesh.Cone.Trilinear.onto
#print axioms HexMesh.Cone.Trilinear.physical
#print axioms HexMesh.Cone.Trilinear.bijective
#print axioms HexMesh.Cone.Trilinear.motion
#print axioms HexMesh.Cone.Trilinear.optimal_axis
#print axioms HexMesh.Cone.Trilinear.chord_pos
#check HexMesh.Cone.Shell.Original.crease_intact
#print axioms HexMesh.Cone.Shell.Original.crease_intact
#check HexMesh.Cone.Shell.Original.crease_two_intact
#print axioms HexMesh.Cone.Shell.Original.crease_two_intact
#check HexMesh.Cone.Shell.Original.crease_any_intact
#print axioms HexMesh.Cone.Shell.Original.crease_any_intact
#check HexMesh.Cone.Shell.Original.fold_intact
#print axioms HexMesh.Cone.Shell.Original.fold_intact
#print axioms HexMesh.Cone.Sweep.Net.Marking.complete
#print axioms HexMesh.Cone.Sweep.Net.Fold.Chart.plain
#print axioms HexMesh.Cone.Sweep.Net.Fold.Chart.raised
#print axioms HexMesh.Cone.Sweep.Net.Fold.Rows.weights
#print axioms HexMesh.Cone.Sweep.Net.Fold.Rows.residual
#print axioms HexMesh.Cone.Sweep.Net.Fold.fill
#print axioms HexMesh.Cone.Sweep.Net.Fold.layer
#check HexMesh.Cone.Shell.Original.fold_net_intact
#print axioms HexMesh.Cone.Shell.Original.fold_net_intact
#print axioms HexMesh.Cone.Sweep.Net.Marking.foldCircuit
#print axioms HexMesh.Cone.Sweep.Net.foldLayered
#check HexMesh.Cone.Shell.Original.fourJoints_intact
#print axioms HexMesh.Cone.Shell.Original.fourJoints_intact
#check HexMesh.Cone.Shell.Original.creaseSix_intact
#print axioms HexMesh.Cone.Shell.Original.creaseSix_intact
#check HexMesh.Cone.Shell.Original.creaseSixAlt_intact
#print axioms HexMesh.Cone.Shell.Original.creaseSixAlt_intact
#check HexMesh.Cone.Shell.Original.bridgeWindow_intact
#print axioms HexMesh.Cone.Shell.Original.bridgeWindow_intact
#check HexMesh.Cone.Shell.Original.bridgeWindow_base_intact
#print axioms HexMesh.Cone.Shell.Original.bridgeWindow_base_intact
#check HexMesh.Cone.Shell.Original.bridgeWindow_one_intact
#print axioms HexMesh.Cone.Shell.Original.bridgeWindow_one_intact
#check HexMesh.Cone.Shell.Original.bridgeWindow_two_intact
#print axioms HexMesh.Cone.Shell.Original.bridgeWindow_two_intact
#print axioms HexMesh.Cone.Sweep.Net.Fold.Law.ordered
#print axioms HexMesh.Cone.Sweep.Net.Fold.Beam.cap₁
#print axioms HexMesh.Cone.Sweep.Net.Fold.Beam.cap₂
#print axioms HexMesh.Cone.Sweep.Net.Fold.Chart.measure
#print axioms HexMesh.Cone.Sweep.Net.Fold.Placed.direction
#print axioms HexMesh.Cone.Sweep.Net.Fold.Placed.folds
#print axioms HexMesh.Cone.Sweep.Net.Fold.Crossed.left
#print axioms HexMesh.Cone.Sweep.Net.Fold.Crossed.right
#print axioms HexMesh.Cone.Sweep.Net.Fold.JoinData.obtain_fold
#print axioms HexMesh.Cone.Sweep.Net.Fold.Beam.crease_det
#print axioms HexMesh.Cone.Sweep.Net.Fold.Beam.east_det
#print axioms HexMesh.Cone.Sweep.Net.Fold.Beam.west_det
#print axioms HexMesh.Cone.Sweep.Net.Fold.Beam.upper_det
#print axioms HexMesh.Cone.Sweep.Net.Fold.Beam.lower_det
#print axioms HexMesh.Cone.Sweep.Net.Fold.Beam.steady
#print axioms HexMesh.Cone.Sweep.Net.Fold.JoinData.near
#print axioms HexMesh.Cone.Sweep.Net.Fold.JoinData.build
#check HexMesh.Cone.Shell.Original.tripleSeven_intact
#print axioms HexMesh.Cone.Shell.Original.tripleSeven_intact
#check HexMesh.Cone.Shell.Original.tripleSevenAlt_intact
#print axioms HexMesh.Cone.Shell.Original.tripleSevenAlt_intact
#check HexMesh.Cone.Shell.Original.tripleEight_intact
#print axioms HexMesh.Cone.Shell.Original.tripleEight_intact
#check HexMesh.Cone.Shell.Original.twiceThree_intact
#print axioms HexMesh.Cone.Shell.Original.twiceThree_intact
#check HexMesh.Cone.Shell.Original.twiceThreeSide_intact
#print axioms HexMesh.Cone.Shell.Original.twiceThreeSide_intact
#check HexMesh.Cone.Shell.Original.twiceThreeTop_intact
#print axioms HexMesh.Cone.Shell.Original.twiceThreeTop_intact
#check HexMesh.Cone.Shell.Original.twiceThreeMid_intact
#print axioms HexMesh.Cone.Shell.Original.twiceThreeMid_intact
#check HexMesh.Cone.Shell.Original.ringTen_intact
#print axioms HexMesh.Cone.Shell.Original.ringTen_intact
#check HexMesh.Cone.Shell.Original.strand_net_intact
#print axioms HexMesh.Cone.Shell.Original.strand_net_intact
#check HexMesh.Cone.Shell.Original.strandFour_intact
#print axioms HexMesh.Cone.Shell.Original.strandFour_intact
#print axioms HexMesh.Cone.Sweep.Net.Orbit.Hop.ring
#print axioms HexMesh.Cone.Sweep.Net.Orbit.Move.close
#print axioms HexMesh.Cone.Sweep.Net.Orbit.Hop.same
#print axioms HexMesh.Cone.Sweep.Net.Marking.strandCircuit
#check HexMesh.Cone.Shell.Original.trident_intact
#print axioms HexMesh.Cone.Shell.Original.trident_intact
#print axioms HexMesh.Cone.Collar.Window.trident_solve
#print axioms HexMesh.Cone.Collar.Window.triCore
#print axioms HexMesh.Cone.Collar.Window.triEnd
#print axioms HexMesh.Cone.Collar.Window.tridentJoin
#print axioms HexMesh.Cone.Collar.Window.tridentInput
#print axioms HexMesh.Cone.Collar.Window.tridentMargins
#print axioms HexMesh.Cone.Collar.Window.tridentStitch
#print axioms HexMesh.Cone.Collar.Window.aimLit
#print axioms HexMesh.Cone.Sweep.Trident.Tune.solve
#print axioms HexMesh.Cone.Sweep.Trident.Tune.paid
#print axioms HexMesh.Cone.Sweep.Trident.Tune.four
#print axioms HexMesh.Cone.Sweep.Trident.duo
#print axioms HexMesh.Cone.Sweep.Trident.lift_ready
#print axioms HexMesh.Cone.Sweep.Trident.lift_safe
#print axioms HexMesh.Cone.Sweep.Trident.tune
#print axioms HexMesh.Cone.Sweep.Trident.Tune.bottom
#print axioms HexMesh.Cone.Sweep.Trident.Tune.westSigns
#print axioms HexMesh.Cone.Sweep.Trident.Tune.front
#print axioms HexMesh.Cone.Sweep.Trident.Tune.hinge
#print axioms HexMesh.Cone.Sweep.Trident.Tune.roofSigns
#print axioms HexMesh.Cone.Sweep.Trident.Tune.frontCoords
#print axioms HexMesh.Cone.Sweep.Trident.Tune.bottomCoords
#print axioms HexMesh.Cone.Sweep.Trident.Tune.roofStep
#print axioms HexMesh.Cone.Sweep.Trident.peeled
#print axioms HexMesh.Cone.Sweep.Trident.cap_solid
#print axioms HexMesh.Cone.Trilinear.Shape.certified
#print axioms HexMesh.Cone.Trilinear.Shape.preserve
#print axioms HexMesh.Cone.Trilinear.Shape.Cols.dual
#print axioms HexMesh.Cone.Trilinear.Shape.full_angle
#print axioms HexMesh.Cone.Trilinear.Shape.exact_shape
#print axioms HexMesh.Cone.Trilinear.Shape.cube
#print axioms HexMesh.Cone.Trilinear.Shape.no_angle_control
#print axioms HexMesh.Cone.Trilinear.Shape.Cols.aspect
#print axioms HexMesh.Cone.Trilinear.Shape.wall_limit
#print axioms HexMesh.Cone.Trilinear.Shape.forced_bad_corner
#print axioms HexMesh.Cone.Collar.Window.measured_four
#print axioms HexMesh.Cone.Collar.Window.oneTrident
#print axioms HexMesh.Cone.Collar.Window.Dial.four
#check HexMesh.Cone.Shell.Original.oneTrident_intact
#print axioms HexMesh.Cone.Shell.Original.oneTrident_intact
#print axioms HexMesh.Cone.Trilinear.Shape.Prism.frame
#print axioms HexMesh.Cone.Trilinear.Shape.Prism.ends
#print axioms HexMesh.Cone.Trilinear.Shape.Prism.halfway
#print axioms HexMesh.Cone.Trilinear.Shape.corner_gap
#print axioms HexMesh.Cone.Sweep.Net.linked_total
#check HexMesh.Cone.Shell.Original.linkedOne_intact
#print axioms HexMesh.Cone.Shell.Original.linkedOne_intact
#check HexMesh.Cone.Shell.Original.linkedTwo_intact
#print axioms HexMesh.Cone.Shell.Original.linkedTwo_intact
#check HexMesh.Cone.Shell.Original.upperContact_intact
#print axioms HexMesh.Cone.Shell.Original.upperContact_intact
#check HexMesh.Cone.Shell.Original.acrossWaist_intact
#print axioms HexMesh.Cone.Shell.Original.acrossWaist_intact
#print axioms HexMesh.Cone.Sweep.Net.withKJ_total
#print axioms HexMesh.Cone.Sweep.Net.withWX_total
