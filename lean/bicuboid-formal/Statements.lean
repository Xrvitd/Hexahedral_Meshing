import Bridge
import Reading
import Cone.TriPattern
import CornerFloor
import ThinSample
import FiniteOrbit
import Relayer
import LargeRows

/- A short reviewer-facing transcript. No statements are added to the library. -/
open HexMesh.Cone

#print Shell.Original.Embedded
#print Shell.Original.Regular
#print Realizes
#print Mesh
#print Trilinear.RegularQ1
#print Trilinear.HomeomorphicQ1
#print Shell.Original.SoundMesh
#check Shell.Original.trident_intact
#check Shell.Original.common_bounds
#check Shell.Original.quality_finish
#check Collar.Window.twoCores
#check Collar.Window.paired_shells
#check Shell.Original.linkedTwo_intact
#check Paper.common_point_iff
#check Paper.agreement

#print Trilinear.Shape.Cols.condition
#print Trilinear.Shape.Cols.floorValue
#print Trilinear.Shape.Cols.hasFace
#check Trilinear.Shape.Cols.bound_at_face
#check Trilinear.Shape.Cols.optimal_completion
#check Trilinear.Shape.Cols.s08_corner
#check Trilinear.Shape.wall_limit
#check Trilinear.Shape.forced_bad_corner
#check ThinSample.slab
#check ThinSample.spanRatio
#check FiniteOrbit.signatureCounts

#print Relayer.Boundary
#check Relayer.relayer
#check LargeRows.positive_determinants
#check LargeRows.conjugate
#check LargeRows.twelve_rays
#check LargeRows.collar_rows
#check LargeRows.first_collar
#check LargeRows.second_collar
#check LargeRows.nested
