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

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

theorem valid : table.Valid :=
  finish (join (join (join (join done_0 (join done_1 done_2)) (join done_3 (join done_4 done_5))) (join (join done_6 (join done_7 done_8)) (join (join done_9 done_10) (join done_11 done_12)))) (join (join (join done_13 (join done_14 done_15)) (join done_16 (join done_17 done_18))) (join (join done_19 (join done_20 done_21)) (join (join done_22 done_23) (join done_24 done_25))))) (by decide +kernel)

end HexMesh.Cone.Wing
