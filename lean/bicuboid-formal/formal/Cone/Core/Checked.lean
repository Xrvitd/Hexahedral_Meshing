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

namespace HexMesh.Cone.Core
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

theorem valid : table.Valid :=
  finish (join (join (join (join done_0 (join done_1 done_2)) (join (join done_3 done_4) (join done_5 done_6))) (join (join done_7 (join done_8 done_9)) (join (join done_10 done_11) (join done_12 done_13)))) (join (join (join done_14 (join done_15 done_16)) (join (join done_17 done_18) (join done_19 done_20))) (join (join done_21 (join done_22 done_23)) (join (join done_24 done_25) (join done_26 done_27))))) (by decide +kernel)

end HexMesh.Cone.Core
