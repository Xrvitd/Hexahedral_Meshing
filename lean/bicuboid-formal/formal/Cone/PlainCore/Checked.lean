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

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

theorem valid : table.Valid :=
  finish (join (join (join (join done_0 (join done_1 done_2)) (join (join done_3 done_4) (join done_5 done_6))) (join (join (join done_7 done_8) (join done_9 done_10)) (join (join done_11 done_12) (join done_13 done_14)))) (join (join (join done_15 (join done_16 done_17)) (join (join done_18 done_19) (join done_20 done_21))) (join (join (join done_22 done_23) (join done_24 done_25)) (join (join done_26 done_27) (join done_28 done_29))))) (by decide +kernel)

end HexMesh.Cone.PlainCore
