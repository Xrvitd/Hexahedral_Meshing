import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0000 : Part table 0 1 := by decide +kernel
theorem done_0 : Part table 0 1 :=
  block_0000

end HexMesh.Cone.PlainCore
