import Cone.Checks
import Cone.Belt.Data

namespace HexMesh.Cone.Belt
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0000 : Part table 0 1 := by decide +kernel
private theorem block_0001 : Part table 1 1 := by decide +kernel
private theorem block_0002 : Part table 2 1 := by decide +kernel
private theorem block_0003 : Part table 3 1 := by decide +kernel
private theorem block_0004 : Part table 4 1 := by decide +kernel
private theorem block_0005 : Part table 5 1 := by decide +kernel
theorem done_0 : Part table 0 6 :=
  (join (join block_0000 (join block_0001 block_0002)) (join block_0003 (join block_0004 block_0005)))

end HexMesh.Cone.Belt
