import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0006_0 : table.node 6 (false,false,false) := by decide +kernel
private theorem block_0006_1 : table.node 6 (false,false,true) := by decide +kernel
private theorem block_0006_2 : table.node 6 (false,true,false) := by decide +kernel
private theorem block_0006_3 : table.node 6 (false,true,true) := by decide +kernel
private theorem block_0006_4 : table.node 6 (true,false,false) := by decide +kernel
private theorem block_0006_5 : table.node 6 (true,false,true) := by decide +kernel
private theorem block_0006_6 : table.node 6 (true,true,false) := by decide +kernel
private theorem block_0006_7 : table.node 6 (true,true,true) := by decide +kernel
private theorem block_0006 : Part table 6 1 := Table.nodes block_0006_0 block_0006_1 block_0006_2 block_0006_3 block_0006_4 block_0006_5 block_0006_6 block_0006_7 (by decide +kernel)
theorem done_6 : Part table 6 1 :=
  block_0006

end HexMesh.Cone.Wing
