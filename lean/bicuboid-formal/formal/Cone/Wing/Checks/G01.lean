import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0001_0 : table.node 1 (false,false,false) := by decide +kernel
private theorem block_0001_1 : table.node 1 (false,false,true) := by decide +kernel
private theorem block_0001_2 : table.node 1 (false,true,false) := by decide +kernel
private theorem block_0001_3 : table.node 1 (false,true,true) := by decide +kernel
private theorem block_0001_4 : table.node 1 (true,false,false) := by decide +kernel
private theorem block_0001_5 : table.node 1 (true,false,true) := by decide +kernel
private theorem block_0001_6 : table.node 1 (true,true,false) := by decide +kernel
private theorem block_0001_7 : table.node 1 (true,true,true) := by decide +kernel
private theorem block_0001 : Part table 1 1 := Table.nodes block_0001_0 block_0001_1 block_0001_2 block_0001_3 block_0001_4 block_0001_5 block_0001_6 block_0001_7 (by decide +kernel)
theorem done_1 : Part table 1 1 :=
  block_0001

end HexMesh.Cone.Wing
