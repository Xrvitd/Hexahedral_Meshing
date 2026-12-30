import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0004_0 : table.node 4 (false,false,false) := by decide +kernel
private theorem block_0004_1 : table.node 4 (false,false,true) := by decide +kernel
private theorem block_0004_2 : table.node 4 (false,true,false) := by decide +kernel
private theorem block_0004_3 : table.node 4 (false,true,true) := by decide +kernel
private theorem block_0004_4 : table.node 4 (true,false,false) := by decide +kernel
private theorem block_0004_5 : table.node 4 (true,false,true) := by decide +kernel
private theorem block_0004_6 : table.node 4 (true,true,false) := by decide +kernel
private theorem block_0004_7 : table.node 4 (true,true,true) := by decide +kernel
private theorem block_0004 : Part table 4 1 := Table.nodes block_0004_0 block_0004_1 block_0004_2 block_0004_3 block_0004_4 block_0004_5 block_0004_6 block_0004_7 (by decide +kernel)
theorem done_4 : Part table 4 1 :=
  block_0004

end HexMesh.Cone.Wing
