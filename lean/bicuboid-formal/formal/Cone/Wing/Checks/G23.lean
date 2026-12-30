import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0023_0 : table.node 23 (false,false,false) := by decide +kernel
private theorem block_0023_1 : table.node 23 (false,false,true) := by decide +kernel
private theorem block_0023_2 : table.node 23 (false,true,false) := by decide +kernel
private theorem block_0023_3 : table.node 23 (false,true,true) := by decide +kernel
private theorem block_0023_4 : table.node 23 (true,false,false) := by decide +kernel
private theorem block_0023_5 : table.node 23 (true,false,true) := by decide +kernel
private theorem block_0023_6 : table.node 23 (true,true,false) := by decide +kernel
private theorem block_0023_7 : table.node 23 (true,true,true) := by decide +kernel
private theorem block_0023 : Part table 23 1 := Table.nodes block_0023_0 block_0023_1 block_0023_2 block_0023_3 block_0023_4 block_0023_5 block_0023_6 block_0023_7 (by decide +kernel)
theorem done_23 : Part table 23 1 :=
  block_0023

end HexMesh.Cone.Wing
