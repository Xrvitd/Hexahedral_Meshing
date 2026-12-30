import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0022_0 : table.node 22 (false,false,false) := by decide +kernel
private theorem block_0022_1 : table.node 22 (false,false,true) := by decide +kernel
private theorem block_0022_2 : table.node 22 (false,true,false) := by decide +kernel
private theorem block_0022_3 : table.node 22 (false,true,true) := by decide +kernel
private theorem block_0022_4 : table.node 22 (true,false,false) := by decide +kernel
private theorem block_0022_5 : table.node 22 (true,false,true) := by decide +kernel
private theorem block_0022_6 : table.node 22 (true,true,false) := by decide +kernel
private theorem block_0022_7 : table.node 22 (true,true,true) := by decide +kernel
private theorem block_0022 : Part table 22 1 := Table.nodes block_0022_0 block_0022_1 block_0022_2 block_0022_3 block_0022_4 block_0022_5 block_0022_6 block_0022_7 (by decide +kernel)
theorem done_22 : Part table 22 1 :=
  block_0022

end HexMesh.Cone.Wing
