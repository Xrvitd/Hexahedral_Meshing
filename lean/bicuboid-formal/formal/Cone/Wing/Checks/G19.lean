import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0019_0 : table.node 19 (false,false,false) := by decide +kernel
private theorem block_0019_1 : table.node 19 (false,false,true) := by decide +kernel
private theorem block_0019_2 : table.node 19 (false,true,false) := by decide +kernel
private theorem block_0019_3 : table.node 19 (false,true,true) := by decide +kernel
private theorem block_0019_4 : table.node 19 (true,false,false) := by decide +kernel
private theorem block_0019_5 : table.node 19 (true,false,true) := by decide +kernel
private theorem block_0019_6 : table.node 19 (true,true,false) := by decide +kernel
private theorem block_0019_7 : table.node 19 (true,true,true) := by decide +kernel
private theorem block_0019 : Part table 19 1 := Table.nodes block_0019_0 block_0019_1 block_0019_2 block_0019_3 block_0019_4 block_0019_5 block_0019_6 block_0019_7 (by decide +kernel)
theorem done_19 : Part table 19 1 :=
  block_0019

end HexMesh.Cone.Wing
