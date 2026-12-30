import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0013_0 : table.node 13 (false,false,false) := by decide +kernel
private theorem block_0013_1 : table.node 13 (false,false,true) := by decide +kernel
private theorem block_0013_2 : table.node 13 (false,true,false) := by decide +kernel
private theorem block_0013_3 : table.node 13 (false,true,true) := by decide +kernel
private theorem block_0013_4 : table.node 13 (true,false,false) := by decide +kernel
private theorem block_0013_5 : table.node 13 (true,false,true) := by decide +kernel
private theorem block_0013_6 : table.node 13 (true,true,false) := by decide +kernel
private theorem block_0013_7 : table.node 13 (true,true,true) := by decide +kernel
private theorem block_0013 : Part table 13 1 := Table.nodes block_0013_0 block_0013_1 block_0013_2 block_0013_3 block_0013_4 block_0013_5 block_0013_6 block_0013_7 (by decide +kernel)
theorem done_13 : Part table 13 1 :=
  block_0013

end HexMesh.Cone.Wing
