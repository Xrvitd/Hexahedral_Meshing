import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0009_0 : table.node 9 (false,false,false) := by decide +kernel
private theorem block_0009_1 : table.node 9 (false,false,true) := by decide +kernel
private theorem block_0009_2 : table.node 9 (false,true,false) := by decide +kernel
private theorem block_0009_3 : table.node 9 (false,true,true) := by decide +kernel
private theorem block_0009_4 : table.node 9 (true,false,false) := by decide +kernel
private theorem block_0009_5 : table.node 9 (true,false,true) := by decide +kernel
private theorem block_0009_6 : table.node 9 (true,true,false) := by decide +kernel
private theorem block_0009_7 : table.node 9 (true,true,true) := by decide +kernel
private theorem block_0009 : Part table 9 1 := Table.nodes block_0009_0 block_0009_1 block_0009_2 block_0009_3 block_0009_4 block_0009_5 block_0009_6 block_0009_7 (by decide +kernel)
theorem done_9 : Part table 9 1 :=
  block_0009

end HexMesh.Cone.Wing
