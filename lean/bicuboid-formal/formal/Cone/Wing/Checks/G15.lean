import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0015_0 : table.node 15 (false,false,false) := by decide +kernel
private theorem block_0015_1 : table.node 15 (false,false,true) := by decide +kernel
private theorem block_0015_2 : table.node 15 (false,true,false) := by decide +kernel
private theorem block_0015_3 : table.node 15 (false,true,true) := by decide +kernel
private theorem block_0015_4 : table.node 15 (true,false,false) := by decide +kernel
private theorem block_0015_5 : table.node 15 (true,false,true) := by decide +kernel
private theorem block_0015_6 : table.node 15 (true,true,false) := by decide +kernel
private theorem block_0015_7 : table.node 15 (true,true,true) := by decide +kernel
private theorem block_0015 : Part table 15 1 := Table.nodes block_0015_0 block_0015_1 block_0015_2 block_0015_3 block_0015_4 block_0015_5 block_0015_6 block_0015_7 (by decide +kernel)
theorem done_15 : Part table 15 1 :=
  block_0015

end HexMesh.Cone.Wing
