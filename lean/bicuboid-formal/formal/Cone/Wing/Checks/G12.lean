import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0012_0 : table.node 12 (false,false,false) := by decide +kernel
private theorem block_0012_1 : table.node 12 (false,false,true) := by decide +kernel
private theorem block_0012_2 : table.node 12 (false,true,false) := by decide +kernel
private theorem block_0012_3 : table.node 12 (false,true,true) := by decide +kernel
private theorem block_0012_4 : table.node 12 (true,false,false) := by decide +kernel
private theorem block_0012_5 : table.node 12 (true,false,true) := by decide +kernel
private theorem block_0012_6 : table.node 12 (true,true,false) := by decide +kernel
private theorem block_0012_7 : table.node 12 (true,true,true) := by decide +kernel
private theorem block_0012 : Part table 12 1 := Table.nodes block_0012_0 block_0012_1 block_0012_2 block_0012_3 block_0012_4 block_0012_5 block_0012_6 block_0012_7 (by decide +kernel)
theorem done_12 : Part table 12 1 :=
  block_0012

end HexMesh.Cone.Wing
