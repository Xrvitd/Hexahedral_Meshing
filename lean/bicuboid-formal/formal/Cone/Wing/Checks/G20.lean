import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0020_0 : table.node 20 (false,false,false) := by decide +kernel
private theorem block_0020_1 : table.node 20 (false,false,true) := by decide +kernel
private theorem block_0020_2 : table.node 20 (false,true,false) := by decide +kernel
private theorem block_0020_3 : table.node 20 (false,true,true) := by decide +kernel
private theorem block_0020_4 : table.node 20 (true,false,false) := by decide +kernel
private theorem block_0020_5 : table.node 20 (true,false,true) := by decide +kernel
private theorem block_0020_6 : table.node 20 (true,true,false) := by decide +kernel
private theorem block_0020_7 : table.node 20 (true,true,true) := by decide +kernel
private theorem block_0020 : Part table 20 1 := Table.nodes block_0020_0 block_0020_1 block_0020_2 block_0020_3 block_0020_4 block_0020_5 block_0020_6 block_0020_7 (by decide +kernel)
theorem done_20 : Part table 20 1 :=
  block_0020

end HexMesh.Cone.Wing
