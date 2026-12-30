import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0000_0 : table.node 0 (false,false,false) := by decide +kernel
private theorem block_0000_1 : table.node 0 (false,false,true) := by decide +kernel
private theorem block_0000_2 : table.node 0 (false,true,false) := by decide +kernel
private theorem block_0000_3 : table.node 0 (false,true,true) := by decide +kernel
private theorem block_0000_4 : table.node 0 (true,false,false) := by decide +kernel
private theorem block_0000_5 : table.node 0 (true,false,true) := by decide +kernel
private theorem block_0000_6 : table.node 0 (true,true,false) := by decide +kernel
private theorem block_0000_7 : table.node 0 (true,true,true) := by decide +kernel
private theorem block_0000 : Part table 0 1 := Table.nodes block_0000_0 block_0000_1 block_0000_2 block_0000_3 block_0000_4 block_0000_5 block_0000_6 block_0000_7 (by decide +kernel)
theorem done_0 : Part table 0 1 :=
  block_0000

end HexMesh.Cone.Wing
