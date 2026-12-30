import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0003_0 : table.node 3 (false,false,false) := by decide +kernel
private theorem block_0003_1 : table.node 3 (false,false,true) := by decide +kernel
private theorem block_0003_2 : table.node 3 (false,true,false) := by decide +kernel
private theorem block_0003_3 : table.node 3 (false,true,true) := by decide +kernel
private theorem block_0003_4 : table.node 3 (true,false,false) := by decide +kernel
private theorem block_0003_5 : table.node 3 (true,false,true) := by decide +kernel
private theorem block_0003_6 : table.node 3 (true,true,false) := by decide +kernel
private theorem block_0003_7 : table.node 3 (true,true,true) := by decide +kernel
private theorem block_0003 : Part table 3 1 := Table.nodes block_0003_0 block_0003_1 block_0003_2 block_0003_3 block_0003_4 block_0003_5 block_0003_6 block_0003_7 (by decide +kernel)
theorem done_3 : Part table 3 1 :=
  block_0003

end HexMesh.Cone.Wing
