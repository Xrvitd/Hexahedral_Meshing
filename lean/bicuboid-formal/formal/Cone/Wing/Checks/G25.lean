import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0025_0 : table.node 25 (false,false,false) := by decide +kernel
private theorem block_0025_1 : table.node 25 (false,false,true) := by decide +kernel
private theorem block_0025_2 : table.node 25 (false,true,false) := by decide +kernel
private theorem block_0025_3 : table.node 25 (false,true,true) := by decide +kernel
private theorem block_0025_4 : table.node 25 (true,false,false) := by decide +kernel
private theorem block_0025_5 : table.node 25 (true,false,true) := by decide +kernel
private theorem block_0025_6 : table.node 25 (true,true,false) := by decide +kernel
private theorem block_0025_7 : table.node 25 (true,true,true) := by decide +kernel
private theorem block_0025 : Part table 25 1 := Table.nodes block_0025_0 block_0025_1 block_0025_2 block_0025_3 block_0025_4 block_0025_5 block_0025_6 block_0025_7 (by decide +kernel)
theorem done_25 : Part table 25 1 :=
  block_0025

end HexMesh.Cone.Wing
