import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0021_0 : table.node 21 (false,false,false) := by decide +kernel
private theorem block_0021_1 : table.node 21 (false,false,true) := by decide +kernel
private theorem block_0021_2 : table.node 21 (false,true,false) := by decide +kernel
private theorem block_0021_3 : table.node 21 (false,true,true) := by decide +kernel
private theorem block_0021_4 : table.node 21 (true,false,false) := by decide +kernel
private theorem block_0021_5 : table.node 21 (true,false,true) := by decide +kernel
private theorem block_0021_6 : table.node 21 (true,true,false) := by decide +kernel
private theorem block_0021_7 : table.node 21 (true,true,true) := by decide +kernel
private theorem block_0021 : Part table 21 1 := Table.nodes block_0021_0 block_0021_1 block_0021_2 block_0021_3 block_0021_4 block_0021_5 block_0021_6 block_0021_7 (by decide +kernel)
theorem done_21 : Part table 21 1 :=
  block_0021

end HexMesh.Cone.Wing
