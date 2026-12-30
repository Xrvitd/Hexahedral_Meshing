import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0007_0 : table.node 7 (false,false,false) := by decide +kernel
private theorem block_0007_1 : table.node 7 (false,false,true) := by decide +kernel
private theorem block_0007_2 : table.node 7 (false,true,false) := by decide +kernel
private theorem block_0007_3 : table.node 7 (false,true,true) := by decide +kernel
private theorem block_0007_4 : table.node 7 (true,false,false) := by decide +kernel
private theorem block_0007_5 : table.node 7 (true,false,true) := by decide +kernel
private theorem block_0007_6 : table.node 7 (true,true,false) := by decide +kernel
private theorem block_0007_7 : table.node 7 (true,true,true) := by decide +kernel
private theorem block_0007 : Part table 7 1 := Table.nodes block_0007_0 block_0007_1 block_0007_2 block_0007_3 block_0007_4 block_0007_5 block_0007_6 block_0007_7 (by decide +kernel)
theorem done_7 : Part table 7 1 :=
  block_0007

end HexMesh.Cone.Wing
