import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0018_0 : table.node 18 (false,false,false) := by decide +kernel
private theorem block_0018_1 : table.node 18 (false,false,true) := by decide +kernel
private theorem block_0018_2 : table.node 18 (false,true,false) := by decide +kernel
private theorem block_0018_3 : table.node 18 (false,true,true) := by decide +kernel
private theorem block_0018_4 : table.node 18 (true,false,false) := by decide +kernel
private theorem block_0018_5 : table.node 18 (true,false,true) := by decide +kernel
private theorem block_0018_6 : table.node 18 (true,true,false) := by decide +kernel
private theorem block_0018_7 : table.node 18 (true,true,true) := by decide +kernel
private theorem block_0018 : Part table 18 1 := Table.nodes block_0018_0 block_0018_1 block_0018_2 block_0018_3 block_0018_4 block_0018_5 block_0018_6 block_0018_7 (by decide +kernel)
theorem done_18 : Part table 18 1 :=
  block_0018

end HexMesh.Cone.Wing
