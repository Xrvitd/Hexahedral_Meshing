import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0014_0 : table.node 14 (false,false,false) := by decide +kernel
private theorem block_0014_1 : table.node 14 (false,false,true) := by decide +kernel
private theorem block_0014_2 : table.node 14 (false,true,false) := by decide +kernel
private theorem block_0014_3 : table.node 14 (false,true,true) := by decide +kernel
private theorem block_0014_4 : table.node 14 (true,false,false) := by decide +kernel
private theorem block_0014_5 : table.node 14 (true,false,true) := by decide +kernel
private theorem block_0014_6 : table.node 14 (true,true,false) := by decide +kernel
private theorem block_0014_7 : table.node 14 (true,true,true) := by decide +kernel
private theorem block_0014 : Part table 14 1 := Table.nodes block_0014_0 block_0014_1 block_0014_2 block_0014_3 block_0014_4 block_0014_5 block_0014_6 block_0014_7 (by decide +kernel)
theorem done_14 : Part table 14 1 :=
  block_0014

end HexMesh.Cone.Wing
