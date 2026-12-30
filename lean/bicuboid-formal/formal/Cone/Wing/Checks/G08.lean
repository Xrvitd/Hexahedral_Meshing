import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0008_0 : table.node 8 (false,false,false) := by decide +kernel
private theorem block_0008_1 : table.node 8 (false,false,true) := by decide +kernel
private theorem block_0008_2 : table.node 8 (false,true,false) := by decide +kernel
private theorem block_0008_3 : table.node 8 (false,true,true) := by decide +kernel
private theorem block_0008_4 : table.node 8 (true,false,false) := by decide +kernel
private theorem block_0008_5 : table.node 8 (true,false,true) := by decide +kernel
private theorem block_0008_6 : table.node 8 (true,true,false) := by decide +kernel
private theorem block_0008_7 : table.node 8 (true,true,true) := by decide +kernel
private theorem block_0008 : Part table 8 1 := Table.nodes block_0008_0 block_0008_1 block_0008_2 block_0008_3 block_0008_4 block_0008_5 block_0008_6 block_0008_7 (by decide +kernel)
theorem done_8 : Part table 8 1 :=
  block_0008

end HexMesh.Cone.Wing
