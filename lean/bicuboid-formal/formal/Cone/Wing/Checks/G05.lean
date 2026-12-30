import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0005_0 : table.node 5 (false,false,false) := by decide +kernel
private theorem block_0005_1 : table.node 5 (false,false,true) := by decide +kernel
private theorem block_0005_2 : table.node 5 (false,true,false) := by decide +kernel
private theorem block_0005_3 : table.node 5 (false,true,true) := by decide +kernel
private theorem block_0005_4 : table.node 5 (true,false,false) := by decide +kernel
private theorem block_0005_5 : table.node 5 (true,false,true) := by decide +kernel
private theorem block_0005_6 : table.node 5 (true,true,false) := by decide +kernel
private theorem block_0005_7 : table.node 5 (true,true,true) := by decide +kernel
private theorem block_0005 : Part table 5 1 := Table.nodes block_0005_0 block_0005_1 block_0005_2 block_0005_3 block_0005_4 block_0005_5 block_0005_6 block_0005_7 (by decide +kernel)
theorem done_5 : Part table 5 1 :=
  block_0005

end HexMesh.Cone.Wing
