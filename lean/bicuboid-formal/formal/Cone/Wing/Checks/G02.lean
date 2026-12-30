import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0002_0 : table.node 2 (false,false,false) := by decide +kernel
private theorem block_0002_1 : table.node 2 (false,false,true) := by decide +kernel
private theorem block_0002_2 : table.node 2 (false,true,false) := by decide +kernel
private theorem block_0002_3 : table.node 2 (false,true,true) := by decide +kernel
private theorem block_0002_4 : table.node 2 (true,false,false) := by decide +kernel
private theorem block_0002_5 : table.node 2 (true,false,true) := by decide +kernel
private theorem block_0002_6 : table.node 2 (true,true,false) := by decide +kernel
private theorem block_0002_7 : table.node 2 (true,true,true) := by decide +kernel
private theorem block_0002 : Part table 2 1 := Table.nodes block_0002_0 block_0002_1 block_0002_2 block_0002_3 block_0002_4 block_0002_5 block_0002_6 block_0002_7 (by decide +kernel)
theorem done_2 : Part table 2 1 :=
  block_0002

end HexMesh.Cone.Wing
