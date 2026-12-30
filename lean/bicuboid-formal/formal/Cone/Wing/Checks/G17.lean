import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0017_0 : table.node 17 (false,false,false) := by decide +kernel
private theorem block_0017_1 : table.node 17 (false,false,true) := by decide +kernel
private theorem block_0017_2 : table.node 17 (false,true,false) := by decide +kernel
private theorem block_0017_3 : table.node 17 (false,true,true) := by decide +kernel
private theorem block_0017_4 : table.node 17 (true,false,false) := by decide +kernel
private theorem block_0017_5 : table.node 17 (true,false,true) := by decide +kernel
private theorem block_0017_6 : table.node 17 (true,true,false) := by decide +kernel
private theorem block_0017_7 : table.node 17 (true,true,true) := by decide +kernel
private theorem block_0017 : Part table 17 1 := Table.nodes block_0017_0 block_0017_1 block_0017_2 block_0017_3 block_0017_4 block_0017_5 block_0017_6 block_0017_7 (by decide +kernel)
theorem done_17 : Part table 17 1 :=
  block_0017

end HexMesh.Cone.Wing
