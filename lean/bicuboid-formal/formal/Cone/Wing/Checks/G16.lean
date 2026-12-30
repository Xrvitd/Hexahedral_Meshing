import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0016_0 : table.node 16 (false,false,false) := by decide +kernel
private theorem block_0016_1 : table.node 16 (false,false,true) := by decide +kernel
private theorem block_0016_2 : table.node 16 (false,true,false) := by decide +kernel
private theorem block_0016_3 : table.node 16 (false,true,true) := by decide +kernel
private theorem block_0016_4 : table.node 16 (true,false,false) := by decide +kernel
private theorem block_0016_5 : table.node 16 (true,false,true) := by decide +kernel
private theorem block_0016_6 : table.node 16 (true,true,false) := by decide +kernel
private theorem block_0016_7 : table.node 16 (true,true,true) := by decide +kernel
private theorem block_0016 : Part table 16 1 := Table.nodes block_0016_0 block_0016_1 block_0016_2 block_0016_3 block_0016_4 block_0016_5 block_0016_6 block_0016_7 (by decide +kernel)
theorem done_16 : Part table 16 1 :=
  block_0016

end HexMesh.Cone.Wing
