import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0024_0 : table.node 24 (false,false,false) := by decide +kernel
private theorem block_0024_1 : table.node 24 (false,false,true) := by decide +kernel
private theorem block_0024_2 : table.node 24 (false,true,false) := by decide +kernel
private theorem block_0024_3 : table.node 24 (false,true,true) := by decide +kernel
private theorem block_0024_4 : table.node 24 (true,false,false) := by decide +kernel
private theorem block_0024_5 : table.node 24 (true,false,true) := by decide +kernel
private theorem block_0024_6 : table.node 24 (true,true,false) := by decide +kernel
private theorem block_0024_7 : table.node 24 (true,true,true) := by decide +kernel
private theorem block_0024 : Part table 24 1 := Table.nodes block_0024_0 block_0024_1 block_0024_2 block_0024_3 block_0024_4 block_0024_5 block_0024_6 block_0024_7 (by decide +kernel)
theorem done_24 : Part table 24 1 :=
  block_0024

end HexMesh.Cone.Wing
