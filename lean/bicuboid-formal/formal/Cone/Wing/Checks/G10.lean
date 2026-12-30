import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0010_0 : table.node 10 (false,false,false) := by decide +kernel
private theorem block_0010_1 : table.node 10 (false,false,true) := by decide +kernel
private theorem block_0010_2 : table.node 10 (false,true,false) := by decide +kernel
private theorem block_0010_3 : table.node 10 (false,true,true) := by decide +kernel
private theorem block_0010_4 : table.node 10 (true,false,false) := by decide +kernel
private theorem block_0010_5 : table.node 10 (true,false,true) := by decide +kernel
private theorem block_0010_6 : table.node 10 (true,true,false) := by decide +kernel
private theorem block_0010_7 : table.node 10 (true,true,true) := by decide +kernel
private theorem block_0010 : Part table 10 1 := Table.nodes block_0010_0 block_0010_1 block_0010_2 block_0010_3 block_0010_4 block_0010_5 block_0010_6 block_0010_7 (by decide +kernel)
theorem done_10 : Part table 10 1 :=
  block_0010

end HexMesh.Cone.Wing
