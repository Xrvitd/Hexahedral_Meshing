import Cone.Checks
import Cone.Wing.Data

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0011_0 : table.node 11 (false,false,false) := by decide +kernel
private theorem block_0011_1 : table.node 11 (false,false,true) := by decide +kernel
private theorem block_0011_2 : table.node 11 (false,true,false) := by decide +kernel
private theorem block_0011_3 : table.node 11 (false,true,true) := by decide +kernel
private theorem block_0011_4 : table.node 11 (true,false,false) := by decide +kernel
private theorem block_0011_5 : table.node 11 (true,false,true) := by decide +kernel
private theorem block_0011_6 : table.node 11 (true,true,false) := by decide +kernel
private theorem block_0011_7 : table.node 11 (true,true,true) := by decide +kernel
private theorem block_0011 : Part table 11 1 := Table.nodes block_0011_0 block_0011_1 block_0011_2 block_0011_3 block_0011_4 block_0011_5 block_0011_6 block_0011_7 (by decide +kernel)
theorem done_11 : Part table 11 1 :=
  block_0011

end HexMesh.Cone.Wing
