import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0109_0 : table.node 109 (false,false,false) := by decide +kernel
private theorem block_0109_1 : table.node 109 (false,false,true) := by decide +kernel
private theorem block_0109_2 : table.node 109 (false,true,false) := by decide +kernel
private theorem block_0109_3 : table.node 109 (false,true,true) := by decide +kernel
private theorem block_0109_4 : table.node 109 (true,false,false) := by decide +kernel
private theorem block_0109_5 : table.node 109 (true,false,true) := by decide +kernel
private theorem block_0109_6 : table.node 109 (true,true,false) := by decide +kernel
private theorem block_0109_7 : table.node 109 (true,true,true) := by decide +kernel
private theorem block_0109 : Part table 109 1 := Table.nodes block_0109_0 block_0109_1 block_0109_2 block_0109_3 block_0109_4 block_0109_5 block_0109_6 block_0109_7 (by decide +kernel)
private theorem block_0110_0 : table.node 110 (false,false,false) := by decide +kernel
private theorem block_0110_1 : table.node 110 (false,false,true) := by decide +kernel
private theorem block_0110_2 : table.node 110 (false,true,false) := by decide +kernel
private theorem block_0110_3 : table.node 110 (false,true,true) := by decide +kernel
private theorem block_0110_4 : table.node 110 (true,false,false) := by decide +kernel
private theorem block_0110_5 : table.node 110 (true,false,true) := by decide +kernel
private theorem block_0110_6 : table.node 110 (true,true,false) := by decide +kernel
private theorem block_0110_7 : table.node 110 (true,true,true) := by decide +kernel
private theorem block_0110 : Part table 110 1 := Table.nodes block_0110_0 block_0110_1 block_0110_2 block_0110_3 block_0110_4 block_0110_5 block_0110_6 block_0110_7 (by decide +kernel)
private theorem block_0111_0 : table.node 111 (false,false,false) := by decide +kernel
private theorem block_0111_1 : table.node 111 (false,false,true) := by decide +kernel
private theorem block_0111_2 : table.node 111 (false,true,false) := by decide +kernel
private theorem block_0111_3 : table.node 111 (false,true,true) := by decide +kernel
private theorem block_0111_4 : table.node 111 (true,false,false) := by decide +kernel
private theorem block_0111_5 : table.node 111 (true,false,true) := by decide +kernel
private theorem block_0111_6 : table.node 111 (true,true,false) := by decide +kernel
private theorem block_0111_7 : table.node 111 (true,true,true) := by decide +kernel
private theorem block_0111 : Part table 111 1 := Table.nodes block_0111_0 block_0111_1 block_0111_2 block_0111_3 block_0111_4 block_0111_5 block_0111_6 block_0111_7 (by decide +kernel)
private theorem block_0112_0 : table.node 112 (false,false,false) := by decide +kernel
private theorem block_0112_1 : table.node 112 (false,false,true) := by decide +kernel
private theorem block_0112_2 : table.node 112 (false,true,false) := by decide +kernel
private theorem block_0112_3 : table.node 112 (false,true,true) := by decide +kernel
private theorem block_0112_4 : table.node 112 (true,false,false) := by decide +kernel
private theorem block_0112_5 : table.node 112 (true,false,true) := by decide +kernel
private theorem block_0112_6 : table.node 112 (true,true,false) := by decide +kernel
private theorem block_0112_7 : table.node 112 (true,true,true) := by decide +kernel
private theorem block_0112 : Part table 112 1 := Table.nodes block_0112_0 block_0112_1 block_0112_2 block_0112_3 block_0112_4 block_0112_5 block_0112_6 block_0112_7 (by decide +kernel)
theorem done_28 : Part table 109 4 :=
  (join (join block_0109 block_0110) (join block_0111 block_0112))

end HexMesh.Cone.PlainCore
