import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0097_0 : table.node 97 (false,false,false) := by decide +kernel
private theorem block_0097_1 : table.node 97 (false,false,true) := by decide +kernel
private theorem block_0097_2 : table.node 97 (false,true,false) := by decide +kernel
private theorem block_0097_3 : table.node 97 (false,true,true) := by decide +kernel
private theorem block_0097_4 : table.node 97 (true,false,false) := by decide +kernel
private theorem block_0097_5 : table.node 97 (true,false,true) := by decide +kernel
private theorem block_0097_6 : table.node 97 (true,true,false) := by decide +kernel
private theorem block_0097_7 : table.node 97 (true,true,true) := by decide +kernel
private theorem block_0097 : Part table 97 1 := Table.nodes block_0097_0 block_0097_1 block_0097_2 block_0097_3 block_0097_4 block_0097_5 block_0097_6 block_0097_7 (by decide +kernel)
private theorem block_0098_0 : table.node 98 (false,false,false) := by decide +kernel
private theorem block_0098_1 : table.node 98 (false,false,true) := by decide +kernel
private theorem block_0098_2 : table.node 98 (false,true,false) := by decide +kernel
private theorem block_0098_3 : table.node 98 (false,true,true) := by decide +kernel
private theorem block_0098_4 : table.node 98 (true,false,false) := by decide +kernel
private theorem block_0098_5 : table.node 98 (true,false,true) := by decide +kernel
private theorem block_0098_6 : table.node 98 (true,true,false) := by decide +kernel
private theorem block_0098_7 : table.node 98 (true,true,true) := by decide +kernel
private theorem block_0098 : Part table 98 1 := Table.nodes block_0098_0 block_0098_1 block_0098_2 block_0098_3 block_0098_4 block_0098_5 block_0098_6 block_0098_7 (by decide +kernel)
private theorem block_0099_0 : table.node 99 (false,false,false) := by decide +kernel
private theorem block_0099_1 : table.node 99 (false,false,true) := by decide +kernel
private theorem block_0099_2 : table.node 99 (false,true,false) := by decide +kernel
private theorem block_0099_3 : table.node 99 (false,true,true) := by decide +kernel
private theorem block_0099_4 : table.node 99 (true,false,false) := by decide +kernel
private theorem block_0099_5 : table.node 99 (true,false,true) := by decide +kernel
private theorem block_0099_6 : table.node 99 (true,true,false) := by decide +kernel
private theorem block_0099_7 : table.node 99 (true,true,true) := by decide +kernel
private theorem block_0099 : Part table 99 1 := Table.nodes block_0099_0 block_0099_1 block_0099_2 block_0099_3 block_0099_4 block_0099_5 block_0099_6 block_0099_7 (by decide +kernel)
private theorem block_0100_0 : table.node 100 (false,false,false) := by decide +kernel
private theorem block_0100_1 : table.node 100 (false,false,true) := by decide +kernel
private theorem block_0100_2 : table.node 100 (false,true,false) := by decide +kernel
private theorem block_0100_3 : table.node 100 (false,true,true) := by decide +kernel
private theorem block_0100_4 : table.node 100 (true,false,false) := by decide +kernel
private theorem block_0100_5 : table.node 100 (true,false,true) := by decide +kernel
private theorem block_0100_6 : table.node 100 (true,true,false) := by decide +kernel
private theorem block_0100_7 : table.node 100 (true,true,true) := by decide +kernel
private theorem block_0100 : Part table 100 1 := Table.nodes block_0100_0 block_0100_1 block_0100_2 block_0100_3 block_0100_4 block_0100_5 block_0100_6 block_0100_7 (by decide +kernel)
theorem done_25 : Part table 97 4 :=
  (join (join block_0097 block_0098) (join block_0099 block_0100))

end HexMesh.Cone.PlainCore
