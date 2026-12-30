import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0085_0 : table.node 85 (false,false,false) := by decide +kernel
private theorem block_0085_1 : table.node 85 (false,false,true) := by decide +kernel
private theorem block_0085_2 : table.node 85 (false,true,false) := by decide +kernel
private theorem block_0085_3 : table.node 85 (false,true,true) := by decide +kernel
private theorem block_0085_4 : table.node 85 (true,false,false) := by decide +kernel
private theorem block_0085_5 : table.node 85 (true,false,true) := by decide +kernel
private theorem block_0085_6 : table.node 85 (true,true,false) := by decide +kernel
private theorem block_0085_7 : table.node 85 (true,true,true) := by decide +kernel
private theorem block_0085 : Part table 85 1 := Table.nodes block_0085_0 block_0085_1 block_0085_2 block_0085_3 block_0085_4 block_0085_5 block_0085_6 block_0085_7 (by decide +kernel)
private theorem block_0086_0 : table.node 86 (false,false,false) := by decide +kernel
private theorem block_0086_1 : table.node 86 (false,false,true) := by decide +kernel
private theorem block_0086_2 : table.node 86 (false,true,false) := by decide +kernel
private theorem block_0086_3 : table.node 86 (false,true,true) := by decide +kernel
private theorem block_0086_4 : table.node 86 (true,false,false) := by decide +kernel
private theorem block_0086_5 : table.node 86 (true,false,true) := by decide +kernel
private theorem block_0086_6 : table.node 86 (true,true,false) := by decide +kernel
private theorem block_0086_7 : table.node 86 (true,true,true) := by decide +kernel
private theorem block_0086 : Part table 86 1 := Table.nodes block_0086_0 block_0086_1 block_0086_2 block_0086_3 block_0086_4 block_0086_5 block_0086_6 block_0086_7 (by decide +kernel)
private theorem block_0087_0 : table.node 87 (false,false,false) := by decide +kernel
private theorem block_0087_1 : table.node 87 (false,false,true) := by decide +kernel
private theorem block_0087_2 : table.node 87 (false,true,false) := by decide +kernel
private theorem block_0087_3 : table.node 87 (false,true,true) := by decide +kernel
private theorem block_0087_4 : table.node 87 (true,false,false) := by decide +kernel
private theorem block_0087_5 : table.node 87 (true,false,true) := by decide +kernel
private theorem block_0087_6 : table.node 87 (true,true,false) := by decide +kernel
private theorem block_0087_7 : table.node 87 (true,true,true) := by decide +kernel
private theorem block_0087 : Part table 87 1 := Table.nodes block_0087_0 block_0087_1 block_0087_2 block_0087_3 block_0087_4 block_0087_5 block_0087_6 block_0087_7 (by decide +kernel)
private theorem block_0088_0 : table.node 88 (false,false,false) := by decide +kernel
private theorem block_0088_1 : table.node 88 (false,false,true) := by decide +kernel
private theorem block_0088_2 : table.node 88 (false,true,false) := by decide +kernel
private theorem block_0088_3 : table.node 88 (false,true,true) := by decide +kernel
private theorem block_0088_4 : table.node 88 (true,false,false) := by decide +kernel
private theorem block_0088_5 : table.node 88 (true,false,true) := by decide +kernel
private theorem block_0088_6 : table.node 88 (true,true,false) := by decide +kernel
private theorem block_0088_7 : table.node 88 (true,true,true) := by decide +kernel
private theorem block_0088 : Part table 88 1 := Table.nodes block_0088_0 block_0088_1 block_0088_2 block_0088_3 block_0088_4 block_0088_5 block_0088_6 block_0088_7 (by decide +kernel)
theorem done_22 : Part table 85 4 :=
  (join (join block_0085 block_0086) (join block_0087 block_0088))

end HexMesh.Cone.PlainCore
