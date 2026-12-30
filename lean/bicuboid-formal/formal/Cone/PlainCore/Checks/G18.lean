import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0069_0 : table.node 69 (false,false,false) := by decide +kernel
private theorem block_0069_1 : table.node 69 (false,false,true) := by decide +kernel
private theorem block_0069_2 : table.node 69 (false,true,false) := by decide +kernel
private theorem block_0069_3 : table.node 69 (false,true,true) := by decide +kernel
private theorem block_0069_4 : table.node 69 (true,false,false) := by decide +kernel
private theorem block_0069_5 : table.node 69 (true,false,true) := by decide +kernel
private theorem block_0069_6 : table.node 69 (true,true,false) := by decide +kernel
private theorem block_0069_7 : table.node 69 (true,true,true) := by decide +kernel
private theorem block_0069 : Part table 69 1 := Table.nodes block_0069_0 block_0069_1 block_0069_2 block_0069_3 block_0069_4 block_0069_5 block_0069_6 block_0069_7 (by decide +kernel)
private theorem block_0070_0 : table.node 70 (false,false,false) := by decide +kernel
private theorem block_0070_1 : table.node 70 (false,false,true) := by decide +kernel
private theorem block_0070_2 : table.node 70 (false,true,false) := by decide +kernel
private theorem block_0070_3 : table.node 70 (false,true,true) := by decide +kernel
private theorem block_0070_4 : table.node 70 (true,false,false) := by decide +kernel
private theorem block_0070_5 : table.node 70 (true,false,true) := by decide +kernel
private theorem block_0070_6 : table.node 70 (true,true,false) := by decide +kernel
private theorem block_0070_7 : table.node 70 (true,true,true) := by decide +kernel
private theorem block_0070 : Part table 70 1 := Table.nodes block_0070_0 block_0070_1 block_0070_2 block_0070_3 block_0070_4 block_0070_5 block_0070_6 block_0070_7 (by decide +kernel)
private theorem block_0071_0 : table.node 71 (false,false,false) := by decide +kernel
private theorem block_0071_1 : table.node 71 (false,false,true) := by decide +kernel
private theorem block_0071_2 : table.node 71 (false,true,false) := by decide +kernel
private theorem block_0071_3 : table.node 71 (false,true,true) := by decide +kernel
private theorem block_0071_4 : table.node 71 (true,false,false) := by decide +kernel
private theorem block_0071_5 : table.node 71 (true,false,true) := by decide +kernel
private theorem block_0071_6 : table.node 71 (true,true,false) := by decide +kernel
private theorem block_0071_7 : table.node 71 (true,true,true) := by decide +kernel
private theorem block_0071 : Part table 71 1 := Table.nodes block_0071_0 block_0071_1 block_0071_2 block_0071_3 block_0071_4 block_0071_5 block_0071_6 block_0071_7 (by decide +kernel)
private theorem block_0072_0 : table.node 72 (false,false,false) := by decide +kernel
private theorem block_0072_1 : table.node 72 (false,false,true) := by decide +kernel
private theorem block_0072_2 : table.node 72 (false,true,false) := by decide +kernel
private theorem block_0072_3 : table.node 72 (false,true,true) := by decide +kernel
private theorem block_0072_4 : table.node 72 (true,false,false) := by decide +kernel
private theorem block_0072_5 : table.node 72 (true,false,true) := by decide +kernel
private theorem block_0072_6 : table.node 72 (true,true,false) := by decide +kernel
private theorem block_0072_7 : table.node 72 (true,true,true) := by decide +kernel
private theorem block_0072 : Part table 72 1 := Table.nodes block_0072_0 block_0072_1 block_0072_2 block_0072_3 block_0072_4 block_0072_5 block_0072_6 block_0072_7 (by decide +kernel)
theorem done_18 : Part table 69 4 :=
  (join (join block_0069 block_0070) (join block_0071 block_0072))

end HexMesh.Cone.PlainCore
