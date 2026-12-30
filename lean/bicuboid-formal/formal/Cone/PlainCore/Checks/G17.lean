import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0065_0 : table.node 65 (false,false,false) := by decide +kernel
private theorem block_0065_1 : table.node 65 (false,false,true) := by decide +kernel
private theorem block_0065_2 : table.node 65 (false,true,false) := by decide +kernel
private theorem block_0065_3 : table.node 65 (false,true,true) := by decide +kernel
private theorem block_0065_4 : table.node 65 (true,false,false) := by decide +kernel
private theorem block_0065_5 : table.node 65 (true,false,true) := by decide +kernel
private theorem block_0065_6 : table.node 65 (true,true,false) := by decide +kernel
private theorem block_0065_7 : table.node 65 (true,true,true) := by decide +kernel
private theorem block_0065 : Part table 65 1 := Table.nodes block_0065_0 block_0065_1 block_0065_2 block_0065_3 block_0065_4 block_0065_5 block_0065_6 block_0065_7 (by decide +kernel)
private theorem block_0066_0 : table.node 66 (false,false,false) := by decide +kernel
private theorem block_0066_1 : table.node 66 (false,false,true) := by decide +kernel
private theorem block_0066_2 : table.node 66 (false,true,false) := by decide +kernel
private theorem block_0066_3 : table.node 66 (false,true,true) := by decide +kernel
private theorem block_0066_4 : table.node 66 (true,false,false) := by decide +kernel
private theorem block_0066_5 : table.node 66 (true,false,true) := by decide +kernel
private theorem block_0066_6 : table.node 66 (true,true,false) := by decide +kernel
private theorem block_0066_7 : table.node 66 (true,true,true) := by decide +kernel
private theorem block_0066 : Part table 66 1 := Table.nodes block_0066_0 block_0066_1 block_0066_2 block_0066_3 block_0066_4 block_0066_5 block_0066_6 block_0066_7 (by decide +kernel)
private theorem block_0067_0 : table.node 67 (false,false,false) := by decide +kernel
private theorem block_0067_1 : table.node 67 (false,false,true) := by decide +kernel
private theorem block_0067_2 : table.node 67 (false,true,false) := by decide +kernel
private theorem block_0067_3 : table.node 67 (false,true,true) := by decide +kernel
private theorem block_0067_4 : table.node 67 (true,false,false) := by decide +kernel
private theorem block_0067_5 : table.node 67 (true,false,true) := by decide +kernel
private theorem block_0067_6 : table.node 67 (true,true,false) := by decide +kernel
private theorem block_0067_7 : table.node 67 (true,true,true) := by decide +kernel
private theorem block_0067 : Part table 67 1 := Table.nodes block_0067_0 block_0067_1 block_0067_2 block_0067_3 block_0067_4 block_0067_5 block_0067_6 block_0067_7 (by decide +kernel)
private theorem block_0068_0 : table.node 68 (false,false,false) := by decide +kernel
private theorem block_0068_1 : table.node 68 (false,false,true) := by decide +kernel
private theorem block_0068_2 : table.node 68 (false,true,false) := by decide +kernel
private theorem block_0068_3 : table.node 68 (false,true,true) := by decide +kernel
private theorem block_0068_4 : table.node 68 (true,false,false) := by decide +kernel
private theorem block_0068_5 : table.node 68 (true,false,true) := by decide +kernel
private theorem block_0068_6 : table.node 68 (true,true,false) := by decide +kernel
private theorem block_0068_7 : table.node 68 (true,true,true) := by decide +kernel
private theorem block_0068 : Part table 68 1 := Table.nodes block_0068_0 block_0068_1 block_0068_2 block_0068_3 block_0068_4 block_0068_5 block_0068_6 block_0068_7 (by decide +kernel)
theorem done_17 : Part table 65 4 :=
  (join (join block_0065 block_0066) (join block_0067 block_0068))

end HexMesh.Cone.PlainCore
