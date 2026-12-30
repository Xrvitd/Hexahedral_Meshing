import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0073_0 : table.node 73 (false,false,false) := by decide +kernel
private theorem block_0073_1 : table.node 73 (false,false,true) := by decide +kernel
private theorem block_0073_2 : table.node 73 (false,true,false) := by decide +kernel
private theorem block_0073_3 : table.node 73 (false,true,true) := by decide +kernel
private theorem block_0073_4 : table.node 73 (true,false,false) := by decide +kernel
private theorem block_0073_5 : table.node 73 (true,false,true) := by decide +kernel
private theorem block_0073_6 : table.node 73 (true,true,false) := by decide +kernel
private theorem block_0073_7 : table.node 73 (true,true,true) := by decide +kernel
private theorem block_0073 : Part table 73 1 := Table.nodes block_0073_0 block_0073_1 block_0073_2 block_0073_3 block_0073_4 block_0073_5 block_0073_6 block_0073_7 (by decide +kernel)
private theorem block_0074_0 : table.node 74 (false,false,false) := by decide +kernel
private theorem block_0074_1 : table.node 74 (false,false,true) := by decide +kernel
private theorem block_0074_2 : table.node 74 (false,true,false) := by decide +kernel
private theorem block_0074_3 : table.node 74 (false,true,true) := by decide +kernel
private theorem block_0074_4 : table.node 74 (true,false,false) := by decide +kernel
private theorem block_0074_5 : table.node 74 (true,false,true) := by decide +kernel
private theorem block_0074_6 : table.node 74 (true,true,false) := by decide +kernel
private theorem block_0074_7 : table.node 74 (true,true,true) := by decide +kernel
private theorem block_0074 : Part table 74 1 := Table.nodes block_0074_0 block_0074_1 block_0074_2 block_0074_3 block_0074_4 block_0074_5 block_0074_6 block_0074_7 (by decide +kernel)
private theorem block_0075_0 : table.node 75 (false,false,false) := by decide +kernel
private theorem block_0075_1 : table.node 75 (false,false,true) := by decide +kernel
private theorem block_0075_2 : table.node 75 (false,true,false) := by decide +kernel
private theorem block_0075_3 : table.node 75 (false,true,true) := by decide +kernel
private theorem block_0075_4 : table.node 75 (true,false,false) := by decide +kernel
private theorem block_0075_5 : table.node 75 (true,false,true) := by decide +kernel
private theorem block_0075_6 : table.node 75 (true,true,false) := by decide +kernel
private theorem block_0075_7 : table.node 75 (true,true,true) := by decide +kernel
private theorem block_0075 : Part table 75 1 := Table.nodes block_0075_0 block_0075_1 block_0075_2 block_0075_3 block_0075_4 block_0075_5 block_0075_6 block_0075_7 (by decide +kernel)
private theorem block_0076_0 : table.node 76 (false,false,false) := by decide +kernel
private theorem block_0076_1 : table.node 76 (false,false,true) := by decide +kernel
private theorem block_0076_2 : table.node 76 (false,true,false) := by decide +kernel
private theorem block_0076_3 : table.node 76 (false,true,true) := by decide +kernel
private theorem block_0076_4 : table.node 76 (true,false,false) := by decide +kernel
private theorem block_0076_5 : table.node 76 (true,false,true) := by decide +kernel
private theorem block_0076_6 : table.node 76 (true,true,false) := by decide +kernel
private theorem block_0076_7 : table.node 76 (true,true,true) := by decide +kernel
private theorem block_0076 : Part table 76 1 := Table.nodes block_0076_0 block_0076_1 block_0076_2 block_0076_3 block_0076_4 block_0076_5 block_0076_6 block_0076_7 (by decide +kernel)
theorem done_19 : Part table 73 4 :=
  (join (join block_0073 block_0074) (join block_0075 block_0076))

end HexMesh.Cone.PlainCore
