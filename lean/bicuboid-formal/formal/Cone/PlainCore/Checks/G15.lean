import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0057_0 : table.node 57 (false,false,false) := by decide +kernel
private theorem block_0057_1 : table.node 57 (false,false,true) := by decide +kernel
private theorem block_0057_2 : table.node 57 (false,true,false) := by decide +kernel
private theorem block_0057_3 : table.node 57 (false,true,true) := by decide +kernel
private theorem block_0057_4 : table.node 57 (true,false,false) := by decide +kernel
private theorem block_0057_5 : table.node 57 (true,false,true) := by decide +kernel
private theorem block_0057_6 : table.node 57 (true,true,false) := by decide +kernel
private theorem block_0057_7 : table.node 57 (true,true,true) := by decide +kernel
private theorem block_0057 : Part table 57 1 := Table.nodes block_0057_0 block_0057_1 block_0057_2 block_0057_3 block_0057_4 block_0057_5 block_0057_6 block_0057_7 (by decide +kernel)
private theorem block_0058_0 : table.node 58 (false,false,false) := by decide +kernel
private theorem block_0058_1 : table.node 58 (false,false,true) := by decide +kernel
private theorem block_0058_2 : table.node 58 (false,true,false) := by decide +kernel
private theorem block_0058_3 : table.node 58 (false,true,true) := by decide +kernel
private theorem block_0058_4 : table.node 58 (true,false,false) := by decide +kernel
private theorem block_0058_5 : table.node 58 (true,false,true) := by decide +kernel
private theorem block_0058_6 : table.node 58 (true,true,false) := by decide +kernel
private theorem block_0058_7 : table.node 58 (true,true,true) := by decide +kernel
private theorem block_0058 : Part table 58 1 := Table.nodes block_0058_0 block_0058_1 block_0058_2 block_0058_3 block_0058_4 block_0058_5 block_0058_6 block_0058_7 (by decide +kernel)
private theorem block_0059_0 : table.node 59 (false,false,false) := by decide +kernel
private theorem block_0059_1 : table.node 59 (false,false,true) := by decide +kernel
private theorem block_0059_2 : table.node 59 (false,true,false) := by decide +kernel
private theorem block_0059_3 : table.node 59 (false,true,true) := by decide +kernel
private theorem block_0059_4 : table.node 59 (true,false,false) := by decide +kernel
private theorem block_0059_5 : table.node 59 (true,false,true) := by decide +kernel
private theorem block_0059_6 : table.node 59 (true,true,false) := by decide +kernel
private theorem block_0059_7 : table.node 59 (true,true,true) := by decide +kernel
private theorem block_0059 : Part table 59 1 := Table.nodes block_0059_0 block_0059_1 block_0059_2 block_0059_3 block_0059_4 block_0059_5 block_0059_6 block_0059_7 (by decide +kernel)
private theorem block_0060_0 : table.node 60 (false,false,false) := by decide +kernel
private theorem block_0060_1 : table.node 60 (false,false,true) := by decide +kernel
private theorem block_0060_2 : table.node 60 (false,true,false) := by decide +kernel
private theorem block_0060_3 : table.node 60 (false,true,true) := by decide +kernel
private theorem block_0060_4 : table.node 60 (true,false,false) := by decide +kernel
private theorem block_0060_5 : table.node 60 (true,false,true) := by decide +kernel
private theorem block_0060_6 : table.node 60 (true,true,false) := by decide +kernel
private theorem block_0060_7 : table.node 60 (true,true,true) := by decide +kernel
private theorem block_0060 : Part table 60 1 := Table.nodes block_0060_0 block_0060_1 block_0060_2 block_0060_3 block_0060_4 block_0060_5 block_0060_6 block_0060_7 (by decide +kernel)
theorem done_15 : Part table 57 4 :=
  (join (join block_0057 block_0058) (join block_0059 block_0060))

end HexMesh.Cone.PlainCore
