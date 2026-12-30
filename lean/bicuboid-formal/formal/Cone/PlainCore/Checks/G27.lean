import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0105_0 : table.node 105 (false,false,false) := by decide +kernel
private theorem block_0105_1 : table.node 105 (false,false,true) := by decide +kernel
private theorem block_0105_2 : table.node 105 (false,true,false) := by decide +kernel
private theorem block_0105_3 : table.node 105 (false,true,true) := by decide +kernel
private theorem block_0105_4 : table.node 105 (true,false,false) := by decide +kernel
private theorem block_0105_5 : table.node 105 (true,false,true) := by decide +kernel
private theorem block_0105_6 : table.node 105 (true,true,false) := by decide +kernel
private theorem block_0105_7 : table.node 105 (true,true,true) := by decide +kernel
private theorem block_0105 : Part table 105 1 := Table.nodes block_0105_0 block_0105_1 block_0105_2 block_0105_3 block_0105_4 block_0105_5 block_0105_6 block_0105_7 (by decide +kernel)
private theorem block_0106_0 : table.node 106 (false,false,false) := by decide +kernel
private theorem block_0106_1 : table.node 106 (false,false,true) := by decide +kernel
private theorem block_0106_2 : table.node 106 (false,true,false) := by decide +kernel
private theorem block_0106_3 : table.node 106 (false,true,true) := by decide +kernel
private theorem block_0106_4 : table.node 106 (true,false,false) := by decide +kernel
private theorem block_0106_5 : table.node 106 (true,false,true) := by decide +kernel
private theorem block_0106_6 : table.node 106 (true,true,false) := by decide +kernel
private theorem block_0106_7 : table.node 106 (true,true,true) := by decide +kernel
private theorem block_0106 : Part table 106 1 := Table.nodes block_0106_0 block_0106_1 block_0106_2 block_0106_3 block_0106_4 block_0106_5 block_0106_6 block_0106_7 (by decide +kernel)
private theorem block_0107_0 : table.node 107 (false,false,false) := by decide +kernel
private theorem block_0107_1 : table.node 107 (false,false,true) := by decide +kernel
private theorem block_0107_2 : table.node 107 (false,true,false) := by decide +kernel
private theorem block_0107_3 : table.node 107 (false,true,true) := by decide +kernel
private theorem block_0107_4 : table.node 107 (true,false,false) := by decide +kernel
private theorem block_0107_5 : table.node 107 (true,false,true) := by decide +kernel
private theorem block_0107_6 : table.node 107 (true,true,false) := by decide +kernel
private theorem block_0107_7 : table.node 107 (true,true,true) := by decide +kernel
private theorem block_0107 : Part table 107 1 := Table.nodes block_0107_0 block_0107_1 block_0107_2 block_0107_3 block_0107_4 block_0107_5 block_0107_6 block_0107_7 (by decide +kernel)
private theorem block_0108_0 : table.node 108 (false,false,false) := by decide +kernel
private theorem block_0108_1 : table.node 108 (false,false,true) := by decide +kernel
private theorem block_0108_2 : table.node 108 (false,true,false) := by decide +kernel
private theorem block_0108_3 : table.node 108 (false,true,true) := by decide +kernel
private theorem block_0108_4 : table.node 108 (true,false,false) := by decide +kernel
private theorem block_0108_5 : table.node 108 (true,false,true) := by decide +kernel
private theorem block_0108_6 : table.node 108 (true,true,false) := by decide +kernel
private theorem block_0108_7 : table.node 108 (true,true,true) := by decide +kernel
private theorem block_0108 : Part table 108 1 := Table.nodes block_0108_0 block_0108_1 block_0108_2 block_0108_3 block_0108_4 block_0108_5 block_0108_6 block_0108_7 (by decide +kernel)
theorem done_27 : Part table 105 4 :=
  (join (join block_0105 block_0106) (join block_0107 block_0108))

end HexMesh.Cone.PlainCore
