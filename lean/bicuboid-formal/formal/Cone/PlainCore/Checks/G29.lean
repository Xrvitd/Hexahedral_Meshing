import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0113_0 : table.node 113 (false,false,false) := by decide +kernel
private theorem block_0113_1 : table.node 113 (false,false,true) := by decide +kernel
private theorem block_0113_2 : table.node 113 (false,true,false) := by decide +kernel
private theorem block_0113_3 : table.node 113 (false,true,true) := by decide +kernel
private theorem block_0113_4 : table.node 113 (true,false,false) := by decide +kernel
private theorem block_0113_5 : table.node 113 (true,false,true) := by decide +kernel
private theorem block_0113_6 : table.node 113 (true,true,false) := by decide +kernel
private theorem block_0113_7 : table.node 113 (true,true,true) := by decide +kernel
private theorem block_0113 : Part table 113 1 := Table.nodes block_0113_0 block_0113_1 block_0113_2 block_0113_3 block_0113_4 block_0113_5 block_0113_6 block_0113_7 (by decide +kernel)
private theorem block_0114_0 : table.node 114 (false,false,false) := by decide +kernel
private theorem block_0114_1 : table.node 114 (false,false,true) := by decide +kernel
private theorem block_0114_2 : table.node 114 (false,true,false) := by decide +kernel
private theorem block_0114_3 : table.node 114 (false,true,true) := by decide +kernel
private theorem block_0114_4 : table.node 114 (true,false,false) := by decide +kernel
private theorem block_0114_5 : table.node 114 (true,false,true) := by decide +kernel
private theorem block_0114_6 : table.node 114 (true,true,false) := by decide +kernel
private theorem block_0114_7 : table.node 114 (true,true,true) := by decide +kernel
private theorem block_0114 : Part table 114 1 := Table.nodes block_0114_0 block_0114_1 block_0114_2 block_0114_3 block_0114_4 block_0114_5 block_0114_6 block_0114_7 (by decide +kernel)
private theorem block_0115_0 : table.node 115 (false,false,false) := by decide +kernel
private theorem block_0115_1 : table.node 115 (false,false,true) := by decide +kernel
private theorem block_0115_2 : table.node 115 (false,true,false) := by decide +kernel
private theorem block_0115_3 : table.node 115 (false,true,true) := by decide +kernel
private theorem block_0115_4 : table.node 115 (true,false,false) := by decide +kernel
private theorem block_0115_5 : table.node 115 (true,false,true) := by decide +kernel
private theorem block_0115_6 : table.node 115 (true,true,false) := by decide +kernel
private theorem block_0115_7 : table.node 115 (true,true,true) := by decide +kernel
private theorem block_0115 : Part table 115 1 := Table.nodes block_0115_0 block_0115_1 block_0115_2 block_0115_3 block_0115_4 block_0115_5 block_0115_6 block_0115_7 (by decide +kernel)
private theorem block_0116_0 : table.node 116 (false,false,false) := by decide +kernel
private theorem block_0116_1 : table.node 116 (false,false,true) := by decide +kernel
private theorem block_0116_2 : table.node 116 (false,true,false) := by decide +kernel
private theorem block_0116_3 : table.node 116 (false,true,true) := by decide +kernel
private theorem block_0116_4 : table.node 116 (true,false,false) := by decide +kernel
private theorem block_0116_5 : table.node 116 (true,false,true) := by decide +kernel
private theorem block_0116_6 : table.node 116 (true,true,false) := by decide +kernel
private theorem block_0116_7 : table.node 116 (true,true,true) := by decide +kernel
private theorem block_0116 : Part table 116 1 := Table.nodes block_0116_0 block_0116_1 block_0116_2 block_0116_3 block_0116_4 block_0116_5 block_0116_6 block_0116_7 (by decide +kernel)
theorem done_29 : Part table 113 4 :=
  (join (join block_0113 block_0114) (join block_0115 block_0116))

end HexMesh.Cone.PlainCore
