import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0033_0 : table.node 33 (false,false,false) := by decide +kernel
private theorem block_0033_1 : table.node 33 (false,false,true) := by decide +kernel
private theorem block_0033_2 : table.node 33 (false,true,false) := by decide +kernel
private theorem block_0033_3 : table.node 33 (false,true,true) := by decide +kernel
private theorem block_0033_4 : table.node 33 (true,false,false) := by decide +kernel
private theorem block_0033_5 : table.node 33 (true,false,true) := by decide +kernel
private theorem block_0033_6 : table.node 33 (true,true,false) := by decide +kernel
private theorem block_0033_7 : table.node 33 (true,true,true) := by decide +kernel
private theorem block_0033 : Part table 33 1 := Table.nodes block_0033_0 block_0033_1 block_0033_2 block_0033_3 block_0033_4 block_0033_5 block_0033_6 block_0033_7 (by decide +kernel)
private theorem block_0034_0 : table.node 34 (false,false,false) := by decide +kernel
private theorem block_0034_1 : table.node 34 (false,false,true) := by decide +kernel
private theorem block_0034_2 : table.node 34 (false,true,false) := by decide +kernel
private theorem block_0034_3 : table.node 34 (false,true,true) := by decide +kernel
private theorem block_0034_4 : table.node 34 (true,false,false) := by decide +kernel
private theorem block_0034_5 : table.node 34 (true,false,true) := by decide +kernel
private theorem block_0034_6 : table.node 34 (true,true,false) := by decide +kernel
private theorem block_0034_7 : table.node 34 (true,true,true) := by decide +kernel
private theorem block_0034 : Part table 34 1 := Table.nodes block_0034_0 block_0034_1 block_0034_2 block_0034_3 block_0034_4 block_0034_5 block_0034_6 block_0034_7 (by decide +kernel)
private theorem block_0035_0 : table.node 35 (false,false,false) := by decide +kernel
private theorem block_0035_1 : table.node 35 (false,false,true) := by decide +kernel
private theorem block_0035_2 : table.node 35 (false,true,false) := by decide +kernel
private theorem block_0035_3 : table.node 35 (false,true,true) := by decide +kernel
private theorem block_0035_4 : table.node 35 (true,false,false) := by decide +kernel
private theorem block_0035_5 : table.node 35 (true,false,true) := by decide +kernel
private theorem block_0035_6 : table.node 35 (true,true,false) := by decide +kernel
private theorem block_0035_7 : table.node 35 (true,true,true) := by decide +kernel
private theorem block_0035 : Part table 35 1 := Table.nodes block_0035_0 block_0035_1 block_0035_2 block_0035_3 block_0035_4 block_0035_5 block_0035_6 block_0035_7 (by decide +kernel)
private theorem block_0036_0 : table.node 36 (false,false,false) := by decide +kernel
private theorem block_0036_1 : table.node 36 (false,false,true) := by decide +kernel
private theorem block_0036_2 : table.node 36 (false,true,false) := by decide +kernel
private theorem block_0036_3 : table.node 36 (false,true,true) := by decide +kernel
private theorem block_0036_4 : table.node 36 (true,false,false) := by decide +kernel
private theorem block_0036_5 : table.node 36 (true,false,true) := by decide +kernel
private theorem block_0036_6 : table.node 36 (true,true,false) := by decide +kernel
private theorem block_0036_7 : table.node 36 (true,true,true) := by decide +kernel
private theorem block_0036 : Part table 36 1 := Table.nodes block_0036_0 block_0036_1 block_0036_2 block_0036_3 block_0036_4 block_0036_5 block_0036_6 block_0036_7 (by decide +kernel)
theorem done_9 : Part table 33 4 :=
  (join (join block_0033 block_0034) (join block_0035 block_0036))

end HexMesh.Cone.PlainCore
