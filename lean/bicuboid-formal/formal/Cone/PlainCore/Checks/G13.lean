import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0049_0 : table.node 49 (false,false,false) := by decide +kernel
private theorem block_0049_1 : table.node 49 (false,false,true) := by decide +kernel
private theorem block_0049_2 : table.node 49 (false,true,false) := by decide +kernel
private theorem block_0049_3 : table.node 49 (false,true,true) := by decide +kernel
private theorem block_0049_4 : table.node 49 (true,false,false) := by decide +kernel
private theorem block_0049_5 : table.node 49 (true,false,true) := by decide +kernel
private theorem block_0049_6 : table.node 49 (true,true,false) := by decide +kernel
private theorem block_0049_7 : table.node 49 (true,true,true) := by decide +kernel
private theorem block_0049 : Part table 49 1 := Table.nodes block_0049_0 block_0049_1 block_0049_2 block_0049_3 block_0049_4 block_0049_5 block_0049_6 block_0049_7 (by decide +kernel)
private theorem block_0050_0 : table.node 50 (false,false,false) := by decide +kernel
private theorem block_0050_1 : table.node 50 (false,false,true) := by decide +kernel
private theorem block_0050_2 : table.node 50 (false,true,false) := by decide +kernel
private theorem block_0050_3 : table.node 50 (false,true,true) := by decide +kernel
private theorem block_0050_4 : table.node 50 (true,false,false) := by decide +kernel
private theorem block_0050_5 : table.node 50 (true,false,true) := by decide +kernel
private theorem block_0050_6 : table.node 50 (true,true,false) := by decide +kernel
private theorem block_0050_7 : table.node 50 (true,true,true) := by decide +kernel
private theorem block_0050 : Part table 50 1 := Table.nodes block_0050_0 block_0050_1 block_0050_2 block_0050_3 block_0050_4 block_0050_5 block_0050_6 block_0050_7 (by decide +kernel)
private theorem block_0051_0 : table.node 51 (false,false,false) := by decide +kernel
private theorem block_0051_1 : table.node 51 (false,false,true) := by decide +kernel
private theorem block_0051_2 : table.node 51 (false,true,false) := by decide +kernel
private theorem block_0051_3 : table.node 51 (false,true,true) := by decide +kernel
private theorem block_0051_4 : table.node 51 (true,false,false) := by decide +kernel
private theorem block_0051_5 : table.node 51 (true,false,true) := by decide +kernel
private theorem block_0051_6 : table.node 51 (true,true,false) := by decide +kernel
private theorem block_0051_7 : table.node 51 (true,true,true) := by decide +kernel
private theorem block_0051 : Part table 51 1 := Table.nodes block_0051_0 block_0051_1 block_0051_2 block_0051_3 block_0051_4 block_0051_5 block_0051_6 block_0051_7 (by decide +kernel)
private theorem block_0052_0 : table.node 52 (false,false,false) := by decide +kernel
private theorem block_0052_1 : table.node 52 (false,false,true) := by decide +kernel
private theorem block_0052_2 : table.node 52 (false,true,false) := by decide +kernel
private theorem block_0052_3 : table.node 52 (false,true,true) := by decide +kernel
private theorem block_0052_4 : table.node 52 (true,false,false) := by decide +kernel
private theorem block_0052_5 : table.node 52 (true,false,true) := by decide +kernel
private theorem block_0052_6 : table.node 52 (true,true,false) := by decide +kernel
private theorem block_0052_7 : table.node 52 (true,true,true) := by decide +kernel
private theorem block_0052 : Part table 52 1 := Table.nodes block_0052_0 block_0052_1 block_0052_2 block_0052_3 block_0052_4 block_0052_5 block_0052_6 block_0052_7 (by decide +kernel)
theorem done_13 : Part table 49 4 :=
  (join (join block_0049 block_0050) (join block_0051 block_0052))

end HexMesh.Cone.PlainCore
