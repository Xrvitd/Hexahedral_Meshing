import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0041_0 : table.node 41 (false,false,false) := by decide +kernel
private theorem block_0041_1 : table.node 41 (false,false,true) := by decide +kernel
private theorem block_0041_2 : table.node 41 (false,true,false) := by decide +kernel
private theorem block_0041_3 : table.node 41 (false,true,true) := by decide +kernel
private theorem block_0041_4 : table.node 41 (true,false,false) := by decide +kernel
private theorem block_0041_5 : table.node 41 (true,false,true) := by decide +kernel
private theorem block_0041_6 : table.node 41 (true,true,false) := by decide +kernel
private theorem block_0041_7 : table.node 41 (true,true,true) := by decide +kernel
private theorem block_0041 : Part table 41 1 := Table.nodes block_0041_0 block_0041_1 block_0041_2 block_0041_3 block_0041_4 block_0041_5 block_0041_6 block_0041_7 (by decide +kernel)
private theorem block_0042_0 : table.node 42 (false,false,false) := by decide +kernel
private theorem block_0042_1 : table.node 42 (false,false,true) := by decide +kernel
private theorem block_0042_2 : table.node 42 (false,true,false) := by decide +kernel
private theorem block_0042_3 : table.node 42 (false,true,true) := by decide +kernel
private theorem block_0042_4 : table.node 42 (true,false,false) := by decide +kernel
private theorem block_0042_5 : table.node 42 (true,false,true) := by decide +kernel
private theorem block_0042_6 : table.node 42 (true,true,false) := by decide +kernel
private theorem block_0042_7 : table.node 42 (true,true,true) := by decide +kernel
private theorem block_0042 : Part table 42 1 := Table.nodes block_0042_0 block_0042_1 block_0042_2 block_0042_3 block_0042_4 block_0042_5 block_0042_6 block_0042_7 (by decide +kernel)
private theorem block_0043_0 : table.node 43 (false,false,false) := by decide +kernel
private theorem block_0043_1 : table.node 43 (false,false,true) := by decide +kernel
private theorem block_0043_2 : table.node 43 (false,true,false) := by decide +kernel
private theorem block_0043_3 : table.node 43 (false,true,true) := by decide +kernel
private theorem block_0043_4 : table.node 43 (true,false,false) := by decide +kernel
private theorem block_0043_5 : table.node 43 (true,false,true) := by decide +kernel
private theorem block_0043_6 : table.node 43 (true,true,false) := by decide +kernel
private theorem block_0043_7 : table.node 43 (true,true,true) := by decide +kernel
private theorem block_0043 : Part table 43 1 := Table.nodes block_0043_0 block_0043_1 block_0043_2 block_0043_3 block_0043_4 block_0043_5 block_0043_6 block_0043_7 (by decide +kernel)
private theorem block_0044_0 : table.node 44 (false,false,false) := by decide +kernel
private theorem block_0044_1 : table.node 44 (false,false,true) := by decide +kernel
private theorem block_0044_2 : table.node 44 (false,true,false) := by decide +kernel
private theorem block_0044_3 : table.node 44 (false,true,true) := by decide +kernel
private theorem block_0044_4 : table.node 44 (true,false,false) := by decide +kernel
private theorem block_0044_5 : table.node 44 (true,false,true) := by decide +kernel
private theorem block_0044_6 : table.node 44 (true,true,false) := by decide +kernel
private theorem block_0044_7 : table.node 44 (true,true,true) := by decide +kernel
private theorem block_0044 : Part table 44 1 := Table.nodes block_0044_0 block_0044_1 block_0044_2 block_0044_3 block_0044_4 block_0044_5 block_0044_6 block_0044_7 (by decide +kernel)
theorem done_11 : Part table 41 4 :=
  (join (join block_0041 block_0042) (join block_0043 block_0044))

end HexMesh.Cone.PlainCore
