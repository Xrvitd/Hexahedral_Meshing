import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0037_0 : table.node 37 (false,false,false) := by decide +kernel
private theorem block_0037_1 : table.node 37 (false,false,true) := by decide +kernel
private theorem block_0037_2 : table.node 37 (false,true,false) := by decide +kernel
private theorem block_0037_3 : table.node 37 (false,true,true) := by decide +kernel
private theorem block_0037_4 : table.node 37 (true,false,false) := by decide +kernel
private theorem block_0037_5 : table.node 37 (true,false,true) := by decide +kernel
private theorem block_0037_6 : table.node 37 (true,true,false) := by decide +kernel
private theorem block_0037_7 : table.node 37 (true,true,true) := by decide +kernel
private theorem block_0037 : Part table 37 1 := Table.nodes block_0037_0 block_0037_1 block_0037_2 block_0037_3 block_0037_4 block_0037_5 block_0037_6 block_0037_7 (by decide +kernel)
private theorem block_0038_0 : table.node 38 (false,false,false) := by decide +kernel
private theorem block_0038_1 : table.node 38 (false,false,true) := by decide +kernel
private theorem block_0038_2 : table.node 38 (false,true,false) := by decide +kernel
private theorem block_0038_3 : table.node 38 (false,true,true) := by decide +kernel
private theorem block_0038_4 : table.node 38 (true,false,false) := by decide +kernel
private theorem block_0038_5 : table.node 38 (true,false,true) := by decide +kernel
private theorem block_0038_6 : table.node 38 (true,true,false) := by decide +kernel
private theorem block_0038_7 : table.node 38 (true,true,true) := by decide +kernel
private theorem block_0038 : Part table 38 1 := Table.nodes block_0038_0 block_0038_1 block_0038_2 block_0038_3 block_0038_4 block_0038_5 block_0038_6 block_0038_7 (by decide +kernel)
private theorem block_0039_0 : table.node 39 (false,false,false) := by decide +kernel
private theorem block_0039_1 : table.node 39 (false,false,true) := by decide +kernel
private theorem block_0039_2 : table.node 39 (false,true,false) := by decide +kernel
private theorem block_0039_3 : table.node 39 (false,true,true) := by decide +kernel
private theorem block_0039_4 : table.node 39 (true,false,false) := by decide +kernel
private theorem block_0039_5 : table.node 39 (true,false,true) := by decide +kernel
private theorem block_0039_6 : table.node 39 (true,true,false) := by decide +kernel
private theorem block_0039_7 : table.node 39 (true,true,true) := by decide +kernel
private theorem block_0039 : Part table 39 1 := Table.nodes block_0039_0 block_0039_1 block_0039_2 block_0039_3 block_0039_4 block_0039_5 block_0039_6 block_0039_7 (by decide +kernel)
private theorem block_0040_0 : table.node 40 (false,false,false) := by decide +kernel
private theorem block_0040_1 : table.node 40 (false,false,true) := by decide +kernel
private theorem block_0040_2 : table.node 40 (false,true,false) := by decide +kernel
private theorem block_0040_3 : table.node 40 (false,true,true) := by decide +kernel
private theorem block_0040_4 : table.node 40 (true,false,false) := by decide +kernel
private theorem block_0040_5 : table.node 40 (true,false,true) := by decide +kernel
private theorem block_0040_6 : table.node 40 (true,true,false) := by decide +kernel
private theorem block_0040_7 : table.node 40 (true,true,true) := by decide +kernel
private theorem block_0040 : Part table 40 1 := Table.nodes block_0040_0 block_0040_1 block_0040_2 block_0040_3 block_0040_4 block_0040_5 block_0040_6 block_0040_7 (by decide +kernel)
theorem done_10 : Part table 37 4 :=
  (join (join block_0037 block_0038) (join block_0039 block_0040))

end HexMesh.Cone.PlainCore
