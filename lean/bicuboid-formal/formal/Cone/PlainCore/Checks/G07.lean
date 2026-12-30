import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0025_0 : table.node 25 (false,false,false) := by decide +kernel
private theorem block_0025_1 : table.node 25 (false,false,true) := by decide +kernel
private theorem block_0025_2 : table.node 25 (false,true,false) := by decide +kernel
private theorem block_0025_3 : table.node 25 (false,true,true) := by decide +kernel
private theorem block_0025_4 : table.node 25 (true,false,false) := by decide +kernel
private theorem block_0025_5 : table.node 25 (true,false,true) := by decide +kernel
private theorem block_0025_6 : table.node 25 (true,true,false) := by decide +kernel
private theorem block_0025_7 : table.node 25 (true,true,true) := by decide +kernel
private theorem block_0025 : Part table 25 1 := Table.nodes block_0025_0 block_0025_1 block_0025_2 block_0025_3 block_0025_4 block_0025_5 block_0025_6 block_0025_7 (by decide +kernel)
private theorem block_0026_0 : table.node 26 (false,false,false) := by decide +kernel
private theorem block_0026_1 : table.node 26 (false,false,true) := by decide +kernel
private theorem block_0026_2 : table.node 26 (false,true,false) := by decide +kernel
private theorem block_0026_3 : table.node 26 (false,true,true) := by decide +kernel
private theorem block_0026_4 : table.node 26 (true,false,false) := by decide +kernel
private theorem block_0026_5 : table.node 26 (true,false,true) := by decide +kernel
private theorem block_0026_6 : table.node 26 (true,true,false) := by decide +kernel
private theorem block_0026_7 : table.node 26 (true,true,true) := by decide +kernel
private theorem block_0026 : Part table 26 1 := Table.nodes block_0026_0 block_0026_1 block_0026_2 block_0026_3 block_0026_4 block_0026_5 block_0026_6 block_0026_7 (by decide +kernel)
private theorem block_0027_0 : table.node 27 (false,false,false) := by decide +kernel
private theorem block_0027_1 : table.node 27 (false,false,true) := by decide +kernel
private theorem block_0027_2 : table.node 27 (false,true,false) := by decide +kernel
private theorem block_0027_3 : table.node 27 (false,true,true) := by decide +kernel
private theorem block_0027_4 : table.node 27 (true,false,false) := by decide +kernel
private theorem block_0027_5 : table.node 27 (true,false,true) := by decide +kernel
private theorem block_0027_6 : table.node 27 (true,true,false) := by decide +kernel
private theorem block_0027_7 : table.node 27 (true,true,true) := by decide +kernel
private theorem block_0027 : Part table 27 1 := Table.nodes block_0027_0 block_0027_1 block_0027_2 block_0027_3 block_0027_4 block_0027_5 block_0027_6 block_0027_7 (by decide +kernel)
private theorem block_0028_0 : table.node 28 (false,false,false) := by decide +kernel
private theorem block_0028_1 : table.node 28 (false,false,true) := by decide +kernel
private theorem block_0028_2 : table.node 28 (false,true,false) := by decide +kernel
private theorem block_0028_3 : table.node 28 (false,true,true) := by decide +kernel
private theorem block_0028_4 : table.node 28 (true,false,false) := by decide +kernel
private theorem block_0028_5 : table.node 28 (true,false,true) := by decide +kernel
private theorem block_0028_6 : table.node 28 (true,true,false) := by decide +kernel
private theorem block_0028_7 : table.node 28 (true,true,true) := by decide +kernel
private theorem block_0028 : Part table 28 1 := Table.nodes block_0028_0 block_0028_1 block_0028_2 block_0028_3 block_0028_4 block_0028_5 block_0028_6 block_0028_7 (by decide +kernel)
theorem done_7 : Part table 25 4 :=
  (join (join block_0025 block_0026) (join block_0027 block_0028))

end HexMesh.Cone.PlainCore
