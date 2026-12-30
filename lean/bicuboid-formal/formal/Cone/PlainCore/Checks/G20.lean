import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0077_0 : table.node 77 (false,false,false) := by decide +kernel
private theorem block_0077_1 : table.node 77 (false,false,true) := by decide +kernel
private theorem block_0077_2 : table.node 77 (false,true,false) := by decide +kernel
private theorem block_0077_3 : table.node 77 (false,true,true) := by decide +kernel
private theorem block_0077_4 : table.node 77 (true,false,false) := by decide +kernel
private theorem block_0077_5 : table.node 77 (true,false,true) := by decide +kernel
private theorem block_0077_6 : table.node 77 (true,true,false) := by decide +kernel
private theorem block_0077_7 : table.node 77 (true,true,true) := by decide +kernel
private theorem block_0077 : Part table 77 1 := Table.nodes block_0077_0 block_0077_1 block_0077_2 block_0077_3 block_0077_4 block_0077_5 block_0077_6 block_0077_7 (by decide +kernel)
private theorem block_0078_0 : table.node 78 (false,false,false) := by decide +kernel
private theorem block_0078_1 : table.node 78 (false,false,true) := by decide +kernel
private theorem block_0078_2 : table.node 78 (false,true,false) := by decide +kernel
private theorem block_0078_3 : table.node 78 (false,true,true) := by decide +kernel
private theorem block_0078_4 : table.node 78 (true,false,false) := by decide +kernel
private theorem block_0078_5 : table.node 78 (true,false,true) := by decide +kernel
private theorem block_0078_6 : table.node 78 (true,true,false) := by decide +kernel
private theorem block_0078_7 : table.node 78 (true,true,true) := by decide +kernel
private theorem block_0078 : Part table 78 1 := Table.nodes block_0078_0 block_0078_1 block_0078_2 block_0078_3 block_0078_4 block_0078_5 block_0078_6 block_0078_7 (by decide +kernel)
private theorem block_0079_0 : table.node 79 (false,false,false) := by decide +kernel
private theorem block_0079_1 : table.node 79 (false,false,true) := by decide +kernel
private theorem block_0079_2 : table.node 79 (false,true,false) := by decide +kernel
private theorem block_0079_3 : table.node 79 (false,true,true) := by decide +kernel
private theorem block_0079_4 : table.node 79 (true,false,false) := by decide +kernel
private theorem block_0079_5 : table.node 79 (true,false,true) := by decide +kernel
private theorem block_0079_6 : table.node 79 (true,true,false) := by decide +kernel
private theorem block_0079_7 : table.node 79 (true,true,true) := by decide +kernel
private theorem block_0079 : Part table 79 1 := Table.nodes block_0079_0 block_0079_1 block_0079_2 block_0079_3 block_0079_4 block_0079_5 block_0079_6 block_0079_7 (by decide +kernel)
private theorem block_0080_0 : table.node 80 (false,false,false) := by decide +kernel
private theorem block_0080_1 : table.node 80 (false,false,true) := by decide +kernel
private theorem block_0080_2 : table.node 80 (false,true,false) := by decide +kernel
private theorem block_0080_3 : table.node 80 (false,true,true) := by decide +kernel
private theorem block_0080_4 : table.node 80 (true,false,false) := by decide +kernel
private theorem block_0080_5 : table.node 80 (true,false,true) := by decide +kernel
private theorem block_0080_6 : table.node 80 (true,true,false) := by decide +kernel
private theorem block_0080_7 : table.node 80 (true,true,true) := by decide +kernel
private theorem block_0080 : Part table 80 1 := Table.nodes block_0080_0 block_0080_1 block_0080_2 block_0080_3 block_0080_4 block_0080_5 block_0080_6 block_0080_7 (by decide +kernel)
theorem done_20 : Part table 77 4 :=
  (join (join block_0077 block_0078) (join block_0079 block_0080))

end HexMesh.Cone.PlainCore
