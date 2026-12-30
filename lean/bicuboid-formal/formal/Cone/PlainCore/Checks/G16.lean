import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0061_0 : table.node 61 (false,false,false) := by decide +kernel
private theorem block_0061_1 : table.node 61 (false,false,true) := by decide +kernel
private theorem block_0061_2 : table.node 61 (false,true,false) := by decide +kernel
private theorem block_0061_3 : table.node 61 (false,true,true) := by decide +kernel
private theorem block_0061_4 : table.node 61 (true,false,false) := by decide +kernel
private theorem block_0061_5 : table.node 61 (true,false,true) := by decide +kernel
private theorem block_0061_6 : table.node 61 (true,true,false) := by decide +kernel
private theorem block_0061_7 : table.node 61 (true,true,true) := by decide +kernel
private theorem block_0061 : Part table 61 1 := Table.nodes block_0061_0 block_0061_1 block_0061_2 block_0061_3 block_0061_4 block_0061_5 block_0061_6 block_0061_7 (by decide +kernel)
private theorem block_0062_0 : table.node 62 (false,false,false) := by decide +kernel
private theorem block_0062_1 : table.node 62 (false,false,true) := by decide +kernel
private theorem block_0062_2 : table.node 62 (false,true,false) := by decide +kernel
private theorem block_0062_3 : table.node 62 (false,true,true) := by decide +kernel
private theorem block_0062_4 : table.node 62 (true,false,false) := by decide +kernel
private theorem block_0062_5 : table.node 62 (true,false,true) := by decide +kernel
private theorem block_0062_6 : table.node 62 (true,true,false) := by decide +kernel
private theorem block_0062_7 : table.node 62 (true,true,true) := by decide +kernel
private theorem block_0062 : Part table 62 1 := Table.nodes block_0062_0 block_0062_1 block_0062_2 block_0062_3 block_0062_4 block_0062_5 block_0062_6 block_0062_7 (by decide +kernel)
private theorem block_0063_0 : table.node 63 (false,false,false) := by decide +kernel
private theorem block_0063_1 : table.node 63 (false,false,true) := by decide +kernel
private theorem block_0063_2 : table.node 63 (false,true,false) := by decide +kernel
private theorem block_0063_3 : table.node 63 (false,true,true) := by decide +kernel
private theorem block_0063_4 : table.node 63 (true,false,false) := by decide +kernel
private theorem block_0063_5 : table.node 63 (true,false,true) := by decide +kernel
private theorem block_0063_6 : table.node 63 (true,true,false) := by decide +kernel
private theorem block_0063_7 : table.node 63 (true,true,true) := by decide +kernel
private theorem block_0063 : Part table 63 1 := Table.nodes block_0063_0 block_0063_1 block_0063_2 block_0063_3 block_0063_4 block_0063_5 block_0063_6 block_0063_7 (by decide +kernel)
private theorem block_0064_0 : table.node 64 (false,false,false) := by decide +kernel
private theorem block_0064_1 : table.node 64 (false,false,true) := by decide +kernel
private theorem block_0064_2 : table.node 64 (false,true,false) := by decide +kernel
private theorem block_0064_3 : table.node 64 (false,true,true) := by decide +kernel
private theorem block_0064_4 : table.node 64 (true,false,false) := by decide +kernel
private theorem block_0064_5 : table.node 64 (true,false,true) := by decide +kernel
private theorem block_0064_6 : table.node 64 (true,true,false) := by decide +kernel
private theorem block_0064_7 : table.node 64 (true,true,true) := by decide +kernel
private theorem block_0064 : Part table 64 1 := Table.nodes block_0064_0 block_0064_1 block_0064_2 block_0064_3 block_0064_4 block_0064_5 block_0064_6 block_0064_7 (by decide +kernel)
theorem done_16 : Part table 61 4 :=
  (join (join block_0061 block_0062) (join block_0063 block_0064))

end HexMesh.Cone.PlainCore
