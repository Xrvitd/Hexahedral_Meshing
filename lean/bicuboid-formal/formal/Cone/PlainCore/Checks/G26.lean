import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0101_0 : table.node 101 (false,false,false) := by decide +kernel
private theorem block_0101_1 : table.node 101 (false,false,true) := by decide +kernel
private theorem block_0101_2 : table.node 101 (false,true,false) := by decide +kernel
private theorem block_0101_3 : table.node 101 (false,true,true) := by decide +kernel
private theorem block_0101_4 : table.node 101 (true,false,false) := by decide +kernel
private theorem block_0101_5 : table.node 101 (true,false,true) := by decide +kernel
private theorem block_0101_6 : table.node 101 (true,true,false) := by decide +kernel
private theorem block_0101_7 : table.node 101 (true,true,true) := by decide +kernel
private theorem block_0101 : Part table 101 1 := Table.nodes block_0101_0 block_0101_1 block_0101_2 block_0101_3 block_0101_4 block_0101_5 block_0101_6 block_0101_7 (by decide +kernel)
private theorem block_0102_0 : table.node 102 (false,false,false) := by decide +kernel
private theorem block_0102_1 : table.node 102 (false,false,true) := by decide +kernel
private theorem block_0102_2 : table.node 102 (false,true,false) := by decide +kernel
private theorem block_0102_3 : table.node 102 (false,true,true) := by decide +kernel
private theorem block_0102_4 : table.node 102 (true,false,false) := by decide +kernel
private theorem block_0102_5 : table.node 102 (true,false,true) := by decide +kernel
private theorem block_0102_6 : table.node 102 (true,true,false) := by decide +kernel
private theorem block_0102_7 : table.node 102 (true,true,true) := by decide +kernel
private theorem block_0102 : Part table 102 1 := Table.nodes block_0102_0 block_0102_1 block_0102_2 block_0102_3 block_0102_4 block_0102_5 block_0102_6 block_0102_7 (by decide +kernel)
private theorem block_0103_0 : table.node 103 (false,false,false) := by decide +kernel
private theorem block_0103_1 : table.node 103 (false,false,true) := by decide +kernel
private theorem block_0103_2 : table.node 103 (false,true,false) := by decide +kernel
private theorem block_0103_3 : table.node 103 (false,true,true) := by decide +kernel
private theorem block_0103_4 : table.node 103 (true,false,false) := by decide +kernel
private theorem block_0103_5 : table.node 103 (true,false,true) := by decide +kernel
private theorem block_0103_6 : table.node 103 (true,true,false) := by decide +kernel
private theorem block_0103_7 : table.node 103 (true,true,true) := by decide +kernel
private theorem block_0103 : Part table 103 1 := Table.nodes block_0103_0 block_0103_1 block_0103_2 block_0103_3 block_0103_4 block_0103_5 block_0103_6 block_0103_7 (by decide +kernel)
private theorem block_0104_0 : table.node 104 (false,false,false) := by decide +kernel
private theorem block_0104_1 : table.node 104 (false,false,true) := by decide +kernel
private theorem block_0104_2 : table.node 104 (false,true,false) := by decide +kernel
private theorem block_0104_3 : table.node 104 (false,true,true) := by decide +kernel
private theorem block_0104_4 : table.node 104 (true,false,false) := by decide +kernel
private theorem block_0104_5 : table.node 104 (true,false,true) := by decide +kernel
private theorem block_0104_6 : table.node 104 (true,true,false) := by decide +kernel
private theorem block_0104_7 : table.node 104 (true,true,true) := by decide +kernel
private theorem block_0104 : Part table 104 1 := Table.nodes block_0104_0 block_0104_1 block_0104_2 block_0104_3 block_0104_4 block_0104_5 block_0104_6 block_0104_7 (by decide +kernel)
theorem done_26 : Part table 101 4 :=
  (join (join block_0101 block_0102) (join block_0103 block_0104))

end HexMesh.Cone.PlainCore
