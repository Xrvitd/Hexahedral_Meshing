import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0029_0 : table.node 29 (false,false,false) := by decide +kernel
private theorem block_0029_1 : table.node 29 (false,false,true) := by decide +kernel
private theorem block_0029_2 : table.node 29 (false,true,false) := by decide +kernel
private theorem block_0029_3 : table.node 29 (false,true,true) := by decide +kernel
private theorem block_0029_4 : table.node 29 (true,false,false) := by decide +kernel
private theorem block_0029_5 : table.node 29 (true,false,true) := by decide +kernel
private theorem block_0029_6 : table.node 29 (true,true,false) := by decide +kernel
private theorem block_0029_7 : table.node 29 (true,true,true) := by decide +kernel
private theorem block_0029 : Part table 29 1 := Table.nodes block_0029_0 block_0029_1 block_0029_2 block_0029_3 block_0029_4 block_0029_5 block_0029_6 block_0029_7 (by decide +kernel)
private theorem block_0030_0 : table.node 30 (false,false,false) := by decide +kernel
private theorem block_0030_1 : table.node 30 (false,false,true) := by decide +kernel
private theorem block_0030_2 : table.node 30 (false,true,false) := by decide +kernel
private theorem block_0030_3 : table.node 30 (false,true,true) := by decide +kernel
private theorem block_0030_4 : table.node 30 (true,false,false) := by decide +kernel
private theorem block_0030_5 : table.node 30 (true,false,true) := by decide +kernel
private theorem block_0030_6 : table.node 30 (true,true,false) := by decide +kernel
private theorem block_0030_7 : table.node 30 (true,true,true) := by decide +kernel
private theorem block_0030 : Part table 30 1 := Table.nodes block_0030_0 block_0030_1 block_0030_2 block_0030_3 block_0030_4 block_0030_5 block_0030_6 block_0030_7 (by decide +kernel)
private theorem block_0031_0 : table.node 31 (false,false,false) := by decide +kernel
private theorem block_0031_1 : table.node 31 (false,false,true) := by decide +kernel
private theorem block_0031_2 : table.node 31 (false,true,false) := by decide +kernel
private theorem block_0031_3 : table.node 31 (false,true,true) := by decide +kernel
private theorem block_0031_4 : table.node 31 (true,false,false) := by decide +kernel
private theorem block_0031_5 : table.node 31 (true,false,true) := by decide +kernel
private theorem block_0031_6 : table.node 31 (true,true,false) := by decide +kernel
private theorem block_0031_7 : table.node 31 (true,true,true) := by decide +kernel
private theorem block_0031 : Part table 31 1 := Table.nodes block_0031_0 block_0031_1 block_0031_2 block_0031_3 block_0031_4 block_0031_5 block_0031_6 block_0031_7 (by decide +kernel)
private theorem block_0032_0 : table.node 32 (false,false,false) := by decide +kernel
private theorem block_0032_1 : table.node 32 (false,false,true) := by decide +kernel
private theorem block_0032_2 : table.node 32 (false,true,false) := by decide +kernel
private theorem block_0032_3 : table.node 32 (false,true,true) := by decide +kernel
private theorem block_0032_4 : table.node 32 (true,false,false) := by decide +kernel
private theorem block_0032_5 : table.node 32 (true,false,true) := by decide +kernel
private theorem block_0032_6 : table.node 32 (true,true,false) := by decide +kernel
private theorem block_0032_7 : table.node 32 (true,true,true) := by decide +kernel
private theorem block_0032 : Part table 32 1 := Table.nodes block_0032_0 block_0032_1 block_0032_2 block_0032_3 block_0032_4 block_0032_5 block_0032_6 block_0032_7 (by decide +kernel)
theorem done_8 : Part table 29 4 :=
  (join (join block_0029 block_0030) (join block_0031 block_0032))

end HexMesh.Cone.PlainCore
