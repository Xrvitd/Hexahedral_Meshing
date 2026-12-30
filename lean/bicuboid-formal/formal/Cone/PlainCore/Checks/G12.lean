import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0045_0 : table.node 45 (false,false,false) := by decide +kernel
private theorem block_0045_1 : table.node 45 (false,false,true) := by decide +kernel
private theorem block_0045_2 : table.node 45 (false,true,false) := by decide +kernel
private theorem block_0045_3 : table.node 45 (false,true,true) := by decide +kernel
private theorem block_0045_4 : table.node 45 (true,false,false) := by decide +kernel
private theorem block_0045_5 : table.node 45 (true,false,true) := by decide +kernel
private theorem block_0045_6 : table.node 45 (true,true,false) := by decide +kernel
private theorem block_0045_7 : table.node 45 (true,true,true) := by decide +kernel
private theorem block_0045 : Part table 45 1 := Table.nodes block_0045_0 block_0045_1 block_0045_2 block_0045_3 block_0045_4 block_0045_5 block_0045_6 block_0045_7 (by decide +kernel)
private theorem block_0046_0 : table.node 46 (false,false,false) := by decide +kernel
private theorem block_0046_1 : table.node 46 (false,false,true) := by decide +kernel
private theorem block_0046_2 : table.node 46 (false,true,false) := by decide +kernel
private theorem block_0046_3 : table.node 46 (false,true,true) := by decide +kernel
private theorem block_0046_4 : table.node 46 (true,false,false) := by decide +kernel
private theorem block_0046_5 : table.node 46 (true,false,true) := by decide +kernel
private theorem block_0046_6 : table.node 46 (true,true,false) := by decide +kernel
private theorem block_0046_7 : table.node 46 (true,true,true) := by decide +kernel
private theorem block_0046 : Part table 46 1 := Table.nodes block_0046_0 block_0046_1 block_0046_2 block_0046_3 block_0046_4 block_0046_5 block_0046_6 block_0046_7 (by decide +kernel)
private theorem block_0047_0 : table.node 47 (false,false,false) := by decide +kernel
private theorem block_0047_1 : table.node 47 (false,false,true) := by decide +kernel
private theorem block_0047_2 : table.node 47 (false,true,false) := by decide +kernel
private theorem block_0047_3 : table.node 47 (false,true,true) := by decide +kernel
private theorem block_0047_4 : table.node 47 (true,false,false) := by decide +kernel
private theorem block_0047_5 : table.node 47 (true,false,true) := by decide +kernel
private theorem block_0047_6 : table.node 47 (true,true,false) := by decide +kernel
private theorem block_0047_7 : table.node 47 (true,true,true) := by decide +kernel
private theorem block_0047 : Part table 47 1 := Table.nodes block_0047_0 block_0047_1 block_0047_2 block_0047_3 block_0047_4 block_0047_5 block_0047_6 block_0047_7 (by decide +kernel)
private theorem block_0048_0 : table.node 48 (false,false,false) := by decide +kernel
private theorem block_0048_1 : table.node 48 (false,false,true) := by decide +kernel
private theorem block_0048_2 : table.node 48 (false,true,false) := by decide +kernel
private theorem block_0048_3 : table.node 48 (false,true,true) := by decide +kernel
private theorem block_0048_4 : table.node 48 (true,false,false) := by decide +kernel
private theorem block_0048_5 : table.node 48 (true,false,true) := by decide +kernel
private theorem block_0048_6 : table.node 48 (true,true,false) := by decide +kernel
private theorem block_0048_7 : table.node 48 (true,true,true) := by decide +kernel
private theorem block_0048 : Part table 48 1 := Table.nodes block_0048_0 block_0048_1 block_0048_2 block_0048_3 block_0048_4 block_0048_5 block_0048_6 block_0048_7 (by decide +kernel)
theorem done_12 : Part table 45 4 :=
  (join (join block_0045 block_0046) (join block_0047 block_0048))

end HexMesh.Cone.PlainCore
