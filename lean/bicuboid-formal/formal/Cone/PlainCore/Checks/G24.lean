import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0093_0 : table.node 93 (false,false,false) := by decide +kernel
private theorem block_0093_1 : table.node 93 (false,false,true) := by decide +kernel
private theorem block_0093_2 : table.node 93 (false,true,false) := by decide +kernel
private theorem block_0093_3 : table.node 93 (false,true,true) := by decide +kernel
private theorem block_0093_4 : table.node 93 (true,false,false) := by decide +kernel
private theorem block_0093_5 : table.node 93 (true,false,true) := by decide +kernel
private theorem block_0093_6 : table.node 93 (true,true,false) := by decide +kernel
private theorem block_0093_7 : table.node 93 (true,true,true) := by decide +kernel
private theorem block_0093 : Part table 93 1 := Table.nodes block_0093_0 block_0093_1 block_0093_2 block_0093_3 block_0093_4 block_0093_5 block_0093_6 block_0093_7 (by decide +kernel)
private theorem block_0094_0 : table.node 94 (false,false,false) := by decide +kernel
private theorem block_0094_1 : table.node 94 (false,false,true) := by decide +kernel
private theorem block_0094_2 : table.node 94 (false,true,false) := by decide +kernel
private theorem block_0094_3 : table.node 94 (false,true,true) := by decide +kernel
private theorem block_0094_4 : table.node 94 (true,false,false) := by decide +kernel
private theorem block_0094_5 : table.node 94 (true,false,true) := by decide +kernel
private theorem block_0094_6 : table.node 94 (true,true,false) := by decide +kernel
private theorem block_0094_7 : table.node 94 (true,true,true) := by decide +kernel
private theorem block_0094 : Part table 94 1 := Table.nodes block_0094_0 block_0094_1 block_0094_2 block_0094_3 block_0094_4 block_0094_5 block_0094_6 block_0094_7 (by decide +kernel)
private theorem block_0095_0 : table.node 95 (false,false,false) := by decide +kernel
private theorem block_0095_1 : table.node 95 (false,false,true) := by decide +kernel
private theorem block_0095_2 : table.node 95 (false,true,false) := by decide +kernel
private theorem block_0095_3 : table.node 95 (false,true,true) := by decide +kernel
private theorem block_0095_4 : table.node 95 (true,false,false) := by decide +kernel
private theorem block_0095_5 : table.node 95 (true,false,true) := by decide +kernel
private theorem block_0095_6 : table.node 95 (true,true,false) := by decide +kernel
private theorem block_0095_7 : table.node 95 (true,true,true) := by decide +kernel
private theorem block_0095 : Part table 95 1 := Table.nodes block_0095_0 block_0095_1 block_0095_2 block_0095_3 block_0095_4 block_0095_5 block_0095_6 block_0095_7 (by decide +kernel)
private theorem block_0096_0 : table.node 96 (false,false,false) := by decide +kernel
private theorem block_0096_1 : table.node 96 (false,false,true) := by decide +kernel
private theorem block_0096_2 : table.node 96 (false,true,false) := by decide +kernel
private theorem block_0096_3 : table.node 96 (false,true,true) := by decide +kernel
private theorem block_0096_4 : table.node 96 (true,false,false) := by decide +kernel
private theorem block_0096_5 : table.node 96 (true,false,true) := by decide +kernel
private theorem block_0096_6 : table.node 96 (true,true,false) := by decide +kernel
private theorem block_0096_7 : table.node 96 (true,true,true) := by decide +kernel
private theorem block_0096 : Part table 96 1 := Table.nodes block_0096_0 block_0096_1 block_0096_2 block_0096_3 block_0096_4 block_0096_5 block_0096_6 block_0096_7 (by decide +kernel)
theorem done_24 : Part table 93 4 :=
  (join (join block_0093 block_0094) (join block_0095 block_0096))

end HexMesh.Cone.PlainCore
