import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0089_0 : table.node 89 (false,false,false) := by decide +kernel
private theorem block_0089_1 : table.node 89 (false,false,true) := by decide +kernel
private theorem block_0089_2 : table.node 89 (false,true,false) := by decide +kernel
private theorem block_0089_3 : table.node 89 (false,true,true) := by decide +kernel
private theorem block_0089_4 : table.node 89 (true,false,false) := by decide +kernel
private theorem block_0089_5 : table.node 89 (true,false,true) := by decide +kernel
private theorem block_0089_6 : table.node 89 (true,true,false) := by decide +kernel
private theorem block_0089_7 : table.node 89 (true,true,true) := by decide +kernel
private theorem block_0089 : Part table 89 1 := Table.nodes block_0089_0 block_0089_1 block_0089_2 block_0089_3 block_0089_4 block_0089_5 block_0089_6 block_0089_7 (by decide +kernel)
private theorem block_0090_0 : table.node 90 (false,false,false) := by decide +kernel
private theorem block_0090_1 : table.node 90 (false,false,true) := by decide +kernel
private theorem block_0090_2 : table.node 90 (false,true,false) := by decide +kernel
private theorem block_0090_3 : table.node 90 (false,true,true) := by decide +kernel
private theorem block_0090_4 : table.node 90 (true,false,false) := by decide +kernel
private theorem block_0090_5 : table.node 90 (true,false,true) := by decide +kernel
private theorem block_0090_6 : table.node 90 (true,true,false) := by decide +kernel
private theorem block_0090_7 : table.node 90 (true,true,true) := by decide +kernel
private theorem block_0090 : Part table 90 1 := Table.nodes block_0090_0 block_0090_1 block_0090_2 block_0090_3 block_0090_4 block_0090_5 block_0090_6 block_0090_7 (by decide +kernel)
private theorem block_0091_0 : table.node 91 (false,false,false) := by decide +kernel
private theorem block_0091_1 : table.node 91 (false,false,true) := by decide +kernel
private theorem block_0091_2 : table.node 91 (false,true,false) := by decide +kernel
private theorem block_0091_3 : table.node 91 (false,true,true) := by decide +kernel
private theorem block_0091_4 : table.node 91 (true,false,false) := by decide +kernel
private theorem block_0091_5 : table.node 91 (true,false,true) := by decide +kernel
private theorem block_0091_6 : table.node 91 (true,true,false) := by decide +kernel
private theorem block_0091_7 : table.node 91 (true,true,true) := by decide +kernel
private theorem block_0091 : Part table 91 1 := Table.nodes block_0091_0 block_0091_1 block_0091_2 block_0091_3 block_0091_4 block_0091_5 block_0091_6 block_0091_7 (by decide +kernel)
private theorem block_0092_0 : table.node 92 (false,false,false) := by decide +kernel
private theorem block_0092_1 : table.node 92 (false,false,true) := by decide +kernel
private theorem block_0092_2 : table.node 92 (false,true,false) := by decide +kernel
private theorem block_0092_3 : table.node 92 (false,true,true) := by decide +kernel
private theorem block_0092_4 : table.node 92 (true,false,false) := by decide +kernel
private theorem block_0092_5 : table.node 92 (true,false,true) := by decide +kernel
private theorem block_0092_6 : table.node 92 (true,true,false) := by decide +kernel
private theorem block_0092_7 : table.node 92 (true,true,true) := by decide +kernel
private theorem block_0092 : Part table 92 1 := Table.nodes block_0092_0 block_0092_1 block_0092_2 block_0092_3 block_0092_4 block_0092_5 block_0092_6 block_0092_7 (by decide +kernel)
theorem done_23 : Part table 89 4 :=
  (join (join block_0089 block_0090) (join block_0091 block_0092))

end HexMesh.Cone.PlainCore
