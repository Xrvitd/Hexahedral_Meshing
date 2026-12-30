import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0017_0 : table.node 17 (false,false,false) := by decide +kernel
private theorem block_0017_1 : table.node 17 (false,false,true) := by decide +kernel
private theorem block_0017_2 : table.node 17 (false,true,false) := by decide +kernel
private theorem block_0017_3 : table.node 17 (false,true,true) := by decide +kernel
private theorem block_0017_4 : table.node 17 (true,false,false) := by decide +kernel
private theorem block_0017_5 : table.node 17 (true,false,true) := by decide +kernel
private theorem block_0017_6 : table.node 17 (true,true,false) := by decide +kernel
private theorem block_0017_7 : table.node 17 (true,true,true) := by decide +kernel
private theorem block_0017 : Part table 17 1 := Table.nodes block_0017_0 block_0017_1 block_0017_2 block_0017_3 block_0017_4 block_0017_5 block_0017_6 block_0017_7 (by decide +kernel)
private theorem block_0018_0 : table.node 18 (false,false,false) := by decide +kernel
private theorem block_0018_1 : table.node 18 (false,false,true) := by decide +kernel
private theorem block_0018_2 : table.node 18 (false,true,false) := by decide +kernel
private theorem block_0018_3 : table.node 18 (false,true,true) := by decide +kernel
private theorem block_0018_4 : table.node 18 (true,false,false) := by decide +kernel
private theorem block_0018_5 : table.node 18 (true,false,true) := by decide +kernel
private theorem block_0018_6 : table.node 18 (true,true,false) := by decide +kernel
private theorem block_0018_7 : table.node 18 (true,true,true) := by decide +kernel
private theorem block_0018 : Part table 18 1 := Table.nodes block_0018_0 block_0018_1 block_0018_2 block_0018_3 block_0018_4 block_0018_5 block_0018_6 block_0018_7 (by decide +kernel)
private theorem block_0019_0 : table.node 19 (false,false,false) := by decide +kernel
private theorem block_0019_1 : table.node 19 (false,false,true) := by decide +kernel
private theorem block_0019_2 : table.node 19 (false,true,false) := by decide +kernel
private theorem block_0019_3 : table.node 19 (false,true,true) := by decide +kernel
private theorem block_0019_4 : table.node 19 (true,false,false) := by decide +kernel
private theorem block_0019_5 : table.node 19 (true,false,true) := by decide +kernel
private theorem block_0019_6 : table.node 19 (true,true,false) := by decide +kernel
private theorem block_0019_7 : table.node 19 (true,true,true) := by decide +kernel
private theorem block_0019 : Part table 19 1 := Table.nodes block_0019_0 block_0019_1 block_0019_2 block_0019_3 block_0019_4 block_0019_5 block_0019_6 block_0019_7 (by decide +kernel)
private theorem block_0020_0 : table.node 20 (false,false,false) := by decide +kernel
private theorem block_0020_1 : table.node 20 (false,false,true) := by decide +kernel
private theorem block_0020_2 : table.node 20 (false,true,false) := by decide +kernel
private theorem block_0020_3 : table.node 20 (false,true,true) := by decide +kernel
private theorem block_0020_4 : table.node 20 (true,false,false) := by decide +kernel
private theorem block_0020_5 : table.node 20 (true,false,true) := by decide +kernel
private theorem block_0020_6 : table.node 20 (true,true,false) := by decide +kernel
private theorem block_0020_7 : table.node 20 (true,true,true) := by decide +kernel
private theorem block_0020 : Part table 20 1 := Table.nodes block_0020_0 block_0020_1 block_0020_2 block_0020_3 block_0020_4 block_0020_5 block_0020_6 block_0020_7 (by decide +kernel)
theorem done_5 : Part table 17 4 :=
  (join (join block_0017 block_0018) (join block_0019 block_0020))

end HexMesh.Cone.PlainCore
