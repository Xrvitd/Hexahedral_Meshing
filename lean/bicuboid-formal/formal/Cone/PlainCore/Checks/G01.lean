import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0001_0 : table.node 1 (false,false,false) := by decide +kernel
private theorem block_0001_1 : table.node 1 (false,false,true) := by decide +kernel
private theorem block_0001_2 : table.node 1 (false,true,false) := by decide +kernel
private theorem block_0001_3 : table.node 1 (false,true,true) := by decide +kernel
private theorem block_0001_4 : table.node 1 (true,false,false) := by decide +kernel
private theorem block_0001_5 : table.node 1 (true,false,true) := by decide +kernel
private theorem block_0001_6 : table.node 1 (true,true,false) := by decide +kernel
private theorem block_0001_7 : table.node 1 (true,true,true) := by decide +kernel
private theorem block_0001 : Part table 1 1 := Table.nodes block_0001_0 block_0001_1 block_0001_2 block_0001_3 block_0001_4 block_0001_5 block_0001_6 block_0001_7 (by decide +kernel)
private theorem block_0002_0 : table.node 2 (false,false,false) := by decide +kernel
private theorem block_0002_1 : table.node 2 (false,false,true) := by decide +kernel
private theorem block_0002_2 : table.node 2 (false,true,false) := by decide +kernel
private theorem block_0002_3 : table.node 2 (false,true,true) := by decide +kernel
private theorem block_0002_4 : table.node 2 (true,false,false) := by decide +kernel
private theorem block_0002_5 : table.node 2 (true,false,true) := by decide +kernel
private theorem block_0002_6 : table.node 2 (true,true,false) := by decide +kernel
private theorem block_0002_7 : table.node 2 (true,true,true) := by decide +kernel
private theorem block_0002 : Part table 2 1 := Table.nodes block_0002_0 block_0002_1 block_0002_2 block_0002_3 block_0002_4 block_0002_5 block_0002_6 block_0002_7 (by decide +kernel)
private theorem block_0003_0 : table.node 3 (false,false,false) := by decide +kernel
private theorem block_0003_1 : table.node 3 (false,false,true) := by decide +kernel
private theorem block_0003_2 : table.node 3 (false,true,false) := by decide +kernel
private theorem block_0003_3 : table.node 3 (false,true,true) := by decide +kernel
private theorem block_0003_4 : table.node 3 (true,false,false) := by decide +kernel
private theorem block_0003_5 : table.node 3 (true,false,true) := by decide +kernel
private theorem block_0003_6 : table.node 3 (true,true,false) := by decide +kernel
private theorem block_0003_7 : table.node 3 (true,true,true) := by decide +kernel
private theorem block_0003 : Part table 3 1 := Table.nodes block_0003_0 block_0003_1 block_0003_2 block_0003_3 block_0003_4 block_0003_5 block_0003_6 block_0003_7 (by decide +kernel)
private theorem block_0004_0 : table.node 4 (false,false,false) := by decide +kernel
private theorem block_0004_1 : table.node 4 (false,false,true) := by decide +kernel
private theorem block_0004_2 : table.node 4 (false,true,false) := by decide +kernel
private theorem block_0004_3 : table.node 4 (false,true,true) := by decide +kernel
private theorem block_0004_4 : table.node 4 (true,false,false) := by decide +kernel
private theorem block_0004_5 : table.node 4 (true,false,true) := by decide +kernel
private theorem block_0004_6 : table.node 4 (true,true,false) := by decide +kernel
private theorem block_0004_7 : table.node 4 (true,true,true) := by decide +kernel
private theorem block_0004 : Part table 4 1 := Table.nodes block_0004_0 block_0004_1 block_0004_2 block_0004_3 block_0004_4 block_0004_5 block_0004_6 block_0004_7 (by decide +kernel)
theorem done_1 : Part table 1 4 :=
  (join (join block_0001 block_0002) (join block_0003 block_0004))

end HexMesh.Cone.PlainCore
