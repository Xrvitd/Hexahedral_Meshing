import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0021_0 : table.node 21 (false,false,false) := by decide +kernel
private theorem block_0021_1 : table.node 21 (false,false,true) := by decide +kernel
private theorem block_0021_2 : table.node 21 (false,true,false) := by decide +kernel
private theorem block_0021_3 : table.node 21 (false,true,true) := by decide +kernel
private theorem block_0021_4 : table.node 21 (true,false,false) := by decide +kernel
private theorem block_0021_5 : table.node 21 (true,false,true) := by decide +kernel
private theorem block_0021_6 : table.node 21 (true,true,false) := by decide +kernel
private theorem block_0021_7 : table.node 21 (true,true,true) := by decide +kernel
private theorem block_0021 : Part table 21 1 := Table.nodes block_0021_0 block_0021_1 block_0021_2 block_0021_3 block_0021_4 block_0021_5 block_0021_6 block_0021_7 (by decide +kernel)
private theorem block_0022_0 : table.node 22 (false,false,false) := by decide +kernel
private theorem block_0022_1 : table.node 22 (false,false,true) := by decide +kernel
private theorem block_0022_2 : table.node 22 (false,true,false) := by decide +kernel
private theorem block_0022_3 : table.node 22 (false,true,true) := by decide +kernel
private theorem block_0022_4 : table.node 22 (true,false,false) := by decide +kernel
private theorem block_0022_5 : table.node 22 (true,false,true) := by decide +kernel
private theorem block_0022_6 : table.node 22 (true,true,false) := by decide +kernel
private theorem block_0022_7 : table.node 22 (true,true,true) := by decide +kernel
private theorem block_0022 : Part table 22 1 := Table.nodes block_0022_0 block_0022_1 block_0022_2 block_0022_3 block_0022_4 block_0022_5 block_0022_6 block_0022_7 (by decide +kernel)
private theorem block_0023_0 : table.node 23 (false,false,false) := by decide +kernel
private theorem block_0023_1 : table.node 23 (false,false,true) := by decide +kernel
private theorem block_0023_2 : table.node 23 (false,true,false) := by decide +kernel
private theorem block_0023_3 : table.node 23 (false,true,true) := by decide +kernel
private theorem block_0023_4 : table.node 23 (true,false,false) := by decide +kernel
private theorem block_0023_5 : table.node 23 (true,false,true) := by decide +kernel
private theorem block_0023_6 : table.node 23 (true,true,false) := by decide +kernel
private theorem block_0023_7 : table.node 23 (true,true,true) := by decide +kernel
private theorem block_0023 : Part table 23 1 := Table.nodes block_0023_0 block_0023_1 block_0023_2 block_0023_3 block_0023_4 block_0023_5 block_0023_6 block_0023_7 (by decide +kernel)
private theorem block_0024_0 : table.node 24 (false,false,false) := by decide +kernel
private theorem block_0024_1 : table.node 24 (false,false,true) := by decide +kernel
private theorem block_0024_2 : table.node 24 (false,true,false) := by decide +kernel
private theorem block_0024_3 : table.node 24 (false,true,true) := by decide +kernel
private theorem block_0024_4 : table.node 24 (true,false,false) := by decide +kernel
private theorem block_0024_5 : table.node 24 (true,false,true) := by decide +kernel
private theorem block_0024_6 : table.node 24 (true,true,false) := by decide +kernel
private theorem block_0024_7 : table.node 24 (true,true,true) := by decide +kernel
private theorem block_0024 : Part table 24 1 := Table.nodes block_0024_0 block_0024_1 block_0024_2 block_0024_3 block_0024_4 block_0024_5 block_0024_6 block_0024_7 (by decide +kernel)
theorem done_6 : Part table 21 4 :=
  (join (join block_0021 block_0022) (join block_0023 block_0024))

end HexMesh.Cone.PlainCore
