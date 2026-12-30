import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0013_0 : table.node 13 (false,false,false) := by decide +kernel
private theorem block_0013_1 : table.node 13 (false,false,true) := by decide +kernel
private theorem block_0013_2 : table.node 13 (false,true,false) := by decide +kernel
private theorem block_0013_3 : table.node 13 (false,true,true) := by decide +kernel
private theorem block_0013_4 : table.node 13 (true,false,false) := by decide +kernel
private theorem block_0013_5 : table.node 13 (true,false,true) := by decide +kernel
private theorem block_0013_6 : table.node 13 (true,true,false) := by decide +kernel
private theorem block_0013_7 : table.node 13 (true,true,true) := by decide +kernel
private theorem block_0013 : Part table 13 1 := Table.nodes block_0013_0 block_0013_1 block_0013_2 block_0013_3 block_0013_4 block_0013_5 block_0013_6 block_0013_7 (by decide +kernel)
private theorem block_0014_0 : table.node 14 (false,false,false) := by decide +kernel
private theorem block_0014_1 : table.node 14 (false,false,true) := by decide +kernel
private theorem block_0014_2 : table.node 14 (false,true,false) := by decide +kernel
private theorem block_0014_3 : table.node 14 (false,true,true) := by decide +kernel
private theorem block_0014_4 : table.node 14 (true,false,false) := by decide +kernel
private theorem block_0014_5 : table.node 14 (true,false,true) := by decide +kernel
private theorem block_0014_6 : table.node 14 (true,true,false) := by decide +kernel
private theorem block_0014_7 : table.node 14 (true,true,true) := by decide +kernel
private theorem block_0014 : Part table 14 1 := Table.nodes block_0014_0 block_0014_1 block_0014_2 block_0014_3 block_0014_4 block_0014_5 block_0014_6 block_0014_7 (by decide +kernel)
private theorem block_0015_0 : table.node 15 (false,false,false) := by decide +kernel
private theorem block_0015_1 : table.node 15 (false,false,true) := by decide +kernel
private theorem block_0015_2 : table.node 15 (false,true,false) := by decide +kernel
private theorem block_0015_3 : table.node 15 (false,true,true) := by decide +kernel
private theorem block_0015_4 : table.node 15 (true,false,false) := by decide +kernel
private theorem block_0015_5 : table.node 15 (true,false,true) := by decide +kernel
private theorem block_0015_6 : table.node 15 (true,true,false) := by decide +kernel
private theorem block_0015_7 : table.node 15 (true,true,true) := by decide +kernel
private theorem block_0015 : Part table 15 1 := Table.nodes block_0015_0 block_0015_1 block_0015_2 block_0015_3 block_0015_4 block_0015_5 block_0015_6 block_0015_7 (by decide +kernel)
private theorem block_0016_0 : table.node 16 (false,false,false) := by decide +kernel
private theorem block_0016_1 : table.node 16 (false,false,true) := by decide +kernel
private theorem block_0016_2 : table.node 16 (false,true,false) := by decide +kernel
private theorem block_0016_3 : table.node 16 (false,true,true) := by decide +kernel
private theorem block_0016_4 : table.node 16 (true,false,false) := by decide +kernel
private theorem block_0016_5 : table.node 16 (true,false,true) := by decide +kernel
private theorem block_0016_6 : table.node 16 (true,true,false) := by decide +kernel
private theorem block_0016_7 : table.node 16 (true,true,true) := by decide +kernel
private theorem block_0016 : Part table 16 1 := Table.nodes block_0016_0 block_0016_1 block_0016_2 block_0016_3 block_0016_4 block_0016_5 block_0016_6 block_0016_7 (by decide +kernel)
theorem done_4 : Part table 13 4 :=
  (join (join block_0013 block_0014) (join block_0015 block_0016))

end HexMesh.Cone.PlainCore
