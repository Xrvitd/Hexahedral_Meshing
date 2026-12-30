import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0005_0 : table.node 5 (false,false,false) := by decide +kernel
private theorem block_0005_1 : table.node 5 (false,false,true) := by decide +kernel
private theorem block_0005_2 : table.node 5 (false,true,false) := by decide +kernel
private theorem block_0005_3 : table.node 5 (false,true,true) := by decide +kernel
private theorem block_0005_4 : table.node 5 (true,false,false) := by decide +kernel
private theorem block_0005_5 : table.node 5 (true,false,true) := by decide +kernel
private theorem block_0005_6 : table.node 5 (true,true,false) := by decide +kernel
private theorem block_0005_7 : table.node 5 (true,true,true) := by decide +kernel
private theorem block_0005 : Part table 5 1 := Table.nodes block_0005_0 block_0005_1 block_0005_2 block_0005_3 block_0005_4 block_0005_5 block_0005_6 block_0005_7 (by decide +kernel)
private theorem block_0006_0 : table.node 6 (false,false,false) := by decide +kernel
private theorem block_0006_1 : table.node 6 (false,false,true) := by decide +kernel
private theorem block_0006_2 : table.node 6 (false,true,false) := by decide +kernel
private theorem block_0006_3 : table.node 6 (false,true,true) := by decide +kernel
private theorem block_0006_4 : table.node 6 (true,false,false) := by decide +kernel
private theorem block_0006_5 : table.node 6 (true,false,true) := by decide +kernel
private theorem block_0006_6 : table.node 6 (true,true,false) := by decide +kernel
private theorem block_0006_7 : table.node 6 (true,true,true) := by decide +kernel
private theorem block_0006 : Part table 6 1 := Table.nodes block_0006_0 block_0006_1 block_0006_2 block_0006_3 block_0006_4 block_0006_5 block_0006_6 block_0006_7 (by decide +kernel)
private theorem block_0007_0 : table.node 7 (false,false,false) := by decide +kernel
private theorem block_0007_1 : table.node 7 (false,false,true) := by decide +kernel
private theorem block_0007_2 : table.node 7 (false,true,false) := by decide +kernel
private theorem block_0007_3 : table.node 7 (false,true,true) := by decide +kernel
private theorem block_0007_4 : table.node 7 (true,false,false) := by decide +kernel
private theorem block_0007_5 : table.node 7 (true,false,true) := by decide +kernel
private theorem block_0007_6 : table.node 7 (true,true,false) := by decide +kernel
private theorem block_0007_7 : table.node 7 (true,true,true) := by decide +kernel
private theorem block_0007 : Part table 7 1 := Table.nodes block_0007_0 block_0007_1 block_0007_2 block_0007_3 block_0007_4 block_0007_5 block_0007_6 block_0007_7 (by decide +kernel)
private theorem block_0008_0 : table.node 8 (false,false,false) := by decide +kernel
private theorem block_0008_1 : table.node 8 (false,false,true) := by decide +kernel
private theorem block_0008_2 : table.node 8 (false,true,false) := by decide +kernel
private theorem block_0008_3 : table.node 8 (false,true,true) := by decide +kernel
private theorem block_0008_4 : table.node 8 (true,false,false) := by decide +kernel
private theorem block_0008_5 : table.node 8 (true,false,true) := by decide +kernel
private theorem block_0008_6 : table.node 8 (true,true,false) := by decide +kernel
private theorem block_0008_7 : table.node 8 (true,true,true) := by decide +kernel
private theorem block_0008 : Part table 8 1 := Table.nodes block_0008_0 block_0008_1 block_0008_2 block_0008_3 block_0008_4 block_0008_5 block_0008_6 block_0008_7 (by decide +kernel)
theorem done_2 : Part table 5 4 :=
  (join (join block_0005 block_0006) (join block_0007 block_0008))

end HexMesh.Cone.PlainCore
