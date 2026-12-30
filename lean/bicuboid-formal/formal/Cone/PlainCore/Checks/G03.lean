import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0009_0 : table.node 9 (false,false,false) := by decide +kernel
private theorem block_0009_1 : table.node 9 (false,false,true) := by decide +kernel
private theorem block_0009_2 : table.node 9 (false,true,false) := by decide +kernel
private theorem block_0009_3 : table.node 9 (false,true,true) := by decide +kernel
private theorem block_0009_4 : table.node 9 (true,false,false) := by decide +kernel
private theorem block_0009_5 : table.node 9 (true,false,true) := by decide +kernel
private theorem block_0009_6 : table.node 9 (true,true,false) := by decide +kernel
private theorem block_0009_7 : table.node 9 (true,true,true) := by decide +kernel
private theorem block_0009 : Part table 9 1 := Table.nodes block_0009_0 block_0009_1 block_0009_2 block_0009_3 block_0009_4 block_0009_5 block_0009_6 block_0009_7 (by decide +kernel)
private theorem block_0010_0 : table.node 10 (false,false,false) := by decide +kernel
private theorem block_0010_1 : table.node 10 (false,false,true) := by decide +kernel
private theorem block_0010_2 : table.node 10 (false,true,false) := by decide +kernel
private theorem block_0010_3 : table.node 10 (false,true,true) := by decide +kernel
private theorem block_0010_4 : table.node 10 (true,false,false) := by decide +kernel
private theorem block_0010_5 : table.node 10 (true,false,true) := by decide +kernel
private theorem block_0010_6 : table.node 10 (true,true,false) := by decide +kernel
private theorem block_0010_7 : table.node 10 (true,true,true) := by decide +kernel
private theorem block_0010 : Part table 10 1 := Table.nodes block_0010_0 block_0010_1 block_0010_2 block_0010_3 block_0010_4 block_0010_5 block_0010_6 block_0010_7 (by decide +kernel)
private theorem block_0011_0 : table.node 11 (false,false,false) := by decide +kernel
private theorem block_0011_1 : table.node 11 (false,false,true) := by decide +kernel
private theorem block_0011_2 : table.node 11 (false,true,false) := by decide +kernel
private theorem block_0011_3 : table.node 11 (false,true,true) := by decide +kernel
private theorem block_0011_4 : table.node 11 (true,false,false) := by decide +kernel
private theorem block_0011_5 : table.node 11 (true,false,true) := by decide +kernel
private theorem block_0011_6 : table.node 11 (true,true,false) := by decide +kernel
private theorem block_0011_7 : table.node 11 (true,true,true) := by decide +kernel
private theorem block_0011 : Part table 11 1 := Table.nodes block_0011_0 block_0011_1 block_0011_2 block_0011_3 block_0011_4 block_0011_5 block_0011_6 block_0011_7 (by decide +kernel)
private theorem block_0012_0 : table.node 12 (false,false,false) := by decide +kernel
private theorem block_0012_1 : table.node 12 (false,false,true) := by decide +kernel
private theorem block_0012_2 : table.node 12 (false,true,false) := by decide +kernel
private theorem block_0012_3 : table.node 12 (false,true,true) := by decide +kernel
private theorem block_0012_4 : table.node 12 (true,false,false) := by decide +kernel
private theorem block_0012_5 : table.node 12 (true,false,true) := by decide +kernel
private theorem block_0012_6 : table.node 12 (true,true,false) := by decide +kernel
private theorem block_0012_7 : table.node 12 (true,true,true) := by decide +kernel
private theorem block_0012 : Part table 12 1 := Table.nodes block_0012_0 block_0012_1 block_0012_2 block_0012_3 block_0012_4 block_0012_5 block_0012_6 block_0012_7 (by decide +kernel)
theorem done_3 : Part table 9 4 :=
  (join (join block_0009 block_0010) (join block_0011 block_0012))

end HexMesh.Cone.PlainCore
