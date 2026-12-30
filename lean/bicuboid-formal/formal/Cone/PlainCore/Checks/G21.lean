import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0081_0 : table.node 81 (false,false,false) := by decide +kernel
private theorem block_0081_1 : table.node 81 (false,false,true) := by decide +kernel
private theorem block_0081_2 : table.node 81 (false,true,false) := by decide +kernel
private theorem block_0081_3 : table.node 81 (false,true,true) := by decide +kernel
private theorem block_0081_4 : table.node 81 (true,false,false) := by decide +kernel
private theorem block_0081_5 : table.node 81 (true,false,true) := by decide +kernel
private theorem block_0081_6 : table.node 81 (true,true,false) := by decide +kernel
private theorem block_0081_7 : table.node 81 (true,true,true) := by decide +kernel
private theorem block_0081 : Part table 81 1 := Table.nodes block_0081_0 block_0081_1 block_0081_2 block_0081_3 block_0081_4 block_0081_5 block_0081_6 block_0081_7 (by decide +kernel)
private theorem block_0082_0 : table.node 82 (false,false,false) := by decide +kernel
private theorem block_0082_1 : table.node 82 (false,false,true) := by decide +kernel
private theorem block_0082_2 : table.node 82 (false,true,false) := by decide +kernel
private theorem block_0082_3 : table.node 82 (false,true,true) := by decide +kernel
private theorem block_0082_4 : table.node 82 (true,false,false) := by decide +kernel
private theorem block_0082_5 : table.node 82 (true,false,true) := by decide +kernel
private theorem block_0082_6 : table.node 82 (true,true,false) := by decide +kernel
private theorem block_0082_7 : table.node 82 (true,true,true) := by decide +kernel
private theorem block_0082 : Part table 82 1 := Table.nodes block_0082_0 block_0082_1 block_0082_2 block_0082_3 block_0082_4 block_0082_5 block_0082_6 block_0082_7 (by decide +kernel)
private theorem block_0083_0 : table.node 83 (false,false,false) := by decide +kernel
private theorem block_0083_1 : table.node 83 (false,false,true) := by decide +kernel
private theorem block_0083_2 : table.node 83 (false,true,false) := by decide +kernel
private theorem block_0083_3 : table.node 83 (false,true,true) := by decide +kernel
private theorem block_0083_4 : table.node 83 (true,false,false) := by decide +kernel
private theorem block_0083_5 : table.node 83 (true,false,true) := by decide +kernel
private theorem block_0083_6 : table.node 83 (true,true,false) := by decide +kernel
private theorem block_0083_7 : table.node 83 (true,true,true) := by decide +kernel
private theorem block_0083 : Part table 83 1 := Table.nodes block_0083_0 block_0083_1 block_0083_2 block_0083_3 block_0083_4 block_0083_5 block_0083_6 block_0083_7 (by decide +kernel)
private theorem block_0084_0 : table.node 84 (false,false,false) := by decide +kernel
private theorem block_0084_1 : table.node 84 (false,false,true) := by decide +kernel
private theorem block_0084_2 : table.node 84 (false,true,false) := by decide +kernel
private theorem block_0084_3 : table.node 84 (false,true,true) := by decide +kernel
private theorem block_0084_4 : table.node 84 (true,false,false) := by decide +kernel
private theorem block_0084_5 : table.node 84 (true,false,true) := by decide +kernel
private theorem block_0084_6 : table.node 84 (true,true,false) := by decide +kernel
private theorem block_0084_7 : table.node 84 (true,true,true) := by decide +kernel
private theorem block_0084 : Part table 84 1 := Table.nodes block_0084_0 block_0084_1 block_0084_2 block_0084_3 block_0084_4 block_0084_5 block_0084_6 block_0084_7 (by decide +kernel)
theorem done_21 : Part table 81 4 :=
  (join (join block_0081 block_0082) (join block_0083 block_0084))

end HexMesh.Cone.PlainCore
