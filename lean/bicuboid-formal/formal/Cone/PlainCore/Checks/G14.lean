import Cone.Checks
import Cone.PlainCore.Data

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

private theorem block_0053_0 : table.node 53 (false,false,false) := by decide +kernel
private theorem block_0053_1 : table.node 53 (false,false,true) := by decide +kernel
private theorem block_0053_2 : table.node 53 (false,true,false) := by decide +kernel
private theorem block_0053_3 : table.node 53 (false,true,true) := by decide +kernel
private theorem block_0053_4 : table.node 53 (true,false,false) := by decide +kernel
private theorem block_0053_5 : table.node 53 (true,false,true) := by decide +kernel
private theorem block_0053_6 : table.node 53 (true,true,false) := by decide +kernel
private theorem block_0053_7 : table.node 53 (true,true,true) := by decide +kernel
private theorem block_0053 : Part table 53 1 := Table.nodes block_0053_0 block_0053_1 block_0053_2 block_0053_3 block_0053_4 block_0053_5 block_0053_6 block_0053_7 (by decide +kernel)
private theorem block_0054_0 : table.node 54 (false,false,false) := by decide +kernel
private theorem block_0054_1 : table.node 54 (false,false,true) := by decide +kernel
private theorem block_0054_2 : table.node 54 (false,true,false) := by decide +kernel
private theorem block_0054_3 : table.node 54 (false,true,true) := by decide +kernel
private theorem block_0054_4 : table.node 54 (true,false,false) := by decide +kernel
private theorem block_0054_5 : table.node 54 (true,false,true) := by decide +kernel
private theorem block_0054_6 : table.node 54 (true,true,false) := by decide +kernel
private theorem block_0054_7 : table.node 54 (true,true,true) := by decide +kernel
private theorem block_0054 : Part table 54 1 := Table.nodes block_0054_0 block_0054_1 block_0054_2 block_0054_3 block_0054_4 block_0054_5 block_0054_6 block_0054_7 (by decide +kernel)
private theorem block_0055_0 : table.node 55 (false,false,false) := by decide +kernel
private theorem block_0055_1 : table.node 55 (false,false,true) := by decide +kernel
private theorem block_0055_2 : table.node 55 (false,true,false) := by decide +kernel
private theorem block_0055_3 : table.node 55 (false,true,true) := by decide +kernel
private theorem block_0055_4 : table.node 55 (true,false,false) := by decide +kernel
private theorem block_0055_5 : table.node 55 (true,false,true) := by decide +kernel
private theorem block_0055_6 : table.node 55 (true,true,false) := by decide +kernel
private theorem block_0055_7 : table.node 55 (true,true,true) := by decide +kernel
private theorem block_0055 : Part table 55 1 := Table.nodes block_0055_0 block_0055_1 block_0055_2 block_0055_3 block_0055_4 block_0055_5 block_0055_6 block_0055_7 (by decide +kernel)
private theorem block_0056_0 : table.node 56 (false,false,false) := by decide +kernel
private theorem block_0056_1 : table.node 56 (false,false,true) := by decide +kernel
private theorem block_0056_2 : table.node 56 (false,true,false) := by decide +kernel
private theorem block_0056_3 : table.node 56 (false,true,true) := by decide +kernel
private theorem block_0056_4 : table.node 56 (true,false,false) := by decide +kernel
private theorem block_0056_5 : table.node 56 (true,false,true) := by decide +kernel
private theorem block_0056_6 : table.node 56 (true,true,false) := by decide +kernel
private theorem block_0056_7 : table.node 56 (true,true,true) := by decide +kernel
private theorem block_0056 : Part table 56 1 := Table.nodes block_0056_0 block_0056_1 block_0056_2 block_0056_3 block_0056_4 block_0056_5 block_0056_6 block_0056_7 (by decide +kernel)
theorem done_14 : Part table 53 4 :=
  (join (join block_0053 block_0054) (join block_0055 block_0056))

end HexMesh.Cone.PlainCore
