import Cone.Belt.Checks.G00

namespace HexMesh.Cone.Belt
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

theorem valid : table.Valid :=
  finish done_0 (by decide +kernel)

end HexMesh.Cone.Belt
