import Cone.PlainCore.Data
import Cone.Pattern

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536

def starts : List (Start table.b) := [
  ⟨⟨0,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨6,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨8,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨10,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨12,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨7,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨9,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨11,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨13,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨14,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨15,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨16,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨17,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨1,by decide +kernel⟩,(false,false,false),true⟩,
  ⟨⟨2,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨3,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨4,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨5,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨19,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨21,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨23,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨25,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨18,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨20,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨22,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨24,by decide +kernel⟩,(false,false,true),false⟩]

theorem scanned : table.ports starts Pattern.core := by decide +kernel

end HexMesh.Cone.PlainCore
