import Cone.Belt.Data
import Cone.Pattern

namespace HexMesh.Cone.Belt
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536

def starts : List (Start table.b) := [
  ⟨⟨0,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨4,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨8,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨12,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨16,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨20,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨1,by decide +kernel⟩,(true,false,false),true⟩,
  ⟨⟨5,by decide +kernel⟩,(true,false,false),true⟩,
  ⟨⟨9,by decide +kernel⟩,(true,false,false),true⟩,
  ⟨⟨13,by decide +kernel⟩,(true,false,false),true⟩,
  ⟨⟨17,by decide +kernel⟩,(true,false,false),true⟩,
  ⟨⟨21,by decide +kernel⟩,(true,false,false),true⟩,
  ⟨⟨3,by decide +kernel⟩,(false,false,false),true⟩,
  ⟨⟨7,by decide +kernel⟩,(false,false,false),true⟩,
  ⟨⟨11,by decide +kernel⟩,(false,false,false),true⟩,
  ⟨⟨15,by decide +kernel⟩,(false,false,false),true⟩,
  ⟨⟨19,by decide +kernel⟩,(false,false,false),true⟩,
  ⟨⟨23,by decide +kernel⟩,(false,false,false),true⟩,
  ⟨⟨2,by decide +kernel⟩,(false,true,false),false⟩,
  ⟨⟨6,by decide +kernel⟩,(false,true,false),false⟩,
  ⟨⟨10,by decide +kernel⟩,(false,true,false),false⟩,
  ⟨⟨14,by decide +kernel⟩,(false,true,false),false⟩,
  ⟨⟨18,by decide +kernel⟩,(false,true,false),false⟩,
  ⟨⟨22,by decide +kernel⟩,(false,true,false),false⟩]

theorem scanned : table.ports starts Pattern.belt := by decide +kernel

end HexMesh.Cone.Belt
