import Cone.Wing.Data
import Cone.Pattern

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536

def starts : List (Start table.b) := [
  ⟨⟨0,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨4,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨8,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨12,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨14,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨18,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨20,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨22,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨24,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨26,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨28,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨32,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨36,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨2,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨6,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨10,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨13,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨16,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨19,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨21,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨23,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨25,by decide +kernel⟩,(false,false,false),false⟩,
  ⟨⟨27,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨30,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨34,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨37,by decide +kernel⟩,(false,false,true),false⟩,
  ⟨⟨1,by decide +kernel⟩,(false,false,false),true⟩,
  ⟨⟨5,by decide +kernel⟩,(true,false,false),false⟩,
  ⟨⟨15,by decide +kernel⟩,(true,false,false),false⟩,
  ⟨⟨9,by decide +kernel⟩,(true,true,false),true⟩,
  ⟨⟨29,by decide +kernel⟩,(false,true,false),false⟩,
  ⟨⟨33,by decide +kernel⟩,(false,true,false),false⟩,
  ⟨⟨3,by decide +kernel⟩,(false,false,false),true⟩,
  ⟨⟨7,by decide +kernel⟩,(true,false,false),false⟩,
  ⟨⟨17,by decide +kernel⟩,(true,false,false),false⟩,
  ⟨⟨11,by decide +kernel⟩,(true,true,false),true⟩,
  ⟨⟨31,by decide +kernel⟩,(false,true,false),false⟩,
  ⟨⟨35,by decide +kernel⟩,(false,true,false),false⟩]

theorem scanned : table.ports starts Pattern.wing := by decide +kernel

end HexMesh.Cone.Wing
