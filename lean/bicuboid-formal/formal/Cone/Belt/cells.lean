import Cone.Check

namespace HexMesh.Cone.Belt
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def cells (k : ℕ) : Box := (if k < 3 then
 (if k < 1 then
 ⟨eight 0 1 2 3 4 5 6 7, six ⟨9,false,9,(0,false)⟩ ⟨7,false,7,(0,false)⟩ ⟨6,false,6,(0,false)⟩ ⟨8,false,8,(0,false)⟩ ⟨5,false,5,(2,true)⟩ ⟨0,false,1,(2,false)⟩⟩ else
 (if k < 2 then
 ⟨eight 4 5 6 7 8 9 10 11, six ⟨13,false,13,(0,false)⟩ ⟨11,false,11,(0,false)⟩ ⟨10,false,10,(0,false)⟩ ⟨12,false,12,(0,false)⟩ ⟨0,true,0,(2,true)⟩ ⟨1,false,2,(2,false)⟩⟩ else
 ⟨eight 8 9 10 11 12 13 14 15, six ⟨17,false,17,(0,false)⟩ ⟨15,false,15,(0,false)⟩ ⟨14,false,14,(0,false)⟩ ⟨16,false,16,(0,false)⟩ ⟨1,true,1,(2,true)⟩ ⟨2,false,3,(2,false)⟩⟩)) else
 (if k < 4 then
 ⟨eight 12 13 14 15 16 17 18 19, six ⟨21,false,21,(0,false)⟩ ⟨19,false,19,(0,false)⟩ ⟨18,false,18,(0,false)⟩ ⟨20,false,20,(0,false)⟩ ⟨2,true,2,(2,true)⟩ ⟨3,false,4,(2,false)⟩⟩ else
 (if k < 5 then
 ⟨eight 16 17 18 19 20 21 22 23, six ⟨25,false,25,(0,false)⟩ ⟨23,false,23,(0,false)⟩ ⟨22,false,22,(0,false)⟩ ⟨24,false,24,(0,false)⟩ ⟨3,true,3,(2,true)⟩ ⟨4,false,5,(2,false)⟩⟩ else
 ⟨eight 20 21 22 23 0 1 2 3, six ⟨29,false,29,(0,false)⟩ ⟨27,false,27,(0,false)⟩ ⟨26,false,26,(0,false)⟩ ⟨28,false,28,(0,false)⟩ ⟨4,true,4,(2,true)⟩ ⟨5,true,0,(2,false)⟩⟩)))

end HexMesh.Cone.Belt
