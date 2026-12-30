import Cone.Check

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def cells (k : ℕ) : Box := (if k < 13 then
 (if k < 6 then
 (if k < 3 then
 (if k < 1 then
 ⟨eight 0 1 2 3 4 5 6 7, six ⟨37,false,18,(1,false)⟩ ⟨1,false,2,(1,false)⟩ ⟨60,false,27,(0,false)⟩ ⟨17,false,10,(1,false)⟩ ⟨59,false,26,(0,false)⟩ ⟨0,false,1,(2,false)⟩⟩ else
 (if k < 2 then
 ⟨eight 4 5 6 7 8 9 10 11, six ⟨40,false,19,(1,false)⟩ ⟨3,false,3,(1,false)⟩ ⟨62,false,29,(0,false)⟩ ⟨19,false,11,(1,false)⟩ ⟨0,true,0,(2,true)⟩ ⟨61,false,28,(0,false)⟩⟩ else
 ⟨eight 2 1 12 13 6 5 14 15, six ⟨5,false,6,(1,false)⟩ ⟨64,false,31,(0,false)⟩ ⟨1,true,0,(0,true)⟩ ⟨10,false,8,(1,false)⟩ ⟨63,false,30,(0,false)⟩ ⟨2,false,3,(2,false)⟩⟩)) else
 (if k < 4 then
 ⟨eight 6 5 14 15 10 9 16 17, six ⟨8,false,7,(1,false)⟩ ⟨66,false,33,(0,false)⟩ ⟨3,true,1,(0,true)⟩ ⟨14,false,9,(1,false)⟩ ⟨2,true,2,(2,true)⟩ ⟨65,false,32,(0,false)⟩⟩ else
 (if k < 5 then
 ⟨eight 18 19 20 21 22 23 24 25, six ⟨20,false,12,(0,false)⟩ ⟨11,false,8,(1,true)⟩ ⟨6,false,6,(1,true)⟩ ⟨68,false,35,(0,false)⟩ ⟨67,false,34,(0,false)⟩ ⟨4,false,5,(2,false)⟩⟩ else
 ⟨eight 22 23 24 25 26 27 28 29, six ⟨22,false,13,(0,false)⟩ ⟨15,false,9,(1,true)⟩ ⟨9,false,7,(1,true)⟩ ⟨70,false,37,(0,false)⟩ ⟨4,true,4,(2,true)⟩ ⟨69,false,36,(0,false)⟩⟩))) else
 (if k < 9 then
 (if k < 7 then
 ⟨eight 2 13 19 18 6 15 23 22, six ⟨25,false,14,(0,false)⟩ ⟨12,false,8,(0,false)⟩ ⟨5,true,2,(0,false)⟩ ⟨6,true,4,(1,false)⟩ ⟨71,false,38,(0,false)⟩ ⟨7,false,7,(2,false)⟩⟩ else
 (if k < 8 then
 ⟨eight 6 15 23 22 10 17 27 26, six ⟨29,false,15,(0,false)⟩ ⟨16,false,9,(0,false)⟩ ⟨8,true,3,(0,false)⟩ ⟨9,true,5,(1,false)⟩ ⟨7,true,6,(2,true)⟩ ⟨72,false,39,(0,false)⟩⟩ else
 ⟨eight 13 12 20 19 15 14 24 23, six ⟨12,true,6,(0,true)⟩ ⟨74,false,41,(0,false)⟩ ⟨10,true,2,(1,true)⟩ ⟨11,true,4,(0,true)⟩ ⟨73,false,40,(0,false)⟩ ⟨13,false,9,(2,false)⟩⟩)) else
 (if k < 11 then
 (if k < 10 then
 ⟨eight 15 14 24 23 17 16 28 27, six ⟨16,true,7,(0,true)⟩ ⟨76,false,43,(0,false)⟩ ⟨14,true,3,(1,true)⟩ ⟨15,true,5,(0,true)⟩ ⟨13,true,8,(2,true)⟩ ⟨75,false,42,(0,false)⟩⟩ else
 ⟨eight 6 7 32 33 2 3 30 31, six ⟨23,false,14,(1,false)⟩ ⟨38,false,18,(0,true)⟩ ⟨17,true,0,(1,true)⟩ ⟨30,false,16,(1,false)⟩ ⟨18,false,11,(2,true)⟩ ⟨77,false,44,(0,false)⟩⟩) else
 (if k < 12 then
 ⟨eight 10 11 34 35 6 7 32 33, six ⟨27,false,15,(1,false)⟩ ⟨41,false,19,(0,true)⟩ ⟨19,true,1,(1,true)⟩ ⟨34,false,17,(1,false)⟩ ⟨78,false,45,(0,false)⟩ ⟨18,true,10,(2,false)⟩⟩ else
 ⟨eight 22 38 39 25 18 36 37 21, six ⟨20,true,4,(0,false)⟩ ⟨31,false,16,(1,true)⟩ ⟨24,false,14,(1,true)⟩ ⟨42,false,20,(1,true)⟩ ⟨21,false,13,(2,true)⟩ ⟨79,false,46,(0,false)⟩⟩)))) else
 (if k < 19 then
 (if k < 16 then
 (if k < 14 then
 ⟨eight 26 40 41 29 22 38 39 25, six ⟨22,true,5,(0,false)⟩ ⟨35,false,17,(1,true)⟩ ⟨28,false,15,(1,true)⟩ ⟨44,false,21,(1,true)⟩ ⟨80,false,47,(0,false)⟩ ⟨21,true,12,(2,false)⟩⟩ else
 (if k < 15 then
 ⟨eight 6 33 38 22 2 31 36 18, six ⟨25,true,6,(0,false)⟩ ⟨32,false,16,(0,false)⟩ ⟨23,true,10,(0,false)⟩ ⟨24,true,12,(1,false)⟩ ⟨26,false,15,(2,true)⟩ ⟨81,false,48,(0,false)⟩⟩ else
 ⟨eight 10 35 40 26 6 33 38 22, six ⟨29,true,7,(0,false)⟩ ⟨36,false,17,(0,false)⟩ ⟨27,true,11,(0,false)⟩ ⟨28,true,13,(1,false)⟩ ⟨82,false,49,(0,false)⟩ ⟨26,true,14,(2,false)⟩⟩)) else
 (if k < 17 then
 ⟨eight 33 32 39 38 31 30 37 36, six ⟨32,true,14,(0,true)⟩ ⟨51,false,24,(0,true)⟩ ⟨30,true,10,(1,true)⟩ ⟨31,true,12,(0,true)⟩ ⟨33,false,17,(2,true)⟩ ⟨83,false,50,(0,false)⟩⟩ else
 (if k < 18 then
 ⟨eight 35 34 41 40 33 32 39 38, six ⟨36,true,15,(0,true)⟩ ⟨56,false,25,(0,true)⟩ ⟨34,true,11,(1,true)⟩ ⟨35,true,13,(0,true)⟩ ⟨84,false,51,(0,false)⟩ ⟨33,true,16,(2,false)⟩⟩ else
 ⟨eight 0 3 30 42 4 7 32 43, six ⟨45,false,22,(1,false)⟩ ⟨38,true,10,(0,true)⟩ ⟨37,true,0,(0,false)⟩ ⟨50,false,24,(1,false)⟩ ⟨85,false,52,(0,false)⟩ ⟨39,false,19,(2,false)⟩⟩))) else
 (if k < 22 then
 (if k < 20 then
 ⟨eight 4 7 32 43 8 11 34 44, six ⟨48,false,23,(1,false)⟩ ⟨41,true,11,(0,true)⟩ ⟨40,true,1,(0,false)⟩ ⟨55,false,25,(1,false)⟩ ⟨39,true,18,(2,true)⟩ ⟨86,false,53,(0,false)⟩⟩ else
 (if k < 21 then
 ⟨eight 45 46 37 21 47 48 39 25, six ⟨88,false,55,(0,false)⟩ ⟨52,false,24,(1,true)⟩ ⟨46,false,22,(1,true)⟩ ⟨42,true,12,(1,true)⟩ ⟨87,false,54,(0,false)⟩ ⟨43,false,21,(2,false)⟩⟩ else
 ⟨eight 47 48 39 25 49 50 41 29, six ⟨90,false,57,(0,false)⟩ ⟨57,false,25,(1,true)⟩ ⟨49,false,23,(1,true)⟩ ⟨44,true,13,(1,true)⟩ ⟨43,true,20,(2,true)⟩ ⟨89,false,56,(0,false)⟩⟩)) else
 (if k < 24 then
 (if k < 23 then
 ⟨eight 0 42 46 45 4 43 48 47, six ⟨92,false,59,(0,false)⟩ ⟨53,false,24,(0,false)⟩ ⟨45,true,18,(0,false)⟩ ⟨46,true,20,(1,false)⟩ ⟨91,false,58,(0,false)⟩ ⟨47,false,23,(2,false)⟩⟩ else
 ⟨eight 4 43 48 47 8 44 50 49, six ⟨94,false,61,(0,false)⟩ ⟨58,false,25,(0,false)⟩ ⟨48,true,19,(0,false)⟩ ⟨49,true,21,(1,false)⟩ ⟨47,true,22,(2,true)⟩ ⟨93,false,60,(0,false)⟩⟩) else
 (if k < 25 then
 ⟨eight 42 30 37 46 43 32 39 48, six ⟨53,true,22,(0,true)⟩ ⟨51,true,16,(0,true)⟩ ⟨50,true,18,(1,true)⟩ ⟨52,true,20,(0,true)⟩ ⟨95,false,62,(0,false)⟩ ⟨54,false,25,(2,false)⟩⟩ else
 ⟨eight 43 32 39 48 44 34 41 50, six ⟨58,true,23,(0,true)⟩ ⟨56,true,17,(0,true)⟩ ⟨55,true,19,(1,true)⟩ ⟨57,true,21,(0,true)⟩ ⟨54,true,24,(2,true)⟩ ⟨96,false,63,(0,false)⟩⟩)))))

end HexMesh.Cone.Wing
