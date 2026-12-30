import Cone.Check

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def cells_3_7 (k : ℕ) : Box := (if k < 5 then
 (if k < 4 then
 ⟨eight 12 13 14 15 16 17 18 19, six ⟨110,false,43,(1,false)⟩ ⟨13,false,8,(1,false)⟩ ⟨7,false,5,(1,true)⟩ ⟨64,false,27,(1,false)⟩ ⟨2,true,2,(2,true)⟩ ⟨3,false,4,(2,false)⟩⟩ else
 ⟨eight 16 17 18 19 2 6 7 3, six ⟨113,false,44,(1,false)⟩ ⟨15,false,9,(1,false)⟩ ⟨8,false,5,(0,false)⟩ ⟨66,false,28,(1,false)⟩ ⟨3,true,3,(2,true)⟩ ⟨4,true,0,(1,true)⟩⟩) else
 (if k < 6 then
 ⟨eight 2 8 12 16 6 9 13 17, six ⟨8,true,4,(1,false)⟩ ⟨6,true,2,(1,false)⟩ ⟨5,true,1,(1,false)⟩ ⟨7,true,3,(1,false)⟩ ⟨139,false,54,(2,true)⟩ ⟨16,false,10,(2,false)⟩⟩ else
 ⟨eight 5 6 20 21 10 9 22 23, six ⟨28,false,16,(1,false)⟩ ⟨17,false,10,(1,false)⟩ ⟨9,true,1,(0,true)⟩ ⟨39,false,20,(1,false)⟩ ⟨235,false,85,(2,true)⟩ ⟨10,false,7,(2,false)⟩⟩))

def cells_10_14 (k : ℕ) : Box := (if k < 12 then
 (if k < 11 then
 ⟨eight 6 9 13 17 20 22 24 26, six ⟨20,true,9,(0,true)⟩ ⟨18,true,7,(0,true)⟩ ⟨17,true,6,(0,true)⟩ ⟨19,true,8,(0,true)⟩ ⟨16,true,5,(2,true)⟩ ⟨54,false,24,(2,false)⟩⟩ else
 ⟨eight 29 30 31 32 33 34 35 36, six ⟨67,false,29,(0,false)⟩ ⟨40,false,20,(1,true)⟩ ⟨29,false,16,(1,true)⟩ ⟨24,false,15,(1,false)⟩ ⟨244,false,89,(2,true)⟩ ⟨21,false,12,(2,false)⟩⟩) else
 (if k < 13 then
 ⟨eight 33 34 35 36 37 38 39 40, six ⟨69,false,30,(0,false)⟩ ⟨44,false,21,(1,true)⟩ ⟨32,false,17,(1,true)⟩ ⟨25,false,15,(0,true)⟩ ⟨21,true,11,(2,true)⟩ ⟨22,false,13,(2,false)⟩⟩ else
 ⟨eight 37 38 39 40 41 42 43 44, six ⟨71,false,31,(0,false)⟩ ⟨48,false,22,(1,true)⟩ ⟨35,false,18,(1,true)⟩ ⟨26,false,15,(1,true)⟩ ⟨22,true,12,(2,true)⟩ ⟨23,false,14,(2,false)⟩⟩))

def cells_17_21 (k : ℕ) : Box := (if k < 19 then
 (if k < 18 then
 ⟨eight 10 23 34 33 14 25 38 37, six ⟨80,false,34,(0,false)⟩ ⟨45,false,21,(0,false)⟩ ⟨31,true,7,(0,false)⟩ ⟨32,true,12,(1,false)⟩ ⟨30,true,16,(2,true)⟩ ⟨33,false,18,(2,false)⟩⟩ else
 ⟨eight 14 25 38 37 18 27 42 41, six ⟨84,false,35,(0,false)⟩ ⟨49,false,22,(0,false)⟩ ⟨34,true,8,(0,false)⟩ ⟨35,true,13,(1,false)⟩ ⟨33,true,17,(2,true)⟩ ⟨36,false,19,(2,false)⟩⟩) else
 (if k < 20 then
 ⟨eight 18 27 42 41 7 28 46 45, six ⟨88,false,36,(0,false)⟩ ⟨53,false,23,(0,false)⟩ ⟨37,true,9,(0,false)⟩ ⟨38,true,14,(1,false)⟩ ⟨36,true,18,(2,true)⟩ ⟨199,false,76,(2,false)⟩⟩ else
 ⟨eight 21 20 31 30 23 22 35 34, six ⟨41,true,16,(0,true)⟩ ⟨56,false,24,(1,false)⟩ ⟨39,true,6,(1,true)⟩ ⟨40,true,11,(0,true)⟩ ⟨273,false,97,(2,true)⟩ ⟨42,false,21,(2,false)⟩⟩))

def cells_21_25 (k : ℕ) : Box := (if k < 23 then
 (if k < 22 then
 ⟨eight 23 22 35 34 25 24 39 38, six ⟨45,true,17,(0,true)⟩ ⟨57,false,24,(0,true)⟩ ⟨43,true,7,(1,true)⟩ ⟨44,true,12,(0,true)⟩ ⟨42,true,20,(2,true)⟩ ⟨46,false,22,(2,false)⟩⟩ else
 ⟨eight 25 24 39 38 27 26 43 42, six ⟨49,true,18,(0,true)⟩ ⟨58,false,24,(1,true)⟩ ⟨47,true,8,(1,true)⟩ ⟨48,true,13,(0,true)⟩ ⟨46,true,21,(2,true)⟩ ⟨50,false,23,(2,false)⟩⟩) else
 (if k < 24 then
 ⟨eight 27 26 43 42 28 20 31 46, six ⟨53,true,19,(0,true)⟩ ⟨59,false,24,(0,false)⟩ ⟨51,true,9,(1,true)⟩ ⟨52,true,14,(0,true)⟩ ⟨50,true,22,(2,true)⟩ ⟨221,false,81,(2,false)⟩⟩ else
 ⟨eight 20 22 24 26 31 35 39 43, six ⟨59,true,23,(0,true)⟩ ⟨57,true,21,(0,true)⟩ ⟨56,true,20,(0,true)⟩ ⟨58,true,22,(0,true)⟩ ⟨54,true,10,(2,true)⟩ ⟨55,true,15,(2,false)⟩⟩))

def cells_25_29 (k : ℕ) : Box := (if k < 27 then
 (if k < 26 then
 ⟨eight 10 11 49 50 5 1 47 48, six ⟨74,false,33,(1,false)⟩ ⟨105,false,41,(0,true)⟩ ⟨60,true,1,(1,true)⟩ ⟨89,false,37,(1,false)⟩ ⟨61,false,26,(2,true)⟩ ⟨340,false,119,(0,false)⟩⟩ else
 ⟨eight 14 15 51 52 10 11 49 50, six ⟨78,false,34,(1,false)⟩ ⟨108,false,42,(0,true)⟩ ⟨62,true,2,(1,true)⟩ ⟨93,false,38,(1,false)⟩ ⟨63,false,27,(2,true)⟩ ⟨61,true,25,(2,false)⟩⟩) else
 (if k < 28 then
 ⟨eight 18 19 53 54 14 15 51 52, six ⟨82,false,35,(1,false)⟩ ⟨111,false,43,(0,true)⟩ ⟨64,true,3,(1,true)⟩ ⟨97,false,39,(1,false)⟩ ⟨65,false,28,(2,true)⟩ ⟨63,true,26,(2,false)⟩⟩ else
 ⟨eight 7 3 55 56 18 19 53 54, six ⟨86,false,36,(1,false)⟩ ⟨114,false,44,(0,true)⟩ ⟨66,true,4,(1,true)⟩ ⟨101,false,40,(1,false)⟩ ⟨172,false,64,(2,true)⟩ ⟨65,true,27,(2,false)⟩⟩))

def cells_32_36 (k : ℕ) : Box := (if k < 34 then
 (if k < 33 then
 ⟨eight 45 65 66 32 41 63 64 44, six ⟨73,true,14,(0,false)⟩ ⟨102,false,40,(1,true)⟩ ⟨87,false,36,(1,true)⟩ ⟨121,false,48,(1,true)⟩ ⟨181,false,68,(2,true)⟩ ⟨72,true,31,(2,false)⟩⟩ else
 ⟨eight 10 50 59 33 5 48 57 29, six ⟨76,true,16,(0,false)⟩ ⟨91,false,37,(0,false)⟩ ⟨74,true,25,(0,false)⟩ ⟨75,true,29,(1,false)⟩ ⟨77,false,34,(2,true)⟩ ⟨342,false,121,(0,false)⟩⟩) else
 (if k < 35 then
 ⟨eight 14 52 61 37 10 50 59 33, six ⟨80,true,17,(0,false)⟩ ⟨95,false,38,(0,false)⟩ ⟨78,true,26,(0,false)⟩ ⟨79,true,30,(1,false)⟩ ⟨81,false,35,(2,true)⟩ ⟨77,true,33,(2,false)⟩⟩ else
 ⟨eight 18 54 63 41 14 52 61 37, six ⟨84,true,18,(0,false)⟩ ⟨99,false,39,(0,false)⟩ ⟨82,true,27,(0,false)⟩ ⟨83,true,31,(1,false)⟩ ⟨85,false,36,(2,true)⟩ ⟨81,true,34,(2,false)⟩⟩))

def cells_39_43 (k : ℕ) : Box := (if k < 41 then
 (if k < 40 then
 ⟨eight 54 53 64 63 52 51 62 61, six ⟨99,true,35,(0,true)⟩ ⟨155,false,57,(0,true)⟩ ⟨97,true,27,(1,true)⟩ ⟨98,true,31,(0,true)⟩ ⟨100,false,40,(2,true)⟩ ⟨96,true,38,(2,false)⟩⟩ else
 ⟨eight 56 55 66 65 54 53 64 63, six ⟨103,true,36,(0,true)⟩ ⟨160,false,58,(0,true)⟩ ⟨101,true,28,(1,true)⟩ ⟨102,true,32,(0,true)⟩ ⟨209,false,78,(2,true)⟩ ⟨100,true,39,(2,false)⟩⟩) else
 (if k < 42 then
 ⟨eight 2 1 47 67 8 11 49 68, six ⟨127,false,50,(1,false)⟩ ⟨105,true,25,(0,true)⟩ ⟨104,true,1,(0,false)⟩ ⟨144,false,55,(1,false)⟩ ⟨344,false,123,(0,false)⟩ ⟨106,false,42,(2,false)⟩⟩ else
 ⟨eight 8 11 49 68 12 15 51 69, six ⟨130,false,51,(1,false)⟩ ⟨108,true,26,(0,true)⟩ ⟨107,true,2,(0,false)⟩ ⟨149,false,56,(1,false)⟩ ⟨106,true,41,(2,true)⟩ ⟨109,false,43,(2,false)⟩⟩))

def cells_46_50 (k : ℕ) : Box := (if k < 48 then
 (if k < 47 then
 ⟨eight 74 75 60 36 76 77 62 40, six ⟨124,false,49,(0,true)⟩ ⟨151,false,56,(1,true)⟩ ⟨131,false,51,(1,true)⟩ ⟨117,true,30,(1,true)⟩ ⟨116,true,45,(2,true)⟩ ⟨118,false,47,(2,false)⟩⟩ else
 ⟨eight 76 77 62 40 78 79 64 44, six ⟨125,false,49,(1,true)⟩ ⟨156,false,57,(1,true)⟩ ⟨134,false,52,(1,true)⟩ ⟨119,true,31,(1,true)⟩ ⟨118,true,46,(2,true)⟩ ⟨120,false,48,(2,false)⟩⟩) else
 (if k < 49 then
 ⟨eight 78 79 64 44 72 80 66 32, six ⟨126,false,49,(0,false)⟩ ⟨161,false,58,(1,true)⟩ ⟨137,false,53,(1,true)⟩ ⟨121,true,32,(1,true)⟩ ⟨120,true,47,(2,true)⟩ ⟨347,false,126,(0,false)⟩⟩ else
 ⟨eight 32 36 40 44 72 74 76 78, six ⟨126,true,48,(0,false)⟩ ⟨124,true,46,(0,false)⟩ ⟨123,true,45,(0,false)⟩ ⟨125,true,47,(0,false)⟩ ⟨122,true,15,(2,true)⟩ ⟨138,false,54,(2,false)⟩⟩))

def cells_50_54 (k : ℕ) : Box := (if k < 52 then
 (if k < 51 then
 ⟨eight 2 67 73 72 8 68 75 74, six ⟨140,false,54,(1,false)⟩ ⟨147,false,55,(0,false)⟩ ⟨127,true,41,(0,false)⟩ ⟨128,true,45,(1,false)⟩ ⟨348,false,127,(0,false)⟩ ⟨129,false,51,(2,false)⟩⟩ else
 ⟨eight 8 68 75 74 12 69 77 76, six ⟨141,false,54,(0,true)⟩ ⟨152,false,56,(0,false)⟩ ⟨130,true,42,(0,false)⟩ ⟨131,true,46,(1,false)⟩ ⟨129,true,50,(2,true)⟩ ⟨132,false,52,(2,false)⟩⟩) else
 (if k < 53 then
 ⟨eight 12 69 77 76 16 70 79 78, six ⟨142,false,54,(1,true)⟩ ⟨157,false,57,(0,false)⟩ ⟨133,true,43,(0,false)⟩ ⟨134,true,47,(1,false)⟩ ⟨132,true,51,(2,true)⟩ ⟨135,false,53,(2,false)⟩⟩ else
 ⟨eight 16 70 79 78 2 71 80 72, six ⟨143,false,54,(0,false)⟩ ⟨162,false,58,(0,false)⟩ ⟨136,true,44,(0,false)⟩ ⟨137,true,48,(1,false)⟩ ⟨135,true,52,(2,true)⟩ ⟨349,false,128,(0,false)⟩⟩))

def cells_54_58 (k : ℕ) : Box := (if k < 56 then
 (if k < 55 then
 ⟨eight 72 74 76 78 2 8 12 16, six ⟨143,true,53,(0,false)⟩ ⟨141,true,51,(0,false)⟩ ⟨140,true,50,(0,false)⟩ ⟨142,true,52,(0,false)⟩ ⟨138,true,49,(2,true)⟩ ⟨139,true,5,(2,false)⟩⟩ else
 ⟨eight 67 47 58 73 68 49 60 75, six ⟨147,true,50,(0,true)⟩ ⟨145,true,37,(0,true)⟩ ⟨144,true,41,(1,true)⟩ ⟨146,true,45,(0,true)⟩ ⟨350,false,129,(0,false)⟩ ⟨148,false,56,(2,false)⟩⟩) else
 (if k < 57 then
 ⟨eight 68 49 60 75 69 51 62 77, six ⟨152,true,51,(0,true)⟩ ⟨150,true,38,(0,true)⟩ ⟨149,true,42,(1,true)⟩ ⟨151,true,46,(0,true)⟩ ⟨148,true,55,(2,true)⟩ ⟨153,false,57,(2,false)⟩⟩ else
 ⟨eight 69 51 62 77 70 53 64 79, six ⟨157,true,52,(0,true)⟩ ⟨155,true,39,(0,true)⟩ ⟨154,true,43,(1,true)⟩ ⟨156,true,47,(0,true)⟩ ⟨153,true,56,(2,true)⟩ ⟨158,false,58,(2,false)⟩⟩))

def cells_61_65 (k : ℕ) : Box := (if k < 63 then
 (if k < 62 then
 ⟨eight 85 86 87 88 89 90 91 92, six ⟨282,false,100,(1,false)⟩ ⟨177,false,66,(1,false)⟩ ⟨170,false,63,(1,true)⟩ ⟨232,false,84,(1,false)⟩ ⟨165,true,60,(2,true)⟩ ⟨166,false,62,(2,false)⟩⟩ else
 ⟨eight 89 90 91 92 4 7 6 5, six ⟨284,false,101,(1,false)⟩ ⟨180,false,67,(1,false)⟩ ⟨171,false,63,(0,false)⟩ ⟨236,false,85,(1,false)⟩ ⟨166,true,61,(2,true)⟩ ⟨167,true,0,(2,true)⟩⟩) else
 (if k < 64 then
 ⟨eight 4 81 85 89 7 82 86 90, six ⟨171,true,62,(1,false)⟩ ⟨169,true,60,(1,false)⟩ ⟨168,true,59,(1,false)⟩ ⟨170,true,61,(1,false)⟩ ⟨285,false,102,(2,true)⟩ ⟨203,false,77,(2,false)⟩⟩ else
 ⟨eight 82 83 93 94 7 3 55 56, six ⟨191,false,73,(1,false)⟩ ⟨227,false,82,(0,true)⟩ ⟨173,true,59,(0,true)⟩ ⟨210,false,78,(1,false)⟩ ⟨174,false,65,(2,true)⟩ ⟨172,true,28,(2,false)⟩⟩))

def cells_68_72 (k : ℕ) : Box := (if k < 70 then
 (if k < 69 then
 ⟨eight 99 100 101 102 45 65 66 32, six ⟨186,false,72,(1,false)⟩ ⟨211,false,78,(1,true)⟩ ⟨192,false,73,(1,true)⟩ ⟨238,false,86,(1,true)⟩ ⟨182,false,69,(2,true)⟩ ⟨181,true,32,(2,false)⟩⟩ else
 ⟨eight 103 104 105 106 99 100 101 102, six ⟨187,false,72,(0,true)⟩ ⟨215,false,79,(1,true)⟩ ⟨195,false,74,(1,true)⟩ ⟨240,false,87,(1,true)⟩ ⟨183,false,70,(2,true)⟩ ⟨182,true,68,(2,false)⟩⟩) else
 (if k < 71 then
 ⟨eight 107 108 109 110 103 104 105 106, six ⟨188,false,72,(1,true)⟩ ⟨219,false,80,(1,true)⟩ ⟨198,false,75,(1,true)⟩ ⟨242,false,88,(1,true)⟩ ⟨185,false,71,(2,true)⟩ ⟨183,true,69,(2,false)⟩⟩ else
 ⟨eight 45 46 31 32 107 108 109 110, six ⟨189,false,72,(0,false)⟩ ⟨224,false,81,(1,true)⟩ ⟨202,false,76,(1,true)⟩ ⟨245,false,89,(1,true)⟩ ⟨184,true,14,(2,true)⟩ ⟨185,true,70,(2,false)⟩⟩))

def cells_75_79 (k : ℕ) : Box := (if k < 77 then
 (if k < 76 then
 ⟨eight 90 98 108 107 86 96 104 103, six ⟨207,false,77,(1,true)⟩ ⟨220,false,80,(0,false)⟩ ⟨197,true,66,(0,false)⟩ ⟨198,true,70,(1,false)⟩ ⟨200,false,76,(2,true)⟩ ⟨196,true,74,(2,false)⟩⟩ else
 ⟨eight 7 28 46 45 90 98 108 107, six ⟨208,false,77,(0,false)⟩ ⟨225,false,81,(0,false)⟩ ⟨201,true,67,(0,false)⟩ ⟨202,true,71,(1,false)⟩ ⟨199,true,19,(2,true)⟩ ⟨200,true,75,(2,false)⟩⟩) else
 (if k < 78 then
 ⟨eight 7 82 86 90 45 99 103 107, six ⟨208,true,76,(0,false)⟩ ⟨206,true,74,(0,false)⟩ ⟨205,true,73,(0,false)⟩ ⟨207,true,75,(0,false)⟩ ⟨203,true,63,(2,true)⟩ ⟨204,true,72,(2,false)⟩⟩ else
 ⟨eight 94 93 101 100 56 55 66 65, six ⟨212,true,73,(0,true)⟩ ⟨259,false,94,(0,true)⟩ ⟨210,true,64,(1,true)⟩ ⟨211,true,68,(0,true)⟩ ⟨213,false,79,(2,true)⟩ ⟨209,true,40,(2,false)⟩⟩))

def cells_79_83 (k : ℕ) : Box := (if k < 81 then
 (if k < 80 then
 ⟨eight 96 95 105 104 94 93 101 100, six ⟨216,true,74,(0,true)⟩ ⟨264,false,95,(0,true)⟩ ⟨214,true,65,(1,true)⟩ ⟨215,true,69,(0,true)⟩ ⟨217,false,80,(2,true)⟩ ⟨213,true,78,(2,false)⟩⟩ else
 ⟨eight 98 97 109 108 96 95 105 104, six ⟨220,true,75,(0,true)⟩ ⟨269,false,96,(0,true)⟩ ⟨218,true,66,(1,true)⟩ ⟨219,true,70,(0,true)⟩ ⟨222,false,81,(2,true)⟩ ⟨217,true,79,(2,false)⟩⟩) else
 (if k < 82 then
 ⟨eight 28 20 31 46 98 97 109 108, six ⟨225,true,76,(0,true)⟩ ⟨275,false,97,(0,true)⟩ ⟨223,true,67,(1,true)⟩ ⟨224,true,71,(0,true)⟩ ⟨221,true,23,(2,true)⟩ ⟨222,true,80,(2,false)⟩⟩ else
 ⟨eight 0 3 55 111 84 83 93 112, six ⟨246,false,90,(1,false)⟩ ⟨227,true,64,(0,true)⟩ ⟨226,true,59,(1,true)⟩ ⟨258,false,94,(1,false)⟩ ⟨352,false,131,(0,false)⟩ ⟨228,false,83,(2,false)⟩⟩))

def cells_83_87 (k : ℕ) : Box := (if k < 85 then
 (if k < 84 then
 ⟨eight 84 83 93 112 88 87 95 113, six ⟨249,false,91,(1,false)⟩ ⟨230,true,65,(0,true)⟩ ⟨229,true,60,(1,true)⟩ ⟨263,false,95,(1,false)⟩ ⟨228,true,82,(2,true)⟩ ⟨231,false,84,(2,false)⟩⟩ else
 ⟨eight 88 87 95 113 92 91 97 114, six ⟨252,false,92,(1,false)⟩ ⟨233,true,66,(0,true)⟩ ⟨232,true,61,(1,true)⟩ ⟨268,false,96,(1,false)⟩ ⟨231,true,83,(2,true)⟩ ⟨234,false,85,(2,false)⟩⟩) else
 (if k < 86 then
 ⟨eight 92 91 97 114 5 6 20 21, six ⟨256,false,93,(1,false)⟩ ⟨237,true,67,(0,true)⟩ ⟨236,true,62,(1,true)⟩ ⟨274,false,97,(1,false)⟩ ⟨234,true,84,(2,true)⟩ ⟨235,true,6,(2,false)⟩⟩ else
 ⟨eight 115 116 66 32 117 118 101 102, six ⟨290,false,103,(0,false)⟩ ⟨260,false,94,(1,true)⟩ ⟨247,false,90,(1,true)⟩ ⟨238,true,68,(1,true)⟩ ⟨353,false,132,(0,false)⟩ ⟨239,false,87,(2,false)⟩⟩))

def cells_90_94 (k : ℕ) : Box := (if k < 92 then
 (if k < 91 then
 ⟨eight 0 111 116 115 84 112 118 117, six ⟨304,false,108,(0,false)⟩ ⟨261,false,94,(0,false)⟩ ⟨246,true,82,(0,false)⟩ ⟨247,true,86,(1,false)⟩ ⟨354,false,133,(0,false)⟩ ⟨248,false,91,(2,false)⟩⟩ else
 ⟨eight 84 112 118 117 88 113 120 119, six ⟨308,false,109,(0,false)⟩ ⟨266,false,95,(0,false)⟩ ⟨249,true,83,(0,false)⟩ ⟨250,true,87,(1,false)⟩ ⟨248,true,90,(2,true)⟩ ⟨251,false,92,(2,false)⟩⟩) else
 (if k < 93 then
 ⟨eight 88 113 120 119 92 114 122 121, six ⟨312,false,110,(0,false)⟩ ⟨271,false,96,(0,false)⟩ ⟨252,true,84,(0,false)⟩ ⟨253,true,88,(1,false)⟩ ⟨251,true,91,(2,true)⟩ ⟨254,false,93,(2,false)⟩⟩ else
 ⟨eight 92 114 122 121 5 21 30 29, six ⟨316,false,111,(0,false)⟩ ⟨277,false,97,(0,false)⟩ ⟨256,true,85,(0,false)⟩ ⟨257,true,89,(1,false)⟩ ⟨254,true,92,(2,true)⟩ ⟨255,true,16,(2,false)⟩⟩))

def cells_94_98 (k : ℕ) : Box := (if k < 96 then
 (if k < 95 then
 ⟨eight 111 55 66 116 112 93 101 118, six ⟨261,true,90,(0,true)⟩ ⟨259,true,78,(0,true)⟩ ⟨258,true,82,(1,true)⟩ ⟨260,true,86,(0,true)⟩ ⟨355,false,134,(0,false)⟩ ⟨262,false,95,(2,false)⟩⟩ else
 ⟨eight 112 93 101 118 113 95 105 120, six ⟨266,true,91,(0,true)⟩ ⟨264,true,79,(0,true)⟩ ⟨263,true,83,(1,true)⟩ ⟨265,true,87,(0,true)⟩ ⟨262,true,94,(2,true)⟩ ⟨267,false,96,(2,false)⟩⟩) else
 (if k < 97 then
 ⟨eight 113 95 105 120 114 97 109 122, six ⟨271,true,92,(0,true)⟩ ⟨269,true,80,(0,true)⟩ ⟨268,true,84,(1,true)⟩ ⟨270,true,88,(0,true)⟩ ⟨267,true,95,(2,true)⟩ ⟨272,false,97,(2,false)⟩⟩ else
 ⟨eight 114 97 109 122 21 20 31 30, six ⟨277,true,93,(0,true)⟩ ⟨275,true,81,(0,true)⟩ ⟨274,true,85,(1,true)⟩ ⟨276,true,89,(0,true)⟩ ⟨272,true,96,(2,true)⟩ ⟨273,true,20,(2,false)⟩⟩))

def cells_98_102 (k : ℕ) : Box := (if k < 100 then
 (if k < 99 then
 ⟨eight 84 81 125 126 0 4 123 124, six ⟨302,false,108,(1,false)⟩ ⟨286,false,102,(1,false)⟩ ⟨278,true,59,(0,false)⟩ ⟨317,false,112,(1,false)⟩ ⟨279,false,99,(2,true)⟩ ⟨356,false,135,(0,false)⟩⟩ else
 ⟨eight 88 85 127 128 84 81 125 126, six ⟨306,false,109,(1,false)⟩ ⟨287,false,102,(0,true)⟩ ⟨280,true,60,(0,false)⟩ ⟨321,false,113,(1,false)⟩ ⟨281,false,100,(2,true)⟩ ⟨279,true,98,(2,false)⟩⟩) else
 (if k < 101 then
 ⟨eight 92 89 129 130 88 85 127 128, six ⟨310,false,110,(1,false)⟩ ⟨288,false,102,(1,true)⟩ ⟨282,true,61,(0,false)⟩ ⟨325,false,114,(1,false)⟩ ⟨283,false,101,(2,true)⟩ ⟨281,true,99,(2,false)⟩⟩ else
 ⟨eight 5 4 123 131 92 89 129 130, six ⟨314,false,111,(1,false)⟩ ⟨289,false,102,(0,false)⟩ ⟨284,true,62,(0,false)⟩ ⟨329,false,115,(1,false)⟩ ⟨357,false,136,(0,false)⟩ ⟨283,true,100,(2,false)⟩⟩))

def cells_105_109 (k : ℕ) : Box := (if k < 107 then
 (if k < 106 then
 ⟨eight 121 138 139 110 119 136 137 106, six ⟨294,true,88,(0,false)⟩ ⟨326,false,114,(1,true)⟩ ⟨311,false,110,(1,true)⟩ ⟨300,false,107,(1,true)⟩ ⟨295,false,106,(2,true)⟩ ⟨293,true,104,(2,false)⟩⟩ else
 ⟨eight 29 140 133 32 121 138 139 110, six ⟨296,true,89,(0,false)⟩ ⟨330,false,115,(1,true)⟩ ⟨315,false,111,(1,true)⟩ ⟨301,false,107,(0,false)⟩ ⟨359,false,138,(0,false)⟩ ⟨295,true,105,(2,false)⟩⟩) else
 (if k < 108 then
 ⟨eight 32 102 106 110 133 135 137 139, six ⟨301,true,106,(1,true)⟩ ⟨299,true,104,(1,true)⟩ ⟨298,true,103,(1,true)⟩ ⟨300,true,105,(1,true)⟩ ⟨297,true,72,(2,true)⟩ ⟨332,false,116,(2,false)⟩⟩ else
 ⟨eight 84 126 134 117 0 124 132 115, six ⟨304,true,90,(0,false)⟩ ⟨319,false,112,(0,false)⟩ ⟨302,true,98,(0,false)⟩ ⟨303,true,103,(1,false)⟩ ⟨305,false,109,(2,true)⟩ ⟨360,false,139,(0,false)⟩⟩))

def cells_109_113 (k : ℕ) : Box := (if k < 111 then
 (if k < 110 then
 ⟨eight 88 128 136 119 84 126 134 117, six ⟨308,true,91,(0,false)⟩ ⟨323,false,113,(0,false)⟩ ⟨306,true,99,(0,false)⟩ ⟨307,true,104,(1,false)⟩ ⟨309,false,110,(2,true)⟩ ⟨305,true,108,(2,false)⟩⟩ else
 ⟨eight 92 130 138 121 88 128 136 119, six ⟨312,true,92,(0,false)⟩ ⟨327,false,114,(0,false)⟩ ⟨310,true,100,(0,false)⟩ ⟨311,true,105,(1,false)⟩ ⟨313,false,111,(2,true)⟩ ⟨309,true,109,(2,false)⟩⟩) else
 (if k < 112 then
 ⟨eight 5 131 140 29 92 130 138 121, six ⟨316,true,93,(0,false)⟩ ⟨331,false,115,(0,false)⟩ ⟨314,true,101,(0,false)⟩ ⟨315,true,106,(1,false)⟩ ⟨361,false,140,(0,false)⟩ ⟨313,true,110,(2,false)⟩⟩ else
 ⟨eight 126 125 135 134 124 123 133 132, six ⟨319,true,108,(0,true)⟩ ⟨334,false,116,(1,false)⟩ ⟨317,true,98,(1,true)⟩ ⟨318,true,103,(0,true)⟩ ⟨320,false,113,(2,true)⟩ ⟨362,false,141,(0,false)⟩⟩))

def cells_113_117 (k : ℕ) : Box := (if k < 115 then
 (if k < 114 then
 ⟨eight 128 127 137 136 126 125 135 134, six ⟨323,true,109,(0,true)⟩ ⟨335,false,116,(0,true)⟩ ⟨321,true,99,(1,true)⟩ ⟨322,true,104,(0,true)⟩ ⟨324,false,114,(2,true)⟩ ⟨320,true,112,(2,false)⟩⟩ else
 ⟨eight 130 129 139 138 128 127 137 136, six ⟨327,true,110,(0,true)⟩ ⟨336,false,116,(1,true)⟩ ⟨325,true,100,(1,true)⟩ ⟨326,true,105,(0,true)⟩ ⟨328,false,115,(2,true)⟩ ⟨324,true,113,(2,false)⟩⟩) else
 (if k < 116 then
 ⟨eight 131 123 133 140 130 129 139 138, six ⟨331,true,111,(0,true)⟩ ⟨337,false,116,(0,false)⟩ ⟨329,true,101,(1,true)⟩ ⟨330,true,106,(0,true)⟩ ⟨363,false,142,(0,false)⟩ ⟨328,true,114,(2,false)⟩⟩ else
 ⟨eight 133 135 137 139 123 125 127 129, six ⟨337,true,115,(0,true)⟩ ⟨335,true,113,(0,true)⟩ ⟨334,true,112,(0,true)⟩ ⟨336,true,114,(0,true)⟩ ⟨332,true,107,(2,true)⟩ ⟨333,true,102,(2,false)⟩⟩))

def cells (k : ℕ) : Box := (if k < 58 then
 (if k < 29 then
 (if k < 14 then
 (if k < 7 then
 (if k < 3 then
 (if k < 1 then
 ⟨eight 0 1 2 3 4 5 6 7, six ⟨163,false,59,(2,false)⟩ ⟨0,false,1,(2,false)⟩ ⟨339,false,118,(0,false)⟩ ⟨4,false,4,(2,true)⟩ ⟨338,false,117,(0,false)⟩ ⟨167,false,62,(2,true)⟩⟩ else
 (if k < 2 then
 ⟨eight 2 6 5 1 8 9 10 11, six ⟨104,false,41,(1,false)⟩ ⟨9,false,6,(1,false)⟩ ⟨5,false,5,(1,false)⟩ ⟨60,false,25,(1,false)⟩ ⟨0,true,0,(0,true)⟩ ⟨1,false,2,(2,false)⟩⟩ else
 ⟨eight 8 9 10 11 12 13 14 15, six ⟨107,false,42,(1,false)⟩ ⟨11,false,7,(1,false)⟩ ⟨6,false,5,(0,true)⟩ ⟨62,false,26,(1,false)⟩ ⟨1,true,1,(2,true)⟩ ⟨2,false,3,(2,false)⟩⟩)) else
 cells_3_7 k) else
 (if k < 10 then
 (if k < 8 then
 ⟨eight 10 9 22 23 14 13 24 25, six ⟨31,false,17,(1,false)⟩ ⟨18,false,10,(0,true)⟩ ⟨11,true,2,(0,true)⟩ ⟨43,false,21,(1,false)⟩ ⟨10,true,6,(2,true)⟩ ⟨12,false,8,(2,false)⟩⟩ else
 (if k < 9 then
 ⟨eight 14 13 24 25 18 17 26 27, six ⟨34,false,18,(1,false)⟩ ⟨19,false,10,(1,true)⟩ ⟨13,true,3,(0,true)⟩ ⟨47,false,22,(1,false)⟩ ⟨12,true,7,(2,true)⟩ ⟨14,false,9,(2,false)⟩⟩ else
 ⟨eight 18 17 26 27 7 6 20 28, six ⟨37,false,19,(1,false)⟩ ⟨20,false,10,(0,false)⟩ ⟨15,true,4,(0,true)⟩ ⟨51,false,23,(1,false)⟩ ⟨14,true,8,(2,true)⟩ ⟨178,false,67,(2,false)⟩⟩)) else
 cells_10_14 k)) else
 (if k < 21 then
 (if k < 17 then
 (if k < 15 then
 ⟨eight 41 42 43 44 45 46 31 32, six ⟨73,false,32,(0,false)⟩ ⟨52,false,23,(1,true)⟩ ⟨38,false,19,(1,true)⟩ ⟨27,false,15,(0,false)⟩ ⟨23,true,13,(2,true)⟩ ⟨184,false,71,(2,false)⟩⟩ else
 (if k < 16 then
 ⟨eight 31 35 39 43 32 36 40 44, six ⟨27,true,14,(1,true)⟩ ⟨25,true,12,(1,true)⟩ ⟨24,true,11,(1,true)⟩ ⟨26,true,13,(1,true)⟩ ⟨55,false,24,(2,true)⟩ ⟨122,false,49,(2,false)⟩⟩ else
 ⟨eight 5 21 30 29 10 23 34 33, six ⟨76,false,33,(0,false)⟩ ⟨41,false,20,(0,false)⟩ ⟨28,true,6,(0,false)⟩ ⟨29,true,11,(1,false)⟩ ⟨255,false,93,(2,true)⟩ ⟨30,false,17,(2,false)⟩⟩)) else
 cells_17_21 k) else
 (if k < 25 then
 cells_21_25 k else
 cells_25_29 k))) else
 (if k < 43 then
 (if k < 36 then
 (if k < 32 then
 (if k < 30 then
 ⟨eight 33 59 60 36 29 57 58 32, six ⟨67,true,11,(0,false)⟩ ⟨90,false,37,(1,true)⟩ ⟨75,false,33,(1,true)⟩ ⟨115,false,45,(1,true)⟩ ⟨68,false,30,(2,true)⟩ ⟨341,false,120,(0,false)⟩⟩ else
 (if k < 31 then
 ⟨eight 37 61 62 40 33 59 60 36, six ⟨69,true,12,(0,false)⟩ ⟨94,false,38,(1,true)⟩ ⟨79,false,34,(1,true)⟩ ⟨117,false,46,(1,true)⟩ ⟨70,false,31,(2,true)⟩ ⟨68,true,29,(2,false)⟩⟩ else
 ⟨eight 41 63 64 44 37 61 62 40, six ⟨71,true,13,(0,false)⟩ ⟨98,false,39,(1,true)⟩ ⟨83,false,35,(1,true)⟩ ⟨119,false,47,(1,true)⟩ ⟨72,false,32,(2,true)⟩ ⟨70,true,30,(2,false)⟩⟩)) else
 cells_32_36 k) else
 (if k < 39 then
 (if k < 37 then
 ⟨eight 7 56 65 45 18 54 63 41, six ⟨88,true,19,(0,false)⟩ ⟨103,false,40,(0,false)⟩ ⟨86,true,28,(0,false)⟩ ⟨87,true,32,(1,false)⟩ ⟨190,false,73,(2,true)⟩ ⟨85,true,35,(2,false)⟩⟩ else
 (if k < 38 then
 ⟨eight 50 49 60 59 48 47 58 57, six ⟨91,true,33,(0,true)⟩ ⟨145,false,55,(0,true)⟩ ⟨89,true,25,(1,true)⟩ ⟨90,true,29,(0,true)⟩ ⟨92,false,38,(2,true)⟩ ⟨343,false,122,(0,false)⟩⟩ else
 ⟨eight 52 51 62 61 50 49 60 59, six ⟨95,true,34,(0,true)⟩ ⟨150,false,56,(0,true)⟩ ⟨93,true,26,(1,true)⟩ ⟨94,true,30,(0,true)⟩ ⟨96,false,39,(2,true)⟩ ⟨92,true,37,(2,false)⟩⟩)) else
 cells_39_43 k)) else
 (if k < 50 then
 (if k < 46 then
 (if k < 44 then
 ⟨eight 12 15 51 69 16 19 53 70, six ⟨133,false,52,(1,false)⟩ ⟨111,true,27,(0,true)⟩ ⟨110,true,3,(0,false)⟩ ⟨154,false,57,(1,false)⟩ ⟨109,true,42,(2,true)⟩ ⟨112,false,44,(2,false)⟩⟩ else
 (if k < 45 then
 ⟨eight 16 19 53 70 2 3 55 71, six ⟨136,false,53,(1,false)⟩ ⟨114,true,28,(0,true)⟩ ⟨113,true,4,(0,false)⟩ ⟨159,false,58,(1,false)⟩ ⟨112,true,43,(2,true)⟩ ⟨345,false,124,(0,false)⟩⟩ else
 ⟨eight 72 73 58 32 74 75 60 36, six ⟨123,false,49,(1,false)⟩ ⟨146,false,55,(1,true)⟩ ⟨128,false,50,(1,true)⟩ ⟨115,true,29,(1,true)⟩ ⟨346,false,125,(0,false)⟩ ⟨116,false,46,(2,false)⟩⟩)) else
 cells_46_50 k) else
 (if k < 54 then
 cells_50_54 k else
 cells_54_58 k)))) else
 (if k < 87 then
 (if k < 72 then
 (if k < 65 then
 (if k < 61 then
 (if k < 59 then
 ⟨eight 70 53 64 79 71 55 66 80, six ⟨162,true,53,(0,true)⟩ ⟨160,true,40,(0,true)⟩ ⟨159,true,44,(1,true)⟩ ⟨161,true,48,(0,true)⟩ ⟨158,true,57,(2,true)⟩ ⟨351,false,130,(0,false)⟩⟩ else
 (if k < 60 then
 ⟨eight 4 7 3 0 81 82 83 84, six ⟨278,false,98,(1,false)⟩ ⟨173,false,64,(1,false)⟩ ⟨168,false,63,(1,false)⟩ ⟨226,false,82,(1,false)⟩ ⟨163,true,0,(0,false)⟩ ⟨164,false,60,(2,false)⟩⟩ else
 ⟨eight 81 82 83 84 85 86 87 88, six ⟨280,false,99,(1,false)⟩ ⟨175,false,65,(1,false)⟩ ⟨169,false,63,(0,true)⟩ ⟨229,false,83,(1,false)⟩ ⟨164,true,59,(2,true)⟩ ⟨165,false,61,(2,false)⟩⟩)) else
 cells_61_65 k) else
 (if k < 68 then
 (if k < 66 then
 ⟨eight 86 87 95 96 82 83 93 94, six ⟨194,false,74,(1,false)⟩ ⟨230,false,83,(0,true)⟩ ⟨175,true,60,(0,true)⟩ ⟨214,false,79,(1,false)⟩ ⟨176,false,66,(2,true)⟩ ⟨174,true,64,(2,false)⟩⟩ else
 (if k < 67 then
 ⟨eight 90 91 97 98 86 87 95 96, six ⟨197,false,75,(1,false)⟩ ⟨233,false,84,(0,true)⟩ ⟨177,true,61,(0,true)⟩ ⟨218,false,80,(1,false)⟩ ⟨179,false,67,(2,true)⟩ ⟨176,true,65,(2,false)⟩⟩ else
 ⟨eight 7 6 20 28 90 91 97 98, six ⟨201,false,76,(1,false)⟩ ⟨237,false,85,(0,true)⟩ ⟨180,true,62,(0,true)⟩ ⟨223,false,81,(1,false)⟩ ⟨178,true,9,(2,true)⟩ ⟨179,true,66,(2,false)⟩⟩)) else
 cells_68_72 k)) else
 (if k < 79 then
 (if k < 75 then
 (if k < 73 then
 ⟨eight 45 99 103 107 32 102 106 110, six ⟨189,true,71,(0,false)⟩ ⟨187,true,69,(0,false)⟩ ⟨186,true,68,(0,false)⟩ ⟨188,true,70,(0,false)⟩ ⟨204,false,77,(2,true)⟩ ⟨297,false,107,(2,false)⟩⟩ else
 (if k < 74 then
 ⟨eight 82 94 100 99 7 56 65 45, six ⟨205,false,77,(1,false)⟩ ⟨212,false,78,(0,false)⟩ ⟨191,true,64,(0,false)⟩ ⟨192,true,68,(1,false)⟩ ⟨193,false,74,(2,true)⟩ ⟨190,true,36,(2,false)⟩⟩ else
 ⟨eight 86 96 104 103 82 94 100 99, six ⟨206,false,77,(0,true)⟩ ⟨216,false,79,(0,false)⟩ ⟨194,true,65,(0,false)⟩ ⟨195,true,69,(1,false)⟩ ⟨196,false,75,(2,true)⟩ ⟨193,true,73,(2,false)⟩⟩)) else
 cells_75_79 k) else
 (if k < 83 then
 cells_79_83 k else
 cells_83_87 k))) else
 (if k < 102 then
 (if k < 94 then
 (if k < 90 then
 (if k < 88 then
 ⟨eight 117 118 101 102 119 120 105 106, six ⟨292,false,104,(0,false)⟩ ⟨265,false,95,(1,true)⟩ ⟨250,false,91,(1,true)⟩ ⟨240,true,69,(1,true)⟩ ⟨239,true,86,(2,true)⟩ ⟨241,false,88,(2,false)⟩⟩ else
 (if k < 89 then
 ⟨eight 119 120 105 106 121 122 109 110, six ⟨294,false,105,(0,false)⟩ ⟨270,false,96,(1,true)⟩ ⟨253,false,92,(1,true)⟩ ⟨242,true,70,(1,true)⟩ ⟨241,true,87,(2,true)⟩ ⟨243,false,89,(2,false)⟩⟩ else
 ⟨eight 121 122 109 110 29 30 31 32, six ⟨296,false,106,(0,false)⟩ ⟨276,false,97,(1,true)⟩ ⟨257,false,93,(1,true)⟩ ⟨245,true,71,(1,true)⟩ ⟨243,true,88,(2,true)⟩ ⟨244,true,11,(2,false)⟩⟩)) else
 cells_90_94 k) else
 (if k < 98 then
 cells_94_98 k else
 cells_98_102 k)) else
 (if k < 109 then
 (if k < 105 then
 (if k < 103 then
 ⟨eight 123 125 127 129 4 81 85 89, six ⟨289,true,101,(0,true)⟩ ⟨287,true,99,(0,true)⟩ ⟨286,true,98,(0,true)⟩ ⟨288,true,100,(0,true)⟩ ⟨333,false,116,(2,true)⟩ ⟨285,true,63,(2,false)⟩⟩ else
 (if k < 104 then
 ⟨eight 117 134 135 102 115 132 133 32, six ⟨290,true,86,(0,false)⟩ ⟨318,false,112,(1,true)⟩ ⟨303,false,108,(1,true)⟩ ⟨298,false,107,(1,false)⟩ ⟨291,false,104,(2,true)⟩ ⟨358,false,137,(0,false)⟩⟩ else
 ⟨eight 119 136 137 106 117 134 135 102, six ⟨292,true,87,(0,false)⟩ ⟨322,false,113,(1,true)⟩ ⟨307,false,109,(1,true)⟩ ⟨299,false,107,(0,true)⟩ ⟨293,false,105,(2,true)⟩ ⟨291,true,103,(2,false)⟩⟩)) else
 cells_105_109 k) else
 (if k < 113 then
 cells_109_113 k else
 cells_113_117 k)))))

end HexMesh.Cone.PlainCore
