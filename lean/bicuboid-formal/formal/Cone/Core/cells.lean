import Cone.Check

namespace HexMesh.Cone.Core
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def cells_9_13 (k : ℕ) : Box := (if k < 11 then
 (if k < 10 then
 ⟨eight 6 9 13 17 26 20 22 24, six ⟨17,true,8,(0,true)⟩ ⟨15,true,6,(0,true)⟩ ⟨167,false,63,(0,true)⟩ ⟨16,true,7,(0,true)⟩ ⟨14,true,5,(2,true)⟩ ⟨42,false,20,(2,false)⟩⟩ else
 ⟨eight 28 29 30 31 32 33 34 35, six ⟨55,false,26,(0,false)⟩ ⟨32,false,17,(1,true)⟩ ⟨24,false,14,(1,true)⟩ ⟨20,false,13,(0,true)⟩ ⟨228,false,83,(2,true)⟩ ⟨18,false,11,(2,false)⟩⟩) else
 (if k < 12 then
 ⟨eight 32 33 34 35 36 37 38 39, six ⟨57,false,27,(0,false)⟩ ⟨36,false,18,(1,true)⟩ ⟨27,false,15,(1,true)⟩ ⟨21,false,13,(1,true)⟩ ⟨18,true,10,(2,true)⟩ ⟨19,false,12,(2,false)⟩⟩ else
 ⟨eight 36 37 38 39 40 41 42 43, six ⟨59,false,28,(0,false)⟩ ⟨40,false,19,(1,true)⟩ ⟨30,false,16,(1,true)⟩ ⟨22,false,13,(0,false)⟩ ⟨19,true,11,(2,true)⟩ ⟨171,false,67,(2,false)⟩⟩))

def cells_16_20 (k : ℕ) : Box := (if k < 18 then
 (if k < 17 then
 ⟨eight 18 25 37 36 7 27 41 40, six ⟨73,false,32,(0,false)⟩ ⟨41,false,19,(0,false)⟩ ⟨29,true,8,(0,false)⟩ ⟨30,true,12,(1,false)⟩ ⟨28,true,15,(2,true)⟩ ⟨187,false,72,(2,false)⟩⟩ else
 ⟨eight 21 20 30 29 23 22 34 33, six ⟨33,true,14,(0,true)⟩ ⟨44,false,20,(0,true)⟩ ⟨31,true,6,(1,true)⟩ ⟨32,true,10,(0,true)⟩ ⟨249,false,89,(2,true)⟩ ⟨34,false,18,(2,false)⟩⟩) else
 (if k < 19 then
 ⟨eight 23 22 34 33 25 24 38 37, six ⟨37,true,15,(0,true)⟩ ⟨45,false,20,(1,true)⟩ ⟨35,true,7,(1,true)⟩ ⟨36,true,11,(0,true)⟩ ⟨34,true,17,(2,true)⟩ ⟨38,false,19,(2,false)⟩⟩ else
 ⟨eight 25 24 38 37 27 26 42 41, six ⟨41,true,16,(0,true)⟩ ⟨46,false,20,(0,false)⟩ ⟨39,true,8,(1,true)⟩ ⟨40,true,12,(0,true)⟩ ⟨38,true,18,(2,true)⟩ ⟨209,false,77,(2,false)⟩⟩))

def cells_23_27 (k : ℕ) : Box := (if k < 25 then
 (if k < 24 then
 ⟨eight 18 19 50 51 14 15 48 49, six ⟨67,false,31,(1,false)⟩ ⟨96,false,39,(0,true)⟩ ⟨51,true,3,(1,true)⟩ ⟨82,false,35,(1,false)⟩ ⟨52,false,24,(2,true)⟩ ⟨50,true,22,(2,false)⟩⟩ else
 ⟨eight 7 3 52 53 18 19 50 51, six ⟨71,false,32,(1,false)⟩ ⟨99,false,40,(0,true)⟩ ⟨53,true,4,(1,true)⟩ ⟨86,false,36,(1,false)⟩ ⟨158,false,60,(2,true)⟩ ⟨52,true,23,(2,false)⟩⟩) else
 (if k < 26 then
 ⟨eight 28 57 58 31 54 55 56 43, six ⟨272,false,98,(0,false)⟩ ⟨75,false,33,(1,true)⟩ ⟨61,false,29,(1,true)⟩ ⟨100,false,41,(1,true)⟩ ⟨54,false,26,(2,true)⟩ ⟨317,false,112,(0,false)⟩⟩ else
 ⟨eight 32 59 60 35 28 57 58 31, six ⟨55,true,10,(0,false)⟩ ⟨79,false,34,(1,true)⟩ ⟨64,false,30,(1,true)⟩ ⟨102,false,42,(1,true)⟩ ⟨56,false,27,(2,true)⟩ ⟨54,true,25,(2,false)⟩⟩))

def cells_36_40 (k : ℕ) : Box := (if k < 38 then
 (if k < 37 then
 ⟨eight 53 52 64 63 51 50 62 61, six ⟨88,true,32,(0,true)⟩ ⟨145,false,54,(0,true)⟩ ⟨86,true,24,(1,true)⟩ ⟨87,true,28,(0,true)⟩ ⟨197,false,74,(2,true)⟩ ⟨85,true,35,(2,false)⟩⟩ else
 ⟨eight 2 1 44 65 8 11 46 66, six ⟨112,false,46,(1,false)⟩ ⟨90,true,21,(0,true)⟩ ⟨89,true,1,(0,false)⟩ ⟨129,false,51,(1,false)⟩ ⟨320,false,115,(0,false)⟩ ⟨91,false,38,(2,false)⟩⟩) else
 (if k < 39 then
 ⟨eight 8 11 46 66 12 15 48 67, six ⟨115,false,47,(1,false)⟩ ⟨93,true,22,(0,true)⟩ ⟨92,true,2,(0,false)⟩ ⟨134,false,52,(1,false)⟩ ⟨91,true,37,(2,true)⟩ ⟨94,false,39,(2,false)⟩⟩ else
 ⟨eight 12 15 48 67 16 19 50 68, six ⟨118,false,48,(1,false)⟩ ⟨96,true,23,(0,true)⟩ ⟨95,true,3,(0,false)⟩ ⟨139,false,53,(1,false)⟩ ⟨94,true,38,(2,true)⟩ ⟨97,false,40,(2,false)⟩⟩))

def cells_43_47 (k : ℕ) : Box := (if k < 45 then
 (if k < 44 then
 ⟨eight 74 75 60 35 76 77 62 39, six ⟨110,false,45,(1,true)⟩ ⟨141,false,53,(1,true)⟩ ⟨119,false,48,(1,true)⟩ ⟨104,true,27,(1,true)⟩ ⟨103,true,42,(2,true)⟩ ⟨105,false,44,(2,false)⟩⟩ else
 ⟨eight 76 77 62 39 70 78 64 43, six ⟨111,false,45,(0,false)⟩ ⟨146,false,54,(1,true)⟩ ⟨122,false,49,(1,true)⟩ ⟨106,true,28,(1,true)⟩ ⟨105,true,43,(2,true)⟩ ⟨323,false,118,(0,false)⟩⟩) else
 (if k < 46 then
 ⟨eight 43 31 35 39 70 72 74 76, six ⟨111,true,44,(0,false)⟩ ⟨109,true,42,(0,false)⟩ ⟨108,true,41,(0,false)⟩ ⟨110,true,43,(0,false)⟩ ⟨107,true,13,(2,true)⟩ ⟨123,false,50,(2,false)⟩⟩ else
 ⟨eight 2 65 71 70 8 66 73 72, six ⟨125,false,50,(1,false)⟩ ⟨132,false,51,(0,false)⟩ ⟨112,true,37,(0,false)⟩ ⟨113,true,41,(1,false)⟩ ⟨324,false,119,(0,false)⟩ ⟨114,false,47,(2,false)⟩⟩))

def cells_50_54 (k : ℕ) : Box := (if k < 52 then
 (if k < 51 then
 ⟨eight 70 72 74 76 2 8 12 16, six ⟨128,true,49,(0,false)⟩ ⟨126,true,47,(0,false)⟩ ⟨125,true,46,(0,false)⟩ ⟨127,true,48,(0,false)⟩ ⟨123,true,45,(2,true)⟩ ⟨124,true,5,(2,false)⟩⟩ else
 ⟨eight 65 44 56 71 66 46 58 73, six ⟨132,true,46,(0,true)⟩ ⟨130,true,33,(0,true)⟩ ⟨129,true,37,(1,true)⟩ ⟨131,true,41,(0,true)⟩ ⟨326,false,121,(0,false)⟩ ⟨133,false,52,(2,false)⟩⟩) else
 (if k < 53 then
 ⟨eight 66 46 58 73 67 48 60 75, six ⟨137,true,47,(0,true)⟩ ⟨135,true,34,(0,true)⟩ ⟨134,true,38,(1,true)⟩ ⟨136,true,42,(0,true)⟩ ⟨133,true,51,(2,true)⟩ ⟨138,false,53,(2,false)⟩⟩ else
 ⟨eight 67 48 60 75 68 50 62 77, six ⟨142,true,48,(0,true)⟩ ⟨140,true,35,(0,true)⟩ ⟨139,true,39,(1,true)⟩ ⟨141,true,43,(0,true)⟩ ⟨138,true,52,(2,true)⟩ ⟨143,false,54,(2,false)⟩⟩))

def cells_63_67 (k : ℕ) : Box := (if k < 65 then
 (if k < 64 then
 ⟨eight 7 6 26 27 88 9 20 93, six ⟨189,false,72,(1,false)⟩ ⟨167,true,9,(1,false)⟩ ⟨166,true,58,(0,true)⟩ ⟨211,false,77,(1,false)⟩ ⟨164,true,8,(2,true)⟩ ⟨165,true,62,(2,false)⟩⟩ else
 ⟨eight 94 95 96 97 40 63 64 43, six ⟨174,false,68,(1,false)⟩ ⟨199,false,74,(1,true)⟩ ⟨180,false,69,(1,true)⟩ ⟨224,false,81,(1,true)⟩ ⟨169,false,65,(2,true)⟩ ⟨168,true,28,(2,false)⟩⟩) else
 (if k < 66 then
 ⟨eight 98 99 100 101 94 95 96 97, six ⟨175,false,68,(0,true)⟩ ⟨203,false,75,(1,true)⟩ ⟨183,false,70,(1,true)⟩ ⟨226,false,82,(1,true)⟩ ⟨170,false,66,(2,true)⟩ ⟨169,true,64,(2,false)⟩⟩ else
 ⟨eight 102 103 30 31 98 99 100 101, six ⟨176,false,68,(1,true)⟩ ⟨207,false,76,(1,true)⟩ ⟨186,false,71,(1,true)⟩ ⟨229,false,83,(1,true)⟩ ⟨172,false,67,(2,true)⟩ ⟨170,true,65,(2,false)⟩⟩))

def cells_70_74 (k : ℕ) : Box := (if k < 72 then
 (if k < 71 then
 ⟨eight 84 92 99 98 80 90 95 94, six ⟨194,false,73,(0,true)⟩ ⟨204,false,75,(0,false)⟩ ⟨182,true,61,(0,false)⟩ ⟨183,true,65,(1,false)⟩ ⟨184,false,71,(2,true)⟩ ⟨181,true,69,(2,false)⟩⟩ else
 ⟨eight 88 93 103 102 84 92 99 98, six ⟨195,false,73,(1,true)⟩ ⟨208,false,76,(0,false)⟩ ⟨185,true,62,(0,false)⟩ ⟨186,true,66,(1,false)⟩ ⟨188,false,72,(2,true)⟩ ⟨184,true,70,(2,false)⟩⟩) else
 (if k < 73 then
 ⟨eight 7 27 41 40 88 93 103 102, six ⟨196,false,73,(0,false)⟩ ⟨214,false,77,(0,false)⟩ ⟨189,true,63,(0,false)⟩ ⟨190,true,67,(1,false)⟩ ⟨187,true,16,(2,true)⟩ ⟨188,true,71,(2,false)⟩⟩ else
 ⟨eight 7 80 84 88 40 94 98 102, six ⟨196,true,72,(0,false)⟩ ⟨194,true,70,(0,false)⟩ ⟨193,true,69,(0,false)⟩ ⟨195,true,71,(0,false)⟩ ⟨191,true,59,(2,true)⟩ ⟨192,true,68,(2,false)⟩⟩))

def cells_77_81 (k : ℕ) : Box := (if k < 79 then
 (if k < 78 then
 ⟨eight 27 26 42 41 93 20 30 103, six ⟨214,true,72,(0,true)⟩ ⟨212,true,20,(1,false)⟩ ⟨211,true,63,(1,true)⟩ ⟨213,true,67,(0,true)⟩ ⟨209,true,19,(2,true)⟩ ⟨210,true,76,(2,false)⟩⟩ else
 ⟨eight 0 3 52 104 82 81 89 105, six ⟨230,false,84,(1,false)⟩ ⟨216,true,60,(0,true)⟩ ⟨215,true,55,(1,true)⟩ ⟨239,false,87,(1,false)⟩ ⟨328,false,123,(0,false)⟩ ⟨217,false,79,(2,false)⟩⟩) else
 (if k < 80 then
 ⟨eight 82 81 89 105 86 85 91 106, six ⟨233,false,85,(1,false)⟩ ⟨219,true,61,(0,true)⟩ ⟨218,true,56,(1,true)⟩ ⟨244,false,88,(1,false)⟩ ⟨217,true,78,(2,true)⟩ ⟨220,false,80,(2,false)⟩⟩ else
 ⟨eight 86 85 91 106 10 9 20 21, six ⟨237,false,86,(1,false)⟩ ⟨223,true,62,(0,true)⟩ ⟨222,true,57,(1,true)⟩ ⟨250,false,89,(1,false)⟩ ⟨220,true,79,(2,true)⟩ ⟨221,true,6,(2,false)⟩⟩))

def cells_84_88 (k : ℕ) : Box := (if k < 86 then
 (if k < 85 then
 ⟨eight 0 104 108 107 82 105 110 109, six ⟨280,false,100,(0,false)⟩ ⟨242,false,87,(0,false)⟩ ⟨230,true,78,(0,false)⟩ ⟨231,true,81,(1,false)⟩ ⟨330,false,125,(0,false)⟩ ⟨232,false,85,(2,false)⟩⟩ else
 ⟨eight 82 105 110 109 86 106 112 111, six ⟨284,false,101,(0,false)⟩ ⟨247,false,88,(0,false)⟩ ⟨233,true,79,(0,false)⟩ ⟨234,true,82,(1,false)⟩ ⟨232,true,84,(2,true)⟩ ⟨235,false,86,(2,false)⟩⟩) else
 (if k < 87 then
 ⟨eight 86 106 112 111 10 21 29 28, six ⟨288,false,102,(0,false)⟩ ⟨253,false,89,(0,false)⟩ ⟨237,true,80,(0,false)⟩ ⟨238,true,83,(1,false)⟩ ⟨235,true,85,(2,true)⟩ ⟨236,true,14,(2,false)⟩⟩ else
 ⟨eight 104 52 64 108 105 89 96 110, six ⟨242,true,84,(0,true)⟩ ⟨240,true,74,(0,true)⟩ ⟨239,true,78,(1,true)⟩ ⟨241,true,81,(0,true)⟩ ⟨331,false,126,(0,false)⟩ ⟨243,false,88,(2,false)⟩⟩))

def cells_91_95 (k : ℕ) : Box := (if k < 93 then
 (if k < 92 then
 ⟨eight 86 83 117 118 82 79 115 116, six ⟨282,false,101,(1,false)⟩ ⟨263,false,94,(0,true)⟩ ⟨256,true,56,(0,false)⟩ ⟨297,false,105,(1,false)⟩ ⟨257,false,92,(2,true)⟩ ⟨255,true,90,(2,false)⟩⟩ else
 ⟨eight 10 87 119 120 86 83 117 118, six ⟨286,false,102,(1,false)⟩ ⟨264,false,94,(1,true)⟩ ⟨258,true,57,(0,false)⟩ ⟨301,false,106,(1,false)⟩ ⟨259,false,93,(2,true)⟩ ⟨257,true,91,(2,false)⟩⟩) else
 (if k < 94 then
 ⟨eight 5 4 113 121 10 87 119 120, six ⟨290,false,103,(1,false)⟩ ⟨265,false,94,(0,false)⟩ ⟨260,true,58,(0,false)⟩ ⟨305,false,107,(1,false)⟩ ⟨333,false,128,(0,false)⟩ ⟨259,true,92,(2,false)⟩⟩ else
 ⟨eight 113 115 117 119 4 79 83 87, six ⟨265,true,93,(0,true)⟩ ⟨263,true,91,(0,true)⟩ ⟨262,true,90,(0,true)⟩ ⟨264,true,92,(0,true)⟩ ⟨309,false,108,(2,true)⟩ ⟨261,true,59,(2,false)⟩⟩))

def cells_98_102 (k : ℕ) : Box := (if k < 100 then
 (if k < 99 then
 ⟨eight 54 130 123 43 28 128 129 31, six ⟨272,true,25,(0,false)⟩ ⟨306,false,107,(1,true)⟩ ⟨291,false,103,(1,true)⟩ ⟨277,false,99,(0,false)⟩ ⟨335,false,130,(0,false)⟩ ⟨271,true,97,(2,false)⟩⟩ else
 ⟨eight 43 97 101 31 123 125 127 129, six ⟨277,true,98,(1,true)⟩ ⟨275,true,96,(1,true)⟩ ⟨274,true,95,(1,true)⟩ ⟨276,true,97,(1,true)⟩ ⟨273,true,68,(2,true)⟩ ⟨308,false,108,(2,false)⟩⟩) else
 (if k < 101 then
 ⟨eight 82 116 124 109 0 114 122 107, six ⟨280,true,84,(0,false)⟩ ⟨295,false,104,(0,false)⟩ ⟨278,true,90,(0,false)⟩ ⟨279,true,95,(1,false)⟩ ⟨281,false,101,(2,true)⟩ ⟨336,false,131,(0,false)⟩⟩ else
 ⟨eight 86 118 126 111 82 116 124 109, six ⟨284,true,85,(0,false)⟩ ⟨299,false,105,(0,false)⟩ ⟨282,true,91,(0,false)⟩ ⟨283,true,96,(1,false)⟩ ⟨285,false,102,(2,true)⟩ ⟨281,true,100,(2,false)⟩⟩))

def cells_105_109 (k : ℕ) : Box := (if k < 107 then
 (if k < 106 then
 ⟨eight 118 117 127 126 116 115 125 124, six ⟨299,true,101,(0,true)⟩ ⟨311,false,108,(0,true)⟩ ⟨297,true,91,(1,true)⟩ ⟨298,true,96,(0,true)⟩ ⟨300,false,106,(2,true)⟩ ⟨296,true,104,(2,false)⟩⟩ else
 ⟨eight 120 119 129 128 118 117 127 126, six ⟨303,true,102,(0,true)⟩ ⟨312,false,108,(1,true)⟩ ⟨301,true,92,(1,true)⟩ ⟨302,true,97,(0,true)⟩ ⟨304,false,107,(2,true)⟩ ⟨300,true,105,(2,false)⟩⟩) else
 (if k < 108 then
 ⟨eight 121 113 123 130 120 119 129 128, six ⟨307,true,103,(0,true)⟩ ⟨313,false,108,(0,false)⟩ ⟨305,true,93,(1,true)⟩ ⟨306,true,98,(0,true)⟩ ⟨339,false,134,(0,false)⟩ ⟨304,true,106,(2,false)⟩⟩ else
 ⟨eight 123 125 127 129 113 115 117 119, six ⟨313,true,107,(0,true)⟩ ⟨311,true,105,(0,true)⟩ ⟨310,true,104,(0,true)⟩ ⟨312,true,106,(0,true)⟩ ⟨308,true,99,(2,true)⟩ ⟨309,true,94,(2,false)⟩⟩))

def cells (k : ℕ) : Box := (if k < 54 then
 (if k < 27 then
 (if k < 13 then
 (if k < 6 then
 (if k < 3 then
 (if k < 1 then
 ⟨eight 0 1 2 3 4 5 6 7, six ⟨148,false,55,(2,false)⟩ ⟨0,false,1,(2,false)⟩ ⟨315,false,110,(0,false)⟩ ⟨4,false,4,(2,true)⟩ ⟨314,false,109,(0,false)⟩ ⟨152,false,58,(2,true)⟩⟩ else
 (if k < 2 then
 ⟨eight 2 6 5 1 8 9 10 11, six ⟨89,false,37,(1,false)⟩ ⟨153,false,58,(1,true)⟩ ⟨5,false,5,(1,false)⟩ ⟨47,false,21,(1,false)⟩ ⟨0,true,0,(0,true)⟩ ⟨1,false,2,(2,false)⟩⟩ else
 ⟨eight 8 9 10 11 12 13 14 15, six ⟨92,false,38,(1,false)⟩ ⟨9,false,6,(1,false)⟩ ⟨6,false,5,(0,true)⟩ ⟨49,false,22,(1,false)⟩ ⟨1,true,1,(2,true)⟩ ⟨2,false,3,(2,false)⟩⟩)) else
 (if k < 4 then
 ⟨eight 12 13 14 15 16 17 18 19, six ⟨95,false,39,(1,false)⟩ ⟨11,false,7,(1,false)⟩ ⟨7,false,5,(1,true)⟩ ⟨51,false,23,(1,false)⟩ ⟨2,true,2,(2,true)⟩ ⟨3,false,4,(2,false)⟩⟩ else
 (if k < 5 then
 ⟨eight 16 17 18 19 2 6 7 3, six ⟨98,false,40,(1,false)⟩ ⟨13,false,8,(1,false)⟩ ⟨8,false,5,(0,false)⟩ ⟨53,false,24,(1,false)⟩ ⟨3,true,3,(2,true)⟩ ⟨4,true,0,(1,true)⟩⟩ else
 ⟨eight 2 8 12 16 6 9 13 17, six ⟨8,true,4,(1,false)⟩ ⟨6,true,2,(1,false)⟩ ⟨5,true,1,(1,false)⟩ ⟨7,true,3,(1,false)⟩ ⟨124,false,50,(2,true)⟩ ⟨14,false,9,(2,false)⟩⟩))) else
 (if k < 9 then
 (if k < 7 then
 ⟨eight 10 9 20 21 14 13 22 23, six ⟨23,false,14,(1,false)⟩ ⟨15,false,9,(0,true)⟩ ⟨9,true,2,(0,true)⟩ ⟨31,false,17,(1,false)⟩ ⟨221,false,80,(2,true)⟩ ⟨10,false,7,(2,false)⟩⟩ else
 (if k < 8 then
 ⟨eight 14 13 22 23 18 17 24 25, six ⟨26,false,15,(1,false)⟩ ⟨16,false,9,(1,true)⟩ ⟨11,true,3,(0,true)⟩ ⟨35,false,18,(1,false)⟩ ⟨10,true,6,(2,true)⟩ ⟨12,false,8,(2,false)⟩⟩ else
 ⟨eight 18 17 24 25 7 6 26 27, six ⟨29,false,16,(1,false)⟩ ⟨17,false,9,(0,false)⟩ ⟨13,true,4,(0,true)⟩ ⟨39,false,19,(1,false)⟩ ⟨12,true,7,(2,true)⟩ ⟨164,false,63,(2,false)⟩⟩)) else
 cells_9_13 k)) else
 (if k < 20 then
 (if k < 16 then
 (if k < 14 then
 ⟨eight 42 30 34 38 43 31 35 39, six ⟨22,true,12,(1,true)⟩ ⟨20,true,10,(1,true)⟩ ⟨173,false,67,(1,true)⟩ ⟨21,true,11,(1,true)⟩ ⟨43,false,20,(2,true)⟩ ⟨107,false,45,(2,false)⟩⟩ else
 (if k < 15 then
 ⟨eight 10 21 29 28 14 23 33 32, six ⟨65,false,30,(0,false)⟩ ⟨33,false,17,(0,false)⟩ ⟨23,true,6,(0,false)⟩ ⟨24,true,10,(1,false)⟩ ⟨236,false,86,(2,true)⟩ ⟨25,false,15,(2,false)⟩⟩ else
 ⟨eight 14 23 33 32 18 25 37 36, six ⟨69,false,31,(0,false)⟩ ⟨37,false,18,(0,false)⟩ ⟨26,true,7,(0,false)⟩ ⟨27,true,11,(1,false)⟩ ⟨25,true,14,(2,true)⟩ ⟨28,false,16,(2,false)⟩⟩)) else
 cells_16_20 k) else
 (if k < 23 then
 (if k < 21 then
 ⟨eight 26 20 22 24 42 30 34 38, six ⟨46,true,19,(0,true)⟩ ⟨44,true,17,(0,true)⟩ ⟨212,false,77,(0,true)⟩ ⟨45,true,18,(0,true)⟩ ⟨42,true,9,(2,true)⟩ ⟨43,true,13,(2,false)⟩⟩ else
 (if k < 22 then
 ⟨eight 10 11 46 47 5 1 44 45, six ⟨60,false,29,(1,false)⟩ ⟨90,false,37,(0,true)⟩ ⟨47,true,1,(1,true)⟩ ⟨74,false,33,(1,false)⟩ ⟨48,false,22,(2,true)⟩ ⟨316,false,111,(0,false)⟩⟩ else
 ⟨eight 14 15 48 49 10 11 46 47, six ⟨63,false,30,(1,false)⟩ ⟨93,false,38,(0,true)⟩ ⟨49,true,2,(1,true)⟩ ⟨78,false,34,(1,false)⟩ ⟨50,false,23,(2,true)⟩ ⟨48,true,21,(2,false)⟩⟩)) else
 cells_23_27 k))) else
 (if k < 40 then
 (if k < 33 then
 (if k < 30 then
 (if k < 28 then
 ⟨eight 36 61 62 39 32 59 60 35, six ⟨57,true,11,(0,false)⟩ ⟨83,false,35,(1,true)⟩ ⟨68,false,31,(1,true)⟩ ⟨104,false,43,(1,true)⟩ ⟨58,false,28,(2,true)⟩ ⟨56,true,26,(2,false)⟩⟩ else
 (if k < 29 then
 ⟨eight 40 63 64 43 36 61 62 39, six ⟨59,true,12,(0,false)⟩ ⟨87,false,36,(1,true)⟩ ⟨72,false,32,(1,true)⟩ ⟨106,false,44,(1,true)⟩ ⟨168,false,64,(2,true)⟩ ⟨58,true,27,(2,false)⟩⟩ else
 ⟨eight 10 47 57 28 5 45 55 54, six ⟨292,false,103,(0,false)⟩ ⟨76,false,33,(0,false)⟩ ⟨60,true,21,(0,false)⟩ ⟨61,true,25,(1,false)⟩ ⟨62,false,30,(2,true)⟩ ⟨318,false,113,(0,false)⟩⟩)) else
 (if k < 31 then
 ⟨eight 14 49 59 32 10 47 57 28, six ⟨65,true,14,(0,false)⟩ ⟨80,false,34,(0,false)⟩ ⟨63,true,22,(0,false)⟩ ⟨64,true,26,(1,false)⟩ ⟨66,false,31,(2,true)⟩ ⟨62,true,29,(2,false)⟩⟩ else
 (if k < 32 then
 ⟨eight 18 51 61 36 14 49 59 32, six ⟨69,true,15,(0,false)⟩ ⟨84,false,35,(0,false)⟩ ⟨67,true,23,(0,false)⟩ ⟨68,true,27,(1,false)⟩ ⟨70,false,32,(2,true)⟩ ⟨66,true,30,(2,false)⟩⟩ else
 ⟨eight 7 53 63 40 18 51 61 36, six ⟨73,true,16,(0,false)⟩ ⟨88,false,36,(0,false)⟩ ⟨71,true,24,(0,false)⟩ ⟨72,true,28,(1,false)⟩ ⟨178,false,69,(2,true)⟩ ⟨70,true,31,(2,false)⟩⟩))) else
 (if k < 36 then
 (if k < 34 then
 ⟨eight 47 46 58 57 45 44 56 55, six ⟨76,true,29,(0,true)⟩ ⟨130,false,51,(0,true)⟩ ⟨74,true,21,(1,true)⟩ ⟨75,true,25,(0,true)⟩ ⟨77,false,34,(2,true)⟩ ⟨319,false,114,(0,false)⟩⟩ else
 (if k < 35 then
 ⟨eight 49 48 60 59 47 46 58 57, six ⟨80,true,30,(0,true)⟩ ⟨135,false,52,(0,true)⟩ ⟨78,true,22,(1,true)⟩ ⟨79,true,26,(0,true)⟩ ⟨81,false,35,(2,true)⟩ ⟨77,true,33,(2,false)⟩⟩ else
 ⟨eight 51 50 62 61 49 48 60 59, six ⟨84,true,31,(0,true)⟩ ⟨140,false,53,(0,true)⟩ ⟨82,true,23,(1,true)⟩ ⟨83,true,27,(0,true)⟩ ⟨85,false,36,(2,true)⟩ ⟨81,true,34,(2,false)⟩⟩)) else
 cells_36_40 k)) else
 (if k < 47 then
 (if k < 43 then
 (if k < 41 then
 ⟨eight 16 19 50 68 2 3 52 69, six ⟨121,false,49,(1,false)⟩ ⟨99,true,24,(0,true)⟩ ⟨98,true,4,(0,false)⟩ ⟨144,false,54,(1,false)⟩ ⟨97,true,39,(2,true)⟩ ⟨321,false,116,(0,false)⟩⟩ else
 (if k < 42 then
 ⟨eight 70 71 56 43 72 73 58 31, six ⟨108,false,45,(1,false)⟩ ⟨131,false,51,(1,true)⟩ ⟨113,false,46,(1,true)⟩ ⟨100,true,25,(1,true)⟩ ⟨322,false,117,(0,false)⟩ ⟨101,false,42,(2,false)⟩⟩ else
 ⟨eight 72 73 58 31 74 75 60 35, six ⟨109,false,45,(0,true)⟩ ⟨136,false,52,(1,true)⟩ ⟨116,false,47,(1,true)⟩ ⟨102,true,26,(1,true)⟩ ⟨101,true,41,(2,true)⟩ ⟨103,false,43,(2,false)⟩⟩)) else
 cells_43_47 k) else
 (if k < 50 then
 (if k < 48 then
 ⟨eight 8 66 73 72 12 67 75 74, six ⟨126,false,50,(0,true)⟩ ⟨137,false,52,(0,false)⟩ ⟨115,true,38,(0,false)⟩ ⟨116,true,42,(1,false)⟩ ⟨114,true,46,(2,true)⟩ ⟨117,false,48,(2,false)⟩⟩ else
 (if k < 49 then
 ⟨eight 12 67 75 74 16 68 77 76, six ⟨127,false,50,(1,true)⟩ ⟨142,false,53,(0,false)⟩ ⟨118,true,39,(0,false)⟩ ⟨119,true,43,(1,false)⟩ ⟨117,true,47,(2,true)⟩ ⟨120,false,49,(2,false)⟩⟩ else
 ⟨eight 16 68 77 76 2 69 78 70, six ⟨128,false,50,(0,false)⟩ ⟨147,false,54,(0,false)⟩ ⟨121,true,40,(0,false)⟩ ⟨122,true,44,(1,false)⟩ ⟨120,true,48,(2,true)⟩ ⟨325,false,120,(0,false)⟩⟩)) else
 cells_50_54 k)))) else
 (if k < 81 then
 (if k < 67 then
 (if k < 60 then
 (if k < 57 then
 (if k < 55 then
 ⟨eight 68 50 62 77 69 52 64 78, six ⟨147,true,49,(0,true)⟩ ⟨145,true,36,(0,true)⟩ ⟨144,true,40,(1,true)⟩ ⟨146,true,44,(0,true)⟩ ⟨143,true,53,(2,true)⟩ ⟨327,false,122,(0,false)⟩⟩ else
 (if k < 56 then
 ⟨eight 4 7 3 0 79 80 81 82, six ⟨254,false,90,(1,false)⟩ ⟨159,false,60,(1,false)⟩ ⟨154,false,59,(1,false)⟩ ⟨215,false,78,(1,false)⟩ ⟨148,true,0,(0,false)⟩ ⟨149,false,56,(2,false)⟩⟩ else
 ⟨eight 79 80 81 82 83 84 85 86, six ⟨256,false,91,(1,false)⟩ ⟨161,false,61,(1,false)⟩ ⟨155,false,59,(0,true)⟩ ⟨218,false,79,(1,false)⟩ ⟨149,true,55,(2,true)⟩ ⟨150,false,57,(2,false)⟩⟩)) else
 (if k < 58 then
 ⟨eight 83 84 85 86 87 88 9 10, six ⟨258,false,92,(1,false)⟩ ⟨163,false,62,(1,false)⟩ ⟨156,false,59,(1,true)⟩ ⟨222,false,80,(1,false)⟩ ⟨150,true,56,(2,true)⟩ ⟨151,false,58,(2,false)⟩⟩ else
 (if k < 59 then
 ⟨eight 87 88 9 10 4 7 6 5, six ⟨260,false,93,(1,false)⟩ ⟨166,false,63,(1,false)⟩ ⟨157,false,59,(0,false)⟩ ⟨153,true,1,(0,true)⟩ ⟨151,true,57,(2,true)⟩ ⟨152,true,0,(2,true)⟩⟩ else
 ⟨eight 4 79 83 87 7 80 84 88, six ⟨157,true,58,(1,false)⟩ ⟨155,true,56,(1,false)⟩ ⟨154,true,55,(1,false)⟩ ⟨156,true,57,(1,false)⟩ ⟨261,false,94,(2,true)⟩ ⟨191,false,73,(2,false)⟩⟩))) else
 (if k < 63 then
 (if k < 61 then
 ⟨eight 80 81 89 90 7 3 52 53, six ⟨179,false,69,(1,false)⟩ ⟨216,false,78,(0,true)⟩ ⟨159,true,55,(0,true)⟩ ⟨198,false,74,(1,false)⟩ ⟨160,false,61,(2,true)⟩ ⟨158,true,24,(2,false)⟩⟩ else
 (if k < 62 then
 ⟨eight 84 85 91 92 80 81 89 90, six ⟨182,false,70,(1,false)⟩ ⟨219,false,79,(0,true)⟩ ⟨161,true,56,(0,true)⟩ ⟨202,false,75,(1,false)⟩ ⟨162,false,62,(2,true)⟩ ⟨160,true,60,(2,false)⟩⟩ else
 ⟨eight 88 9 20 93 84 85 91 92, six ⟨185,false,71,(1,false)⟩ ⟨223,false,80,(0,true)⟩ ⟨163,true,57,(0,true)⟩ ⟨206,false,76,(1,false)⟩ ⟨165,false,63,(2,true)⟩ ⟨162,true,61,(2,false)⟩⟩)) else
 cells_63_67 k)) else
 (if k < 74 then
 (if k < 70 then
 (if k < 68 then
 ⟨eight 40 41 42 43 102 103 30 31, six ⟨177,false,68,(0,false)⟩ ⟨213,false,77,(1,true)⟩ ⟨190,false,72,(1,true)⟩ ⟨173,true,13,(1,false)⟩ ⟨171,true,12,(2,true)⟩ ⟨172,true,66,(2,false)⟩⟩ else
 (if k < 69 then
 ⟨eight 40 94 98 102 43 97 101 31, six ⟨177,true,67,(0,false)⟩ ⟨175,true,65,(0,false)⟩ ⟨174,true,64,(0,false)⟩ ⟨176,true,66,(0,false)⟩ ⟨192,false,73,(2,true)⟩ ⟨273,false,99,(2,false)⟩⟩ else
 ⟨eight 80 90 95 94 7 53 63 40, six ⟨193,false,73,(1,false)⟩ ⟨200,false,74,(0,false)⟩ ⟨179,true,60,(0,false)⟩ ⟨180,true,64,(1,false)⟩ ⟨181,false,70,(2,true)⟩ ⟨178,true,32,(2,false)⟩⟩)) else
 cells_70_74 k) else
 (if k < 77 then
 (if k < 75 then
 ⟨eight 90 89 96 95 53 52 64 63, six ⟨200,true,69,(0,true)⟩ ⟨240,false,87,(0,true)⟩ ⟨198,true,60,(1,true)⟩ ⟨199,true,64,(0,true)⟩ ⟨201,false,75,(2,true)⟩ ⟨197,true,36,(2,false)⟩⟩ else
 (if k < 76 then
 ⟨eight 92 91 100 99 90 89 96 95, six ⟨204,true,70,(0,true)⟩ ⟨245,false,88,(0,true)⟩ ⟨202,true,61,(1,true)⟩ ⟨203,true,65,(0,true)⟩ ⟨205,false,76,(2,true)⟩ ⟨201,true,74,(2,false)⟩⟩ else
 ⟨eight 93 20 30 103 92 91 100 99, six ⟨208,true,71,(0,true)⟩ ⟨251,false,89,(0,true)⟩ ⟨206,true,62,(1,true)⟩ ⟨207,true,66,(0,true)⟩ ⟨210,false,77,(2,true)⟩ ⟨205,true,75,(2,false)⟩⟩)) else
 cells_77_81 k))) else
 (if k < 95 then
 (if k < 88 then
 (if k < 84 then
 (if k < 82 then
 ⟨eight 107 108 64 43 109 110 96 97, six ⟨266,false,95,(0,false)⟩ ⟨241,false,87,(1,true)⟩ ⟨231,false,84,(1,true)⟩ ⟨224,true,64,(1,true)⟩ ⟨329,false,124,(0,false)⟩ ⟨225,false,82,(2,false)⟩⟩ else
 (if k < 83 then
 ⟨eight 109 110 96 97 111 112 100 101, six ⟨268,false,96,(0,false)⟩ ⟨246,false,88,(1,true)⟩ ⟨234,false,85,(1,true)⟩ ⟨226,true,65,(1,true)⟩ ⟨225,true,81,(2,true)⟩ ⟨227,false,83,(2,false)⟩⟩ else
 ⟨eight 111 112 100 101 28 29 30 31, six ⟨270,false,97,(0,false)⟩ ⟨252,false,89,(1,true)⟩ ⟨238,false,86,(1,true)⟩ ⟨229,true,66,(1,true)⟩ ⟨227,true,82,(2,true)⟩ ⟨228,true,10,(2,false)⟩⟩)) else
 cells_84_88 k) else
 (if k < 91 then
 (if k < 89 then
 ⟨eight 105 89 96 110 106 91 100 112, six ⟨247,true,85,(0,true)⟩ ⟨245,true,75,(0,true)⟩ ⟨244,true,79,(1,true)⟩ ⟨246,true,82,(0,true)⟩ ⟨243,true,87,(2,true)⟩ ⟨248,false,89,(2,false)⟩⟩ else
 (if k < 90 then
 ⟨eight 106 91 100 112 21 20 30 29, six ⟨253,true,86,(0,true)⟩ ⟨251,true,76,(0,true)⟩ ⟨250,true,80,(1,true)⟩ ⟨252,true,83,(0,true)⟩ ⟨248,true,88,(2,true)⟩ ⟨249,true,17,(2,false)⟩⟩ else
 ⟨eight 82 79 115 116 0 4 113 114, six ⟨278,false,100,(1,false)⟩ ⟨262,false,94,(1,false)⟩ ⟨254,true,55,(0,false)⟩ ⟨293,false,104,(1,false)⟩ ⟨255,false,91,(2,true)⟩ ⟨332,false,127,(0,false)⟩⟩)) else
 cells_91_95 k)) else
 (if k < 102 then
 (if k < 98 then
 (if k < 96 then
 ⟨eight 109 124 125 97 107 122 123 43, six ⟨266,true,81,(0,false)⟩ ⟨294,false,104,(1,true)⟩ ⟨279,false,100,(1,true)⟩ ⟨274,false,99,(1,false)⟩ ⟨267,false,96,(2,true)⟩ ⟨334,false,129,(0,false)⟩⟩ else
 (if k < 97 then
 ⟨eight 111 126 127 101 109 124 125 97, six ⟨268,true,82,(0,false)⟩ ⟨298,false,105,(1,true)⟩ ⟨283,false,101,(1,true)⟩ ⟨275,false,99,(0,true)⟩ ⟨269,false,97,(2,true)⟩ ⟨267,true,95,(2,false)⟩⟩ else
 ⟨eight 28 128 129 31 111 126 127 101, six ⟨270,true,83,(0,false)⟩ ⟨302,false,106,(1,true)⟩ ⟨287,false,102,(1,true)⟩ ⟨276,false,99,(1,true)⟩ ⟨271,false,98,(2,true)⟩ ⟨269,true,96,(2,false)⟩⟩)) else
 cells_98_102 k) else
 (if k < 105 then
 (if k < 103 then
 ⟨eight 10 120 128 28 86 118 126 111, six ⟨288,true,86,(0,false)⟩ ⟨303,false,106,(0,false)⟩ ⟨286,true,92,(0,false)⟩ ⟨287,true,97,(1,false)⟩ ⟨289,false,103,(2,true)⟩ ⟨285,true,101,(2,false)⟩⟩ else
 (if k < 104 then
 ⟨eight 5 121 130 54 10 120 128 28, six ⟨292,true,29,(0,false)⟩ ⟨307,false,107,(0,false)⟩ ⟨290,true,93,(0,false)⟩ ⟨291,true,98,(1,false)⟩ ⟨337,false,132,(0,false)⟩ ⟨289,true,102,(2,false)⟩⟩ else
 ⟨eight 116 115 125 124 114 113 123 122, six ⟨295,true,100,(0,true)⟩ ⟨310,false,108,(1,false)⟩ ⟨293,true,90,(1,true)⟩ ⟨294,true,95,(0,true)⟩ ⟨296,false,105,(2,true)⟩ ⟨338,false,133,(0,false)⟩⟩)) else
 cells_105_109 k)))))

end HexMesh.Cone.Core
