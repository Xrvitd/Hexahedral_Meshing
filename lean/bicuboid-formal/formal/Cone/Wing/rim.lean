import Cone.Check

namespace HexMesh.Cone.Wing
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def rim (k : ℕ) : ℕ × Side × ℕ := (if k < 19 then
 (if k < 9 then
 (if k < 4 then
 (if k < 2 then
 (if k < 1 then
 (0, (2,false), 59) else
 (0, (1,false), 60)) else
 (if k < 3 then
 (1, (2,true), 61) else
 (1, (1,false), 62))) else
 (if k < 6 then
 (if k < 5 then
 (2, (2,false), 63) else
 (2, (0,true), 64)) else
 (if k < 7 then
 (3, (2,true), 65) else
 (if k < 8 then
 (3, (0,true), 66) else
 (4, (2,false), 67))))) else
 (if k < 14 then
 (if k < 11 then
 (if k < 10 then
 (4, (1,true), 68) else
 (5, (2,true), 69)) else
 (if k < 12 then
 (5, (1,true), 70) else
 (if k < 13 then
 (6, (2,false), 71) else
 (7, (2,true), 72)))) else
 (if k < 16 then
 (if k < 15 then
 (8, (2,false), 73) else
 (8, (0,true), 74)) else
 (if k < 17 then
 (9, (2,true), 75) else
 (if k < 18 then
 (9, (0,true), 76) else
 (10, (2,true), 77)))))) else
 (if k < 28 then
 (if k < 23 then
 (if k < 21 then
 (if k < 20 then
 (11, (2,false), 78) else
 (12, (2,true), 79)) else
 (if k < 22 then
 (13, (2,false), 80) else
 (14, (2,true), 81))) else
 (if k < 25 then
 (if k < 24 then
 (15, (2,false), 82) else
 (16, (2,true), 83)) else
 (if k < 26 then
 (17, (2,false), 84) else
 (if k < 27 then
 (18, (2,false), 85) else
 (19, (2,true), 86))))) else
 (if k < 33 then
 (if k < 30 then
 (if k < 29 then
 (20, (2,false), 87) else
 (20, (0,false), 88)) else
 (if k < 31 then
 (21, (2,true), 89) else
 (if k < 32 then
 (21, (0,false), 90) else
 (22, (2,false), 91)))) else
 (if k < 35 then
 (if k < 34 then
 (22, (0,false), 92) else
 (23, (2,true), 93)) else
 (if k < 36 then
 (23, (0,false), 94) else
 (if k < 37 then
 (24, (2,false), 95) else
 (25, (2,true), 96)))))))

end HexMesh.Cone.Wing
