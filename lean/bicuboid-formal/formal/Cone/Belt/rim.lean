import Cone.Check

namespace HexMesh.Cone.Belt
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def rim (k : ℕ) : ℕ × Side × ℕ := (if k < 12 then
 (if k < 6 then
 (if k < 3 then
 (if k < 1 then
 (0, (1,false), 6) else
 (if k < 2 then
 (0, (0,true), 7) else
 (0, (1,true), 8))) else
 (if k < 4 then
 (0, (0,false), 9) else
 (if k < 5 then
 (1, (1,false), 10) else
 (1, (0,true), 11)))) else
 (if k < 9 then
 (if k < 7 then
 (1, (1,true), 12) else
 (if k < 8 then
 (1, (0,false), 13) else
 (2, (1,false), 14))) else
 (if k < 10 then
 (2, (0,true), 15) else
 (if k < 11 then
 (2, (1,true), 16) else
 (2, (0,false), 17))))) else
 (if k < 18 then
 (if k < 15 then
 (if k < 13 then
 (3, (1,false), 18) else
 (if k < 14 then
 (3, (0,true), 19) else
 (3, (1,true), 20))) else
 (if k < 16 then
 (3, (0,false), 21) else
 (if k < 17 then
 (4, (1,false), 22) else
 (4, (0,true), 23)))) else
 (if k < 21 then
 (if k < 19 then
 (4, (1,true), 24) else
 (if k < 20 then
 (4, (0,false), 25) else
 (5, (1,false), 26))) else
 (if k < 22 then
 (5, (0,true), 27) else
 (if k < 23 then
 (5, (1,true), 28) else
 (5, (0,false), 29))))))

end HexMesh.Cone.Belt
