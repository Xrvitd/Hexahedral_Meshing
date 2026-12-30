import Cone.Check

namespace HexMesh.Cone.Core
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def rim (k : ℕ) : ℕ × Side × ℕ := (if k < 13 then
 (if k < 6 then
 (if k < 3 then
 (if k < 1 then
 (0, (2,false), 314) else
 (if k < 2 then
 (0, (1,false), 315) else
 (21, (2,true), 316))) else
 (if k < 4 then
 (25, (2,true), 317) else
 (if k < 5 then
 (29, (2,true), 318) else
 (33, (2,true), 319)))) else
 (if k < 9 then
 (if k < 7 then
 (37, (2,false), 320) else
 (if k < 8 then
 (40, (2,true), 321) else
 (41, (2,false), 322))) else
 (if k < 11 then
 (if k < 10 then
 (44, (2,true), 323) else
 (46, (2,false), 324)) else
 (if k < 12 then
 (49, (2,true), 325) else
 (51, (2,false), 326))))) else
 (if k < 19 then
 (if k < 16 then
 (if k < 14 then
 (54, (2,true), 327) else
 (if k < 15 then
 (78, (2,false), 328) else
 (81, (2,false), 329))) else
 (if k < 17 then
 (84, (2,false), 330) else
 (if k < 18 then
 (87, (2,false), 331) else
 (90, (2,true), 332)))) else
 (if k < 22 then
 (if k < 20 then
 (93, (2,false), 333) else
 (if k < 21 then
 (95, (2,true), 334) else
 (98, (2,false), 335))) else
 (if k < 24 then
 (if k < 23 then
 (100, (2,true), 336) else
 (103, (2,false), 337)) else
 (if k < 25 then
 (104, (2,true), 338) else
 (107, (2,false), 339))))))

end HexMesh.Cone.Core
