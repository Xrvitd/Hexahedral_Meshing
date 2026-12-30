import Cone.Check

namespace HexMesh.Cone.PlainCore
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def rim (k : ℕ) : ℕ × Side × ℕ := (if k < 13 then
 (if k < 6 then
 (if k < 3 then
 (if k < 1 then
 (0, (2,false), 338) else
 (if k < 2 then
 (0, (1,false), 339) else
 (25, (2,true), 340))) else
 (if k < 4 then
 (29, (2,true), 341) else
 (if k < 5 then
 (33, (2,true), 342) else
 (37, (2,true), 343)))) else
 (if k < 9 then
 (if k < 7 then
 (41, (2,false), 344) else
 (if k < 8 then
 (44, (2,true), 345) else
 (45, (2,false), 346))) else
 (if k < 11 then
 (if k < 10 then
 (48, (2,true), 347) else
 (50, (2,false), 348)) else
 (if k < 12 then
 (53, (2,true), 349) else
 (55, (2,false), 350))))) else
 (if k < 19 then
 (if k < 16 then
 (if k < 14 then
 (58, (2,true), 351) else
 (if k < 15 then
 (82, (2,false), 352) else
 (86, (2,false), 353))) else
 (if k < 17 then
 (90, (2,false), 354) else
 (if k < 18 then
 (94, (2,false), 355) else
 (98, (2,true), 356)))) else
 (if k < 22 then
 (if k < 20 then
 (101, (2,false), 357) else
 (if k < 21 then
 (103, (2,true), 358) else
 (106, (2,false), 359))) else
 (if k < 24 then
 (if k < 23 then
 (108, (2,true), 360) else
 (111, (2,false), 361)) else
 (if k < 25 then
 (112, (2,true), 362) else
 (115, (2,false), 363))))))

end HexMesh.Cone.PlainCore
