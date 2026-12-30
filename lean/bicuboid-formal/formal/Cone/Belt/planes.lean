import Cone.Check

namespace HexMesh.Cone.Belt
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def planes (k : ℕ) : R := (if k < 15 then
 (if k < 7 then
 (if k < 3 then
 (if k < 1 then
 ⟨K (-1),K 0,K (-2),K 1⟩ else
 (if k < 2 then
 ⟨[⟨0,2⟩,⟨1,-2⟩],K 0,[⟨0,1⟩,⟨1,-4⟩],[⟨0,-1⟩,⟨1,2⟩]⟩ else
 ⟨[⟨0,4⟩,⟨1,-1⟩],K 0,[⟨0,2⟩,⟨1,-2⟩],[⟨0,-2⟩,⟨1,1⟩]⟩)) else
 (if k < 5 then
 (if k < 4 then
 ⟨K 2,K 0,K 1,K (-1)⟩ else
 ⟨K 1,K 0,K 2,K (-1)⟩) else
 (if k < 6 then
 ⟨K 1,K 0,K (-1),K 0⟩ else
 ⟨K 0,K (-1),K 1,K 0⟩))) else
 (if k < 11 then
 (if k < 9 then
 (if k < 8 then
 ⟨K 0,K (-12),K (-15),K 1⟩ else
 ⟨K 0,K 12,[⟨10,-15⟩],[⟨10,1⟩]⟩) else
 (if k < 10 then
 ⟨K 0,K 1,[⟨10,1⟩],K 0⟩ else
 ⟨K (-1),K (-1),K (-1),K 1⟩)) else
 (if k < 13 then
 (if k < 12 then
 ⟨K 15,K (-12),K 15,K (-14)⟩ else
 ⟨[⟨10,15⟩],K 12,[⟨10,15⟩],[⟨10,-14⟩]⟩) else
 (if k < 14 then
 ⟨[⟨10,-1⟩],K 1,[⟨10,-1⟩],[⟨10,1⟩]⟩ else
 ⟨K (-1),K (-1),K (-1),K 1⟩)))) else
 (if k < 22 then
 (if k < 18 then
 (if k < 16 then
 ⟨K 15,K (-12),K 15,K (-14)⟩ else
 (if k < 17 then
 ⟨[⟨10,15⟩],K 12,[⟨10,15⟩],[⟨10,-14⟩]⟩ else
 ⟨[⟨10,-1⟩],K 1,[⟨10,-1⟩],[⟨10,1⟩]⟩)) else
 (if k < 20 then
 (if k < 19 then
 ⟨K (-1),K (-1),K (-1),K 1⟩ else
 ⟨K 15,K (-12),K 15,K (-14)⟩) else
 (if k < 21 then
 ⟨[⟨10,15⟩],K 12,[⟨10,15⟩],[⟨10,-14⟩]⟩ else
 ⟨[⟨10,-1⟩],K 1,[⟨10,-1⟩],[⟨10,1⟩]⟩))) else
 (if k < 26 then
 (if k < 24 then
 (if k < 23 then
 ⟨K 1,K (-1),K 0,K 0⟩ else
 ⟨K (-15),K (-12),K 0,K 1⟩) else
 (if k < 25 then
 ⟨[⟨10,-15⟩],K 12,K 0,[⟨10,1⟩]⟩ else
 ⟨[⟨10,1⟩],K 1,K 0,K 0⟩)) else
 (if k < 28 then
 (if k < 27 then
 ⟨K 1,K (-1),K 0,K 0⟩ else
 ⟨K (-15),K (-12),K 0,K 1⟩) else
 (if k < 29 then
 ⟨[⟨10,-15⟩],K 12,K 0,[⟨10,1⟩]⟩ else
 ⟨[⟨10,1⟩],K 1,K 0,K 0⟩)))))

end HexMesh.Cone.Belt
