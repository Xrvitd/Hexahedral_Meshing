import Cone.Check

namespace HexMesh.Cone.Belt
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def points (k : ℕ) : R := (if k < 12 then
 (if k < 6 then
 (if k < 3 then
 (if k < 1 then
 ⟨K 0,K 0,K 0,K 1⟩ else
 (if k < 2 then
 ⟨K 1,K 1,K 1,K 27⟩ else
 ⟨K 1,K 0,K 1,K 15⟩)) else
 (if k < 4 then
 ⟨K 1,[⟨10,-1⟩],K 1,K 27⟩ else
 (if k < 5 then
 ⟨K 1,K 0,K 0,K 1⟩ else
 ⟨K 25,K 1,K 1,K 27⟩))) else
 (if k < 9 then
 (if k < 7 then
 ⟨K 13,K 0,K 1,K 15⟩ else
 (if k < 8 then
 ⟨K 25,[⟨10,-1⟩],K 1,K 27⟩ else
 ⟨[⟨1,2⟩],K 0,K 1,[⟨0,1⟩,⟨1,2⟩]⟩)) else
 (if k < 10 then
 ⟨[⟨0,1⟩,⟨1,50⟩],[⟨0,1⟩,⟨1,2⟩],[⟨0,25⟩,⟨1,2⟩],[⟨0,27⟩,⟨1,54⟩]⟩ else
 (if k < 11 then
 ⟨[⟨0,1⟩,⟨1,26⟩],K 0,[⟨0,13⟩,⟨1,2⟩],[⟨0,15⟩,⟨1,30⟩]⟩ else
 ⟨[⟨0,1⟩,⟨1,50⟩],[⟨10,-1⟩,⟨21,-2⟩],[⟨0,25⟩,⟨1,2⟩],[⟨0,27⟩,⟨1,54⟩]⟩)))) else
 (if k < 18 then
 (if k < 15 then
 (if k < 13 then
 ⟨[⟨1,1⟩],K 0,K 2,[⟨0,2⟩,⟨1,1⟩]⟩ else
 (if k < 14 then
 ⟨[⟨0,2⟩,⟨1,25⟩],[⟨0,2⟩,⟨1,1⟩],[⟨0,50⟩,⟨1,1⟩],[⟨0,54⟩,⟨1,27⟩]⟩ else
 ⟨[⟨0,2⟩,⟨1,13⟩],K 0,[⟨0,26⟩,⟨1,1⟩],[⟨0,30⟩,⟨1,15⟩]⟩)) else
 (if k < 16 then
 ⟨[⟨0,2⟩,⟨1,25⟩],[⟨10,-2⟩,⟨21,-1⟩],[⟨0,50⟩,⟨1,1⟩],[⟨0,54⟩,⟨1,27⟩]⟩ else
 (if k < 17 then
 ⟨K 0,K 0,K 1,K 1⟩ else
 ⟨K 1,K 1,K 25,K 27⟩))) else
 (if k < 21 then
 (if k < 19 then
 ⟨K 1,K 0,K 13,K 15⟩ else
 (if k < 20 then
 ⟨K 1,[⟨10,-1⟩],K 25,K 27⟩ else
 ⟨K 0,K 0,K 1,K 2⟩)) else
 (if k < 22 then
 ⟨K 1,K 1,K 13,K 27⟩ else
 (if k < 23 then
 ⟨K 1,K 0,K 7,K 15⟩ else
 ⟨K 1,[⟨10,-1⟩],K 13,K 27⟩)))))

end HexMesh.Cone.Belt
