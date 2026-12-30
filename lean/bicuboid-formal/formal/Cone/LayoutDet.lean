import Cone.Layout

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj 
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Layout
variable (p : Params) (f : Frame4) (e : ℝ)

open Frame4

lemma mixEq : f.mix ⟨1,p.m/e,p.m,p.m⟩ = E p f e := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,T,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma mixFq : f.mix ⟨0,1+1/e,1,1⟩ = F f e := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,T,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma mixGq : f.mix ⟨-1,1+1/e,2,1⟩ = G f e := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,T,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma mixIq : f.mix ⟨0,p.m/e,1+p.m,p.m⟩ = I p f e := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,T,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma mixTq : f.mix ⟨p.a,p.b,-p.l,p.d⟩ = T p f := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,T,E,F,G,I,P]



lemma mixBq : f.mix ⟨0,p.m,0,0⟩ = p.m • f.b := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,T,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma mixDq : f.mix ⟨0,0,1/p.m,0⟩ = (1/p.m) • f.d := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,T,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma mixPq : f.mix ⟨0,1/e,1,1⟩ = P f e := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,T,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma det00 : (g00 f e).det = (1)*f.det := by
  have h := f.coord_volume C ⟨-1,1+1/e,2,1⟩ B O
  rw [atC,mixGq,atB,atO] at h
  unfold Frame4.det g00
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det01 : (g01 p f e).det = (-(1/(e*p.m)))*f.det := by
  have h := f.coord_volume C ⟨-1,1+1/e,2,1⟩ ⟨0,0,1/p.m,0⟩ O
  rw [atC,mixGq,mixDq,atO] at h
  unfold Frame4.det g01
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det10 : (g10 p f e).det = (-(p.m/e))*f.det := by
  have h := f.coord_volume ⟨0,p.m/e,1+p.m,p.m⟩ ⟨1,p.m/e,p.m,p.m⟩ D₀ O
  rw [mixIq,mixEq,atD,atO] at h
  unfold Frame4.det g10
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det11 : (g11 p f e).det = (1/e+p.m+1)*f.det := by
  have h := f.coord_volume ⟨0,p.m/e,1+p.m,p.m⟩ ⟨1,p.m/e,p.m,p.m⟩ ⟨-1,1+1/e,2,1⟩ O
  rw [mixIq,mixEq,mixGq,atO] at h
  unfold Frame4.det g11
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det20 : (g20 p f e).det = (p.m^2)*f.det := by
  have h := f.coord_volume A ⟨0,p.m,0,0⟩ ⟨1,p.m/e,p.m,p.m⟩ O
  rw [atA,mixBq,mixEq,atO] at h
  unfold Frame4.det g20
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det21 : (g21 p f).det = (-(p.l*p.m))*f.det := by
  have h := f.coord_volume A ⟨0,p.m,0,0⟩ ⟨p.a,p.b,-p.l,p.d⟩ O
  rw [atA,mixBq,mixTq,atO] at h
  unfold Frame4.det g21
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  ring

lemma center : vol f.a f.b f.d (P f e) = f.det := by
  have h := (f.surfaces ⟨0,1/e,1,1⟩).1
  rw [mixPq] at h
  exact h.trans (one_mul _)

end Layout

end
end HexMesh.Cone.Sweep

