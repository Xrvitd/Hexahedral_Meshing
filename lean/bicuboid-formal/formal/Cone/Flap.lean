import Cone.TwinSweep
namespace HexMesh.Cone.Sweep.Flap
noncomputable section
open Collar Proj Filter Topology Equator Params
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
variable (m : Scale) (f : Frame4) (e : ℝ)

/-- A cap with an arbitrarily large displacement in the second direction. -/
def P := (e) • f.b + f.d + f.o
def E := f.a + m.val • P f e
def F := f.b + P f e
def G := f.c + P f e
def I := f.d + m.val • P f e

def g00 : Frame4 := ⟨f.c,G f e,f.b,f.o⟩
def g01 : Frame4 := ⟨f.c,G f e,(1/m.val) • f.d,f.o⟩
def g10 : Frame4 := ⟨I m f e,E m f e,f.d,f.o⟩
def g11 : Frame4 := ⟨I m f e,E m f e,G f e,f.o⟩
def g20 : Frame4 := ⟨f.a,m.val • f.b,E m f e,f.o⟩

lemma c00 : (g00 f e).c = F f e := by unfold Frame4.c g00 G F;dsimp;abel
lemma c01 : (g01 m f e).c = (1/m.val) • I m f e := by
  unfold Frame4.c g01 G I
  dsimp only
  rw [smul_add,smul_smul,one_div,inv_mul_cancel₀ m.pos.ne',one_smul]
  abel
lemma c10 : (g10 m f e).c = f.a := by unfold Frame4.c g10 I E;dsimp;abel
lemma c11 : (g11 m f e).c = F f e := by unfold Frame4.c g11 I E G F Frame4.c;dsimp;abel
lemma c20 : (g20 m f e).c = m.val • F f e := by
  unfold Frame4.c g20 E F
  dsimp only;rw [smul_add];abel


def base : Axes := ⟨f.a,f.b,f.d,f.o⟩

open Frame4
lemma mixEq : f.mix ⟨1,m.val*e,m.val,m.val⟩ = E m f e := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma mixFq : f.mix ⟨0,1+e,1,1⟩ = F f e := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma mixGq : f.mix ⟨-1,1+e,2,1⟩ = G f e := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma mixIq : f.mix ⟨0,m.val*e,1+m.val,m.val⟩ = I m f e := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  try ring


lemma mixBq : f.mix ⟨0,m.val,0,0⟩ = m.val • f.b := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma mixDq : f.mix ⟨0,0,1/m.val,0⟩ = (1/m.val) • f.d := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma mixPq : f.mix ⟨0,e,1,1⟩ = P f e := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma det00 : (g00 f e).det = (1)*f.det := by
  have h := f.coord_volume C ⟨-1,1+e,2,1⟩ B O
  rw [atC,mixGq,atB,atO] at h
  unfold Frame4.det g00
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det01 : (g01 m f e).det = (-(e/m.val))*f.det := by
  have h := f.coord_volume C ⟨-1,1+e,2,1⟩ ⟨0,0,1/m.val,0⟩ O
  rw [atC,mixGq,mixDq,atO] at h
  unfold Frame4.det g01
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det10 : (g10 m f e).det = (-(m.val*e))*f.det := by
  have h := f.coord_volume ⟨0,m.val*e,1+m.val,m.val⟩ ⟨1,m.val*e,m.val,m.val⟩ D₀ O
  rw [mixIq,mixEq,atD,atO] at h
  unfold Frame4.det g10
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det11 : (g11 m f e).det = (e+m.val+1)*f.det := by
  have h := f.coord_volume ⟨0,m.val*e,1+m.val,m.val⟩ ⟨1,m.val*e,m.val,m.val⟩ ⟨-1,1+e,2,1⟩ O
  rw [mixIq,mixEq,mixGq,atO] at h
  unfold Frame4.det g11
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det20 : (g20 m f e).det = (m.val^2)*f.det := by
  have h := f.coord_volume A ⟨0,m.val,0,0⟩ ⟨1,m.val*e,m.val,m.val⟩ O
  rw [atA,mixBq,mixEq,atO] at h
  unfold Frame4.det g20
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring


lemma center : vol f.a f.b f.d (P f e) = f.det := by
  have h := (f.surfaces ⟨0,e,1,1⟩).1
  rw [mixPq] at h
  exact h.trans (one_mul _)


end
end HexMesh.Cone.Sweep.Flap
