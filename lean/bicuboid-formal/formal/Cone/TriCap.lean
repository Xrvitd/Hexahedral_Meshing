import Cone.TriReady
namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Equator Params
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
variable (m : Scale) (f : Frame4) (X Y e : ℝ)

/-- Three freely specified tangent coefficients keep the roof planar. -/
def P := X • f.a + Y • f.b + e • f.d + f.o
def E := f.a + m.val • P f X Y e
def F := f.b + P f X Y e
def G := f.c + P f X Y e
def I := f.d + m.val • P f X Y e

def g00 : Frame4 := ⟨f.c,G f X Y e,f.b,f.o⟩
def g01 : Frame4 := ⟨f.c,G f X Y e,(1/m.val) • f.d,f.o⟩
def g10 : Frame4 := ⟨I m f X Y e,E m f X Y e,f.d,f.o⟩
def g11 : Frame4 := ⟨I m f X Y e,E m f X Y e,G f X Y e,f.o⟩
def g20 : Frame4 := ⟨f.a,m.val • f.b,E m f X Y e,f.o⟩

lemma c00 : (g00 f X Y e).c = F f X Y e := by unfold Frame4.c g00 G F;dsimp;abel
lemma c01 : (g01 m f X Y e).c = (1/m.val) • I m f X Y e := by
  unfold Frame4.c g01 G I
  dsimp only
  rw [smul_add,smul_smul,one_div,inv_mul_cancel₀ m.pos.ne',one_smul]
  abel
lemma c10 : (g10 m f X Y e).c = f.a := by unfold Frame4.c g10 I E;dsimp;abel
lemma c11 : (g11 m f X Y e).c = F f X Y e := by unfold Frame4.c g11 I E G F Frame4.c;dsimp;abel
lemma c20 : (g20 m f X Y e).c = m.val • F f X Y e := by
  unfold Frame4.c g20 E F
  dsimp only;rw [smul_add];abel


def base : Axes := ⟨f.a,f.b,f.d,f.o⟩

open Frame4
lemma mixEq : f.mix ⟨1+m.val*X,m.val*Y,m.val*e,m.val⟩ = E m f X Y e := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma mixFq : f.mix ⟨X,1+Y,e,1⟩ = F f X Y e := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma mixGq : f.mix ⟨X-1,1+Y,1+e,1⟩ = G f X Y e := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma mixIq : f.mix ⟨m.val*X,m.val*Y,1+m.val*e,m.val⟩ = I m f X Y e := by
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

lemma mixPq : f.mix ⟨X,Y,e,1⟩ = P f X Y e := by
  funext i
  dsimp only [Frame4.mix,Frame4.c,E,F,G,I,P]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  try ring

lemma det00 : (g00 f X Y e).det = (X+e)*f.det := by
  have h := f.coord_volume C ⟨X-1,1+Y,1+e,1⟩ B O
  rw [atC,mixGq,atB,atO] at h
  unfold Frame4.det g00
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det01 : (g01 m f X Y e).det = (-((X+Y)/m.val))*f.det := by
  have h := f.coord_volume C ⟨X-1,1+Y,1+e,1⟩ ⟨0,0,1/m.val,0⟩ O
  rw [atC,mixGq,mixDq,atO] at h
  unfold Frame4.det g01
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det10 : (g10 m f X Y e).det = (-(m.val*Y))*f.det := by
  have h := f.coord_volume ⟨m.val*X,m.val*Y,1+m.val*e,m.val⟩ ⟨1+m.val*X,m.val*Y,m.val*e,m.val⟩ D₀ O
  rw [mixIq,mixEq,atD,atO] at h
  unfold Frame4.det g10
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det11 : (g11 m f X Y e).det = (m.val*(X+e)+Y+1)*f.det := by
  have h := f.coord_volume ⟨m.val*X,m.val*Y,1+m.val*e,m.val⟩ ⟨1+m.val*X,m.val*Y,m.val*e,m.val⟩ ⟨X-1,1+Y,1+e,1⟩ O
  rw [mixIq,mixEq,mixGq,atO] at h
  unfold Frame4.det g11
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det20 : (g20 m f X Y e).det = (m.val^2*e)*f.det := by
  have h := f.coord_volume A ⟨0,m.val,0,0⟩ ⟨1+m.val*X,m.val*Y,m.val*e,m.val⟩ O
  rw [atA,mixBq,mixEq,atO] at h
  unfold Frame4.det g20
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring


lemma center : vol f.a f.b f.d (P f X Y e) = f.det := by
  have h := (f.surfaces ⟨X,Y,e,1⟩).1
  rw [mixPq] at h
  exact h.trans (one_mul _)


end
end HexMesh.Cone.Sweep.Trident

