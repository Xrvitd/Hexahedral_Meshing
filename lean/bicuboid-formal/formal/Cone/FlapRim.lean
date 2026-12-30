import Cone.FlapSolid
namespace HexMesh.Cone.Sweep.Flap
noncomputable section
open Collar Proj Filter Topology Equator Params
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
variable (m : Scale) (f : Frame4) (e : ℝ)


/-- Put the far pole on the open triangle formed by the two top
corners and the common vertex. This leaves one free small number. -/
def joint (t : ℝ) := F f e - f.a + t • (I m f e + E m f e) + f.o

lemma joint_pos (h : (base f).Solid) (he : 0 < e) {t : ℝ} (ht : 0 < t) :
    0 < joint m f e t 3 := by
  have s : F f e - f.a = f.c + e • f.b + f.o := by
    simp only [F,P,Frame4.c];abel
  obtain ⟨a,_,_,b⟩ := corners_pos m f e h he
  rw [joint,s]
  have c : 0 < f.c 3 := h.c
  have o : 0 < f.o 3 := h.o
  have d : 0 < f.b 3 := h.b
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  positivity

lemma right_route (h : (base f).Solid) (he : 0 < e) :
    ∀ᶠ t in tiny, Route (g00 f e) (g01 m f e) (joint m f e t) skip1 := by
  have pm := m.pos
  have pr : 0 < m.val+e := by positivity
  have pp : 0 < 1-e/(m.val+e) := by rw [sub_pos,div_lt_one pr];linarith
  have po : 0 < 2-e/(m.val+e) := by linarith
  filter_upwards [small_pos,small_linear he (1-2*e),small_linear (by norm_num : (0:ℝ)<2) (-2),
    small_linear pp (-(2*m.val+3)-(1-2*e)/(m.val+e)),
    small_linear po (-2-(1-2*e)/(m.val+e))] with t ht hd ho hr hu
  let x := 1-(2*m.val+3)*t
  let y := (2*m.val+2)*t
  let d := e+t*(1-2*e)
  let v := d/(m.val+e)
  have pv : 0 < v := div_pos hd pr
  have py : 0 < y := by unfold y;positivity
  refine ⟨joint_pos m f e h he ht,⟨x,y,d,2+t*(-2)⟩,⟨x-v,y+v,0,2+t*(-2)-v⟩,m.val*v,?_,
    ⟨ho,by simp [skip1],fun _ => ?_,fun _ => py⟩,hd,
    ⟨?_,add_pos py pv,?_,rfl⟩,mul_pos pm pv,?_⟩
  · funext i
    simp only [Frame4.mix,g00,joint,F,I,E,G,P,Frame4.c,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,x,y,d]
    ring
  · dsimp only [x,y];linarith only [ho]
  · dsimp only [x,v,d];convert hr using 1;ring
  · dsimp only [v,d];convert hu using 1;ring
  · funext i
    simp only [Frame4.mix,g00,g01,joint,F,I,E,G,P,Frame4.c,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,x,y,v,d]
    field_simp
    ring

lemma left_route (h : (base f).Solid) (he : 0 < e) {t : ℝ} (ht : 0 < t) :
    Route (g11 m f e) (g10 m f e) (joint m f e t) skip2 := by
  have pm := m.pos
  let n := m.val+e+1
  have pn : 0 < n := by unfold n;positivity
  let v := m.val*e/n
  have pv : 0 < v := by unfold v;positivity
  refine ⟨joint_pos m f e h he ht,⟨t-1-v+m.val/n,t+v,1+v,1+m.val/n⟩,
    ⟨t,t,0,1⟩,1,?_,⟨by dsimp;positivity,fun _ => ?_,by simp [skip2],fun _ => add_pos ht pv⟩,
    add_pos zero_lt_one pv,⟨ht,ht,zero_lt_one,rfl⟩,zero_lt_one,?_⟩
  · funext i
    unfold n at pn
    simp only [Frame4.mix,g11,joint,F,I,E,G,P,Frame4.c,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,v,n]
    field_simp
    ring
  · dsimp only;linarith only [ht,div_pos pm pn]
  · simp only [Frame4.mix,joint,g11,g10,F,G,Frame4.c,zero_smul,one_smul,smul_add]
    abel
end
end HexMesh.Cone.Sweep.Flap
