import Cone.GuideRay
import Cone.FlapPort
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


open Params

/-- An open interval on IJ. The bounds are the two sides of the
cap's target triangle, and the two ends of IJ itself. -/
lemma cross_interval {u v d : ℝ} (neg : v < 0) (pd : 0 < 1-d)
    (a : 0 < u+v) (b : 0 < 1-d+v) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t < u/(1-d) ∧ 0 < t+v/(1-d) := by
  have lo : 0 < -v/(1-d) := div_pos (neg_pos.mpr neg) pd
  have x : -v/(1-d)<1 := (div_lt_one pd).mpr (by linarith)
  have y : -v/(1-d)<u/(1-d) := (div_lt_div_iff_of_pos_right pd).mpr (by linarith)
  obtain ⟨t,i,j⟩ := exists_between (lt_min x y)
  rw [neg_div] at i
  exact ⟨t,by rw [neg_div] at lo;exact lo.trans i,(lt_min_iff.mp j).1,(lt_min_iff.mp j).2,
    by linarith⟩

lemma landing (a b : Frame4) (pos : a.Pos)
    {u v d h : ℝ} (neg : v < 0) (pd : 0 < 1-d) (ph : 0 < h)
    (x : 0 < u+v) (y : 0 < 1-d+v) (eq : b.d = a.mix ⟨u,v,d,h⟩) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Route a b (t • a.c + (1-t) • a.d + a.o) skip2 := by
  obtain ⟨t,pt,st,pu,pv⟩ := cross_interval neg pd x y
  have pk := sub_pos.mpr st
  refine ⟨t,pt,st,?_,⟨-t,t,1,1⟩,⟨u/(1-d)-t,t+v/(1-d),0,1+h/(1-d)⟩,1/(1-d),
    ?_,⟨zero_lt_one,fun _ => ?_,by simp [skip2],fun _ => pt⟩,zero_lt_one,
    ⟨sub_pos.mpr pu,pv,add_pos zero_lt_one (div_pos ph pd),rfl⟩,one_div_pos.mpr pd,?_⟩
  · exact add_pos (add_pos (mul_pos pt pos.2.2.1) (mul_pos pk pos.2.2.2.1)) pos.2.2.2.2
  · simp only [Frame4.mix,Frame4.c,smul_sub,sub_smul,one_smul,neg_smul,smul_add];abel
  · dsimp;linarith
  · rw [eq]
    funext i
    simp only [Frame4.mix,Frame4.c,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    field_simp
    ring

lemma facing (a b : Frame4) (pos : a.Pos)
    {i j u v d h : ℝ} (pi : 0 < i) (pj : 0 < j)
    (pu : 0 < u) (pv : 0 < v) (nd : d < 0) (ph : 0 < h) (eq : b.d = a.mix ⟨u,v,d,h⟩) :
    Route a b (i • a.a + j • a.d + a.o) skip3 := by
  have pd : 0 < 1-d := by linarith
  let w := j/(1-d)
  have pw : 0 < w := div_pos pj pd
  refine ⟨?_,⟨i,0,j,1⟩,⟨i+w*u,w*v,0,1+w*h⟩,w,?_,
    ⟨zero_lt_one,fun _ => add_pos pi pj,fun _ => by dsimp;linarith,by simp [skip3]⟩,pj,
    ⟨add_pos pi (mul_pos pw pu),mul_pos pw pv,add_pos zero_lt_one (mul_pos pw ph),rfl⟩,pw,?_⟩
  · exact add_pos (add_pos (mul_pos pi pos.1) (mul_pos pj pos.2.2.2.1)) pos.2.2.2.2
  · simp [Frame4.mix]
  · rw [eq]
    funext k
    simp only [Frame4.mix,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,w]
    field_simp
    ring
end
end HexMesh.Cone.Collar.Window
