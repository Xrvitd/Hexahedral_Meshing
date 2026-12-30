import Cone.TriChain

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

namespace Tune
variable (p : Tune)

variable {r v z f : Frame4} (e : ℝ)
lemma bottomCoords (g : Fit p.toInput r v z f) :
    (At r (p.L f e) (p.x6 e) p.i ∧ At r (p.Q f e) (p.y6 e) p.i) ∧
    (At v (p.Q f e) (p.x7 e) (p.n*p.i) ∧ At v (p.L f e) (p.y7 e) (p.n*p.i)) := by
  obtain ⟨w,hw⟩ := g.base6
  have eq : p.i • p.Q f e = p.τ e • r.a + (p.t*p.j e-p.τ e) • r.b +
      (-p.τ e) • r.d + (p.i*p.r) • f.o := by
    funext j
    have a := congrFun g.linkA j
    have b := congrFun g.linkD j
    simp only [Q,Frame4.c,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at *
    linear_combination (p.τ e)*a-(p.j e)*b
  have eq' : p.i • p.L f e = p.i • p.Q f e - p.h • (v.d-r.d) := by
    have a := congrArg (fun x : H => p.i • x) (p.bottomStep e g)
    dsimp only at a
    rw [smul_sub,smul_smul,mul_div_cancel₀ _ p.pi.ne'] at a
    exact (eq_sub_iff_add_eq.mpr (by rw [←a];abel))
  refine ⟨⟨⟨p.i*p.r-p.h*w,?_⟩,⟨p.i*p.r,by rw [g.ro];exact eq⟩⟩,
    ⟨p.n*p.i*p.r-p.τ e*w,?_⟩,⟨p.n*p.i*p.r+(p.h-p.τ e)*w,?_⟩⟩
  · rw [eq',eq,g.ro,hw]
    funext j
    simp only [x6,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    ring
  · rw [mul_smul,eq,g.ra,g.rb,g.vo,hw]
    funext j
    simp only [x7,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · rw [mul_smul,eq',eq,g.ra,g.rb,g.vo,hw]
    funext j
    simp only [y7,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    ring

end Tune

end
end HexMesh.Cone.Sweep.Trident

