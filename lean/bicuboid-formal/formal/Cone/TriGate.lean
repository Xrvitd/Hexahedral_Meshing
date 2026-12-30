import Cone.TriCharts

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

namespace Tune
variable (p : Tune)

variable {r v z f : Frame4} (e : ℝ)

lemma frontCoords (g : Fit p.toInput r v z f) (he : 0 < e) :
    (At z (p.V f e z) (p.x8 e) (p.d8 e) ∧ At z (p.U f e) (p.y8 e) (p.d8 e)) ∧
    (At (g20 p.m f p.x p.y e) (p.U f e) (p.xe e) (p.d8 e) ∧
     At (g20 p.m f p.x p.y e) (p.V f e z) (p.x8 e) (p.d8 e)) := by
  obtain ⟨w,a⟩ := g.base8
  have d := p.pd8 e he
  have eq : (p.d8 e) • p.V f e z = (p.x8 e).a • f.a +
      (p.x8 e).b • (p.m.val • f.b) + (p.a₀ e*p.m.val*(1+e*w)) • f.o := by
    funext j
    simp only [V,U,E,P,a,step,d8,x8,a₀,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    unfold d8 at d
    field_simp
    ring
  refine ⟨⟨⟨p.a₀ e*p.m.val*(1+e*w),?_⟩,⟨p.d8 e*(p.a₀ e*p.m.val*(1+e*w)),?_⟩⟩,
      ⟨0,?_⟩,⟨p.a₀ e*p.m.val*(1+e*w),?_⟩⟩
  · rw [eq,g.za,g.zb,g.zo,show (p.x8 e).d=0 from rfl,zero_smul,add_zero]
  · rw [g.za,g.zb,g.zo]
    funext j
    simp only [U,E,P,a,y8,a₀,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · funext j
    simp only [U,g20,xe,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · rw [eq,show (p.x8 e).d=0 from rfl,zero_smul,add_zero]
    rfl

end Tune

end
end HexMesh.Cone.Sweep.Trident

