import Cone.TriBaseChart

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

namespace Tune
variable (p : Tune)

variable (f : Frame4) (e : ℝ)

lemma coordsx9 : At (g00 f p.x p.y e) (p.N f e) (p.x9 e) (p.m.val*(p.x+e)) := by
  refine ⟨(p.m.val*(p.x+e))*(p.r)-((p.x9 e).b),?_⟩
  funext j
  simp only [g00,G,P,N,Q,x9,west,Frame4.c,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  have m := p.pm
  field_simp
  ring

lemma coordsy9 : At (g00 f p.x p.y e) (p.Q f e) (p.y9 e) (p.m.val*(p.x+e)) := by
  refine ⟨(p.m.val*(p.x+e))*(p.r)-((p.y9 e).b),?_⟩
  funext j
  simp only [g00,G,P,Q,y9,west,Frame4.c,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

lemma coordsxr : At (g01 p.m f p.x p.y e) (p.Q f e) (p.xr e) (p.x+p.y) := by
  refine ⟨(p.x+p.y)*(p.r)-((p.xr e).b),?_⟩
  funext j
  simp only [g01,G,P,Q,xr,rear,Frame4.c,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  have m := p.pm
  field_simp
  ring

lemma coordsyr : At (g01 p.m f p.x p.y e) (p.N f e) (p.yr e) (p.x+p.y) := by
  refine ⟨(p.x+p.y)*(p.r)-((p.yr e).b),?_⟩
  funext j
  simp only [g01,G,P,Q,N,yr,rear,Frame4.c,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  have m := p.pm
  field_simp
  ring

lemma coordsxG : At (g11 p.m f p.x p.y e) (p.U f e) (p.xG e) (p.dG e) := by
  refine ⟨(p.dG e)*(p.a₀ e*p.m.val)-(p.m.val*((p.xG e).a+(p.xG e).b)+(p.xG e).d),?_⟩
  funext j
  simp only [g11,U,E,I,G,P,xG,dG,a₀,Frame4.c,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

lemma coordsyG : At (g11 p.m f p.x p.y e) (p.L f e) (p.yG e) (p.dG e) := by
  refine ⟨(p.dG e)*(p.a₀ e*p.m.val-p.k e)-(p.m.val*((p.yG e).a+(p.yG e).b)+(p.yG e).d),?_⟩
  funext j
  simp only [g11,U,L,F,E,I,G,P,xG,yG,big,dG,a₀,Frame4.c,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

lemma coordsxD : At (g10 p.m f p.x p.y e) (p.L f e) (p.xD e) (p.dD) := by
  refine ⟨(p.dD)*(p.a₀ e*p.m.val-p.k e)-(p.m.val*((p.xD e).a+(p.xD e).b)),?_⟩
  funext j
  simp only [g10,U,L,F,E,I,P,xD,yD,big,dD,a₀,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

lemma coordsyD : At (g10 p.m f p.x p.y e) (p.U f e) (p.yD e) (p.dD) := by
  refine ⟨(p.dD)*(p.a₀ e*p.m.val)-(p.m.val*((p.yD e).a+(p.yD e).b)),?_⟩
  funext j
  simp only [g10,U,E,I,P,yD,dD,a₀,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Tune

end
end HexMesh.Cone.Sweep.Trident

