import Cone.BridgeLaw
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Fold

/-- Work in four homogeneous directions. The six original points have
A+W=D+X and I+mW=R+X after rescaling. -/
structure Beam where
  g : Law
  X : H
  W : H
  S : H
  T : H

namespace Beam
variable (f : Beam)
def A := f.X + f.S
def D := f.W + f.S
def I := f.X + f.T
def R := f.g.m • f.W + f.T
def U := f.g.p • f.A + f.g.q • f.I - f.X
def V := f.g.u • f.D + f.g.v • f.R - f.W

lemma DA : f.W+f.V = f.g.u • f.D + f.g.v • f.R := by rw [V,add_sub_cancel]
lemma IX : f.X+f.U = f.g.p • f.A + f.g.q • f.I := by rw [U,add_sub_cancel]
lemma cap₁ :
    f.V + (f.g.a*f.g.h) • f.A = f.g.a • f.U + f.g.k • f.D := by
  rw [f.g.first]
  funext i
  simp only [A,D,I,R,U,V,Law.k,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination -(f.X i+f.T i)*f.g.aq+f.X i*f.g.ap

lemma cap₂ :
    f.V + (f.g.b*f.g.h) • f.I = f.g.b • f.U + (f.g.k/f.g.m) • f.R := by
  rw [f.g.second]
  funext i
  simp only [V,D,R,U,I,A,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have m := div_mul_cancel₀ f.g.k f.g.hm.ne'
  have b : f.g.u + f.g.m*f.g.v - 1 = f.g.k := rfl
  have r : f.g.b+f.g.k/f.g.m=f.g.u+f.g.v := by
    apply mul_right_cancel₀ f.g.hm.ne'
    rw [add_mul,div_mul_cancel₀ _ f.g.hm.ne',f.g.bm,Law.k]
    ring
  linear_combination -(f.X i+f.S i)*f.g.bp + f.X i*r - f.W i*m +
     f.W i*b
end Beam

end Fold

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Fold.Beam.cap₂
