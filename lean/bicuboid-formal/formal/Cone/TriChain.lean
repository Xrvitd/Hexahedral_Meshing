import Cone.TriHinge
import Cone.TriBottom

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

/- r and v are the adjacent faces of the matched pair.
z and f are the two remaining faces with a common first vertex. -/
structure Fit (p : Input) (r v z f : Frame4) : Prop where
  ra : v.a = r.a
  rb : v.b = r.b
  ro : r.o = f.o
  vo : v.o = f.o
  za : z.a = f.a
  zb : z.b = p.m.val • f.b
  zo : z.o = f.o
  linkA : r.c = p.i • f.a
  linkD : p.t • r.b = p.i • f.d
  linkC : p.h • v.c = p.i • f.c
  base6 : ∃ w : ℝ, v.d = p.u • r.a + p.v • r.b + (-p.n) • r.d + w • f.o
  base8 : ∃ w : ℝ, f.d = p.a • f.a + p.b • (p.m.val • f.b) + (-p.l) • z.d + w • f.o

namespace Tune
variable (p : Tune) (f : Frame4) (e : ℝ)

def U := (-p.p₀) • f.a + (p.m.val*e) • f.b + p.a₀ e • E p.m f p.x p.y e
def L := p.U f e - p.k e • (F f p.x p.y e - f.a)
def Q := (-p.τ e) • f.a + p.j e • f.d + p.r • f.o
def N := p.Q f e + p.s • (f.b-(1/p.m.val) • f.d)
def V (z : Frame4) := p.U f e + p.step e • (z.d - E p.m f p.x p.y e)

lemma right : p.Q f e - p.L f e = f.c - p.h • f.a := by
  funext k
  have a := p.by_p
  have b := p.by_r
  simp only [Q,L,U,E,F,P,Frame4.c,k₀,Tune.k,a₀,τ,j,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul] at *
  linear_combination -(p.x * f.a k + p.y * f.b k + e * f.d k + f.o k) * a - f.a k * b

lemma rearStep : p.Q f e - p.N f e = p.s • ((1/p.m.val) • f.d - f.b) := by
  unfold N;rw [smul_sub,smul_sub];abel

lemma frontStep (z : Frame4) :
    p.U f e - p.V f e z = p.step e • (E p.m f p.x p.y e-z.d) := by
  unfold V;rw [smul_sub,smul_sub];abel

lemma roofStep : p.L f e - p.U f e = p.k e • (f.d-G f p.x p.y e) := by
  unfold L F G Frame4.c
  simp only [smul_sub,smul_add]
  abel

variable {r v z f : Frame4}
lemma bottomStep (g : Fit p.toInput r v z f) :
    p.Q f e - p.L f e = (p.h/p.i) • (v.d-r.d) := by
  rw [p.right]
  have eq : v.d-r.d = v.c-r.c := by unfold Frame4.c;rw [g.ra,g.rb];abel
  rw [eq,smul_sub,div_eq_inv_mul,mul_smul,mul_smul,g.linkC,g.linkA,smul_smul,
    inv_mul_cancel₀ p.pi.ne',one_smul,smul_comm p.h p.i,smul_smul,inv_mul_cancel₀ p.pi.ne',one_smul]

end Tune

end
end HexMesh.Cone.Sweep.Trident

