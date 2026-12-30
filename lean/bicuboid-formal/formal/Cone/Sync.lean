import Cone.Follow
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 2000000
set_option maxRecDepth 3800

variable {o : Space} {p : Positions} {f : Roof} {α β : ℝ}

lemma Rep.compare {V X : H} {v : Space} (x : Rep V v) (y : Rep X v) :
    ∃ c : ℝ, 0 < c ∧ V = c • X := by
  refine ⟨V 3 / X 3,div_pos x.1 y.1,?_⟩
  calc
    _ = V 3 • hom v := x.eq
    _ = (V 3/X 3) • (X 3 • hom v) := by rw [smul_smul,div_mul_cancel₀ _ y.1.ne']
    _ = _ := congrArg ((V 3/X 3) • ·) y.eq.symm

def wtW (b : LowerPlan p o) (u : ℝ) := (1+b.f.a*b.s.u)*u
def wtX (b : LowerPlan p o) (v : ℝ) := (1+b.f.d*b.s.u)*v

lemma Roof.wxEq (t : Steps f) (K : H) :
    ((1+f.k*t.u)*(1+f.a*t.u)) • f.MW t K + ((f.a-f.k)*(1+f.d*t.u)) • f.E t K =
    ((1+f.k*t.u)*(1+f.d*t.u)) • f.MX t K + ((f.d-f.k)*(1+f.a*t.u)) • f.J t K := by
  have a := (skid (L:=K) f.id' f.ia t.hu t.hu (mul_pos f.hd t.hu)
    (mul_pos f.ha t.hu) t.ku f.wx (by ring) (by ring)).2
  rw [f.Eeq t K,f.Jeq t K,add_comm,add_comm (_ • f.MX t K)]
  exact a.symm

lemma Roof.scaleSide (t : Steps f) (K U V : H) {c d : ℝ}
    (h₁ : f.MW t K = c • U) (h₂ : f.MX t K = d • V) :
    ((1+f.k*t.u)*((1+f.a*t.u)*c)) • U + ((f.a-f.k)*(1+f.d*t.u)) • f.E t K =
    ((1+f.k*t.u)*((1+f.d*t.u)*d)) • V + ((f.d-f.k)*(1+f.a*t.u)) • f.J t K := by
  have a := f.wxEq t K
  rw [h₁,h₂,smul_smul,smul_smul,mul_assoc,mul_assoc (1+f.k*t.u) (1+f.d*t.u)] at a
  exact a

lemma Motor.sync (h : Motor p o f) {L : H} (z : Vault f h.g o h.l L) (b : LowerPlan p o)
    (u : LowerPlan (h.move L) o)
    (move : u.f = b.f.trans (push h.n L) (h.invert z)) (val : u.s.u = b.s.u)
    {K : H} (zk : Room u.f u.s o u.l K)
    (pa : 0 < α) (ha : b.f.W = α • f.Y) (hc : b.f.X = β • f.Z)
    (ok : (1+h.g.q)*wtW b α = (1+h.g.r)*wtX b β) :
    Same (turnBottom u K) 4 5 := by
  let T := push u.n K
  have w0 : u.f.W = α • h.g.MY L := by
    rw [move]; change push h.n L b.f.W = _
    rw [ha,map_smul,pushing,h.illum.ny]; rfl
  have x0 : u.f.X = β • h.g.MZ L := by
    rw [move]; change push h.n L b.f.X = _
    rw [hc,map_smul,pushing,h.illum.nz]; rfl
  have w : u.f.MW u.s K = α • T (h.g.MY L) := by
    rw [Roof.MW,←u.light.nw,←pushing,w0,map_smul]
  have x : u.f.MX u.s K = β • T (h.g.MZ L) := by
    rw [Roof.MX,←u.light.nx,←pushing,x0,map_smul]
  have other := Roof.scaleSide u.s K _ _ w x
  obtain ⟨_,py,pz,_⟩ := h.waist z
  have vy := py.pushed u.n K zk.orig.1 (py.pos u.nw)
  have vz := pz.pushed u.n K zk.orig.1 (pz.pos u.nx)
  have vg : Rep (h.g.G L) (h.move L 1) := ⟨z.c,rfl⟩
  have vf : Rep (h.g.F L) (h.move L 2) := ⟨z.b,rfl⟩
  have ua := vg.pushed u.n K zk.orig.1 (vg.pos u.light.ni)
  have ud := vf.pushed u.n K zk.orig.1 (vf.pos u.light.nr)
  have side := congrArg T (h.g.side L).2
  simp only [map_add,map_smul] at side
  rw [add_comm _ (_ • T (h.g.MZ L)),add_comm _ (_ • T (h.g.MY L))] at side
  have pos := mul_pos u.s.ku (mul_pos (add_pos zero_lt_one (mul_pos u.f.ha u.s.hu)) pa)
  have target : (1+h.g.q)*((1+u.f.a*u.s.u)*α) = (1+h.g.r)*((1+u.f.d*u.s.u)*β) := by
    rw [val,move];exact ok
  have eq :
      ((1+f.k*h.g.v)*(1+h.g.r))*((1+u.f.k*u.s.u)*((1+u.f.d*u.s.u)*β)) =
      ((1+f.k*h.g.v)*(1+h.g.q))*((1+u.f.k*u.s.u)*((1+u.f.a*u.s.u)*α)) := by
    linear_combination -(1+f.k*h.g.v)*(1+u.f.k*u.s.u)*target
  obtain ⟨q,s,t,i,j,r₁,r₂⟩ := equalize vy vz ua ud ⟨zk.e,rfl⟩ ⟨zk.d,rfl⟩
    (mul_pos h.g.kv (add_pos zero_lt_one h.g.pr)) pos eq side.symm other
  exact ⟨q,⟨s,t,r₁⟩,⟨i,j,r₂⟩⟩
end
end HexMesh.Cone.Collar
