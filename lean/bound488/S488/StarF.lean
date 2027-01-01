import S488.Hub
import S488.Knob
import S488.CellW

/-! 151 cells for a pair whose second sheet carries the tilted cell of the
library (`TriCap`). The three hub disks meet at its new corner above `b`. -/
namespace HexMesh.Cone.Sweep.Star
noncomputable section
open Collar Proj Filter Topology Equator Trident
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
variable {m : Scale} (k : Knob m.val) {f z : Frame4} {α β l w : ℝ}

def Knob.M (f : Frame4) := (k.c/k.v-k.a) • f.a + (k.v+1-k.e) • f.b + f.d

lemma path₁ (h : 0 < f.o 3) (eq : z.d = α • f.a + β • f.b + (-l) • f.d + w • f.o)
    (hl : 0 < l) (c₁ : 0 < β+l+m.val+k.e*(-(l+m.val))+l*k.v) (c₂ : l*k.a < α-1-m.val) :
    ∀ᶠ t : ℝ in atTop, Route (g20 m f (1-k.a) k.v 1) z (k.M f+t • f.o) keep₃ := by
  have m0 := m.pos
  have v0 := k.v0
  have l1 : 0 < l+m.val := by positivity
  have c := mul_pos k.c0 l1
  refine lift_route (S:=g20 m f (1-k.a) k.v 1)
    ⟨-(m.val*k.v+k.v-k.c*m.val)/(m.val*k.v),(1-k.e)/m.val,1/m.val,-1⟩
    ⟨((α-1-m.val-l*k.a)*k.v+k.c*(l+m.val))/(k.v*(l+m.val)),
     (β+l+m.val+k.e*(-(l+m.val))+l*k.v)/(m.val*(l+m.val)),0,(w-m.val)/(l+m.val)⟩
    (1/(l+m.val)) h ?_ ?_ ⟨nofun,nofun,fun _ => div_pos (sub_pos.mpr k.e1) m0⟩
    (one_div_pos.mpr m0)
    (div_pos (add_pos (mul_pos (by linarith only [c₂]) v0) c) (mul_pos v0 l1))
    (div_pos c₁ (mul_pos m0 l1)) rfl (one_div_pos.mpr l1)
  · funext j
    simp only [Knob.M,Frame4.mix,g20,E,Trident.P,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  · funext j
    simp only [eq,Knob.M,Frame4.mix,g20,E,Trident.P,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

lemma path₂ (h : 0 < f.o 3) : ∀ᶠ t : ℝ in atTop,
    Route (g00 f (1-k.a) k.v 1) (g01 m f (1-k.a) k.v 1) (k.M f+t • f.o) keep₃ := by
  have m0 := m.pos
  have v0 := k.v0
  have y0 : 0 < 2-k.a := by linarith only [k.a1]
  have b0 : 0 < 1-k.a := by linarith only [k.a1]
  have q0 : 0 < k.v+1-k.a+m.val*(2-k.a) := by linarith only [v0,b0,mul_pos m0 y0]
  have n₂ := add_pos (mul_pos v0 k.h2) k.c0
  have n₃ := add_pos (mul_pos v0 k.h3) (mul_pos k.c0 (add_pos m0 zero_lt_one))
  have vq := mul_pos v0 q0
  have vy := mul_pos v0 y0
  refine lift_route (S:=g00 f (1-k.a) k.v 1)
    ⟨(k.a*k.v-2*k.c)/(k.v*(2-k.a)),((1-k.a)*k.v+k.c)/(k.v*(2-k.a)),
     (k.v*(k.v+(1-k.a-k.c-2*k.e+k.a*k.e))+k.c)/(k.v*(2-k.a)),(k.a*k.v-k.c-k.v)/(k.v*(2-k.a))⟩
    ⟨((k.a*(k.e+m.val)-k.c)*k.v-k.c*(1+2*m.val))/(k.v*(k.v+1-k.a+m.val*(2-k.a))),
     (k.v*(k.v+(1-k.e+m.val*(1-k.a)-k.a))+k.c*(m.val+1))/(k.v*(k.v+1-k.a+m.val*(2-k.a))),0,
     (k.a*m.val*k.v+k.a*k.v-k.c*m.val-k.c+k.e*k.v-m.val*k.v-k.v^2-k.v)/
       (k.v*(k.v+1-k.a+m.val*(2-k.a)))⟩
    (m.val*(k.v*(k.v+(1-k.a-k.c-2*k.e+k.a*k.e))+k.c)/(k.v*(k.v+1-k.a+m.val*(2-k.a))))
    h ?_ ?_ ⟨nofun,nofun,fun _ => div_pos (add_pos (mul_pos b0 v0) k.c0) vy⟩ (div_pos n₂ vy)
    (div_pos k.h4 vq) (div_pos n₃ vq) rfl (div_pos (mul_pos m0 n₂) vq)
  · funext j
    simp only [Knob.M,Frame4.mix,g00,G,Trident.P,Frame4.c,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul]
    field_simp
    ring
  · funext j
    simp only [Knob.M,Frame4.mix,g00,g01,G,Trident.P,Frame4.c,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul]
    field_simp
    ring

lemma path₃ (h : 0 < f.o 3) : ∀ᶠ t : ℝ in atTop,
    Route (g11 m f (1-k.a) k.v 1) (g10 m f (1-k.a) k.v 1) (k.M f+t • f.o) keep₃ := by
  have m0 := m.pos
  have v0 := k.v0
  have y0 : 0 < 2-k.a := by linarith only [k.a1]
  have q0 : 0 < k.v+1+m.val*(2-k.a) := by linarith only [v0,mul_pos m0 y0]
  have q1 : 0 < k.v+1+m.val*(2-k.a)+m.val*k.v := by linarith only [q0,mul_pos m0 v0]
  have cm := mul_pos k.c0 (add_pos m0 zero_lt_one)
  have lo : 0 < (k.c-k.e*(k.a+m.val))*k.v+k.c*(m.val+1) :=
    add_pos (mul_pos (sub_pos.mpr k.lo) v0) cm
  have vq := mul_pos v0 q0
  have vr := mul_pos v0 q1
  refine lift_route (S:=g11 m f (1-k.a) k.v 1)
    ⟨-(k.a*k.e*m.val*k.v-k.a*m.val*k.v-k.c*m.val*k.v+k.c*m.val-2*k.e*m.val*k.v-2*k.e*k.v+
        m.val*k.v^2+m.val*k.v+k.v^2+k.v)/(k.v*(k.v+1+m.val*(2-k.a))),
     (k.v*(m.val*k.v+(-k.a*k.e+k.c+m.val+k.a*k.e*m.val-k.a*m.val-k.c*m.val-2*k.e*m.val))+
        k.c*(m.val+1))/(k.v*(k.v+1+m.val*(2-k.a))),
     ((1+m.val)*k.v+(1+2*m.val-k.e*(1+2*m.val)+k.a*m.val*(k.e-1)-k.c*m.val))/
       (k.v+1+m.val*(2-k.a)),
     (k.a*m.val*k.v-k.c*m.val+k.e*k.v-m.val*k.v-k.v^2-k.v)/(k.v*(k.v+1+m.val*(2-k.a)))⟩
    ⟨(k.e*(1+m.val)*k.v-k.c*m.val)/(k.v*(k.v+1+m.val*(2-k.a)+m.val*k.v)),
     ((k.c-k.e*(k.a+m.val))*k.v+k.c*(m.val+1))/(k.v*(k.v+1+m.val*(2-k.a)+m.val*k.v)),0,
     (k.a*m.val*k.v-k.c*m.val+k.e*m.val*k.v+k.e*k.v-m.val*k.v^2-2*m.val*k.v-k.v^2-k.v)/
       (k.v*(k.v+1+m.val*(2-k.a)+m.val*k.v))⟩
    (((1+m.val)*k.v+(1+2*m.val-k.e*(1+2*m.val)+k.a*m.val*(k.e-1)-k.c*m.val))/
      (k.v+1+m.val*(2-k.a)+m.val*k.v))
    h ?_ ?_ ⟨nofun,nofun,fun _ => div_pos (add_pos (mul_pos v0 k.h6) cm) vq⟩ (div_pos k.h5 q0)
    (div_pos k.h7 vr) (div_pos lo vr) rfl (div_pos k.h5 q1)
  · funext j
    simp only [Knob.M,Frame4.mix,g11,E,G,I,Trident.P,Frame4.c,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul]
    field_simp
    ring
  · funext j
    simp only [Knob.M,Frame4.mix,g11,g10,E,G,I,Trident.P,Frame4.c,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

open Layout (tint0 tint1 tint2)
/-- One tilted cell and three disks around its new corner above `b`. -/
theorem starF {u : Args} {σ : ℤ} (nz : σ ≠ 0)
    (ha : z.a = f.a) (hb : z.b = u.m.val • f.b) (ho : z.o = f.o)
    (hz : (base z).Solid) (hf : (base f).Solid) (sz : sgn z.det = σ) (sf : sgn f.det = -σ)
    (hl : 0 < l) (lit : 1+u.m.val < α) (eq : z.d = α • f.a + β • f.b + (-l) • f.d + w • f.o) :
    Realizes 151 (fun t => σ*(z.disk (tint2 u) t-(base f).coreCover u t)) := by
  obtain ⟨k,c₂,c₁⟩ := knob u.m.pos hl (show 0 < α-1-u.m.val by linarith only [lit])
    (-(l+u.m.val)) (β+l+u.m.val)
  have m0 := u.m.pos
  have x0 : 0 < 1-k.a := sub_pos.mpr k.a1
  have y0 := k.v0
  have n := neg_ne_zero.mpr nz
  obtain ⟨s,r₁,r₂,r₃⟩ := ((path₁ k (z:=z) hf.o eq hl c₁ c₂).and
    ((path₂ k hf.o).and (path₃ k hf.o))).exists
  obtain ⟨p₀,p₁,p₂,p₃,p₄⟩ := frames_pos u.m f (1-k.a) k.v 1 hf x0 y0 zero_lt_one
  have h₁ : Link (g20 u.m f (1-k.a) k.v 1) z (-σ) := ⟨p₄,⟨hz.a,hz.b,hz.c,hz.d,hz.o⟩,
    ha.symm,hb.symm,ho.symm,
    by rw [det20,sgn_mul,sgn_pos (by positivity),one_mul,sf],by rw [sz,_root_.neg_neg]⟩
  have h₂ : Link (g00 f (1-k.a) k.v 1) (g01 u.m f (1-k.a) k.v 1) (-σ) := ⟨p₀,p₁,rfl,rfl,rfl,
    by rw [det00,sgn_mul,sgn_pos (by positivity),one_mul,sf],
    by rw [det01,sgn_mul,sgn_minus,sgn_pos (by positivity),neg_one_mul,sf]⟩
  have h₃ : Link (g11 u.m f (1-k.a) k.v 1) (g10 u.m f (1-k.a) k.v 1) (-σ) := ⟨p₃,p₂,rfl,rfl,rfl,
    by rw [det11,sgn_mul,sgn_pos (by positivity),one_mul,sf],
    by rw [det10,sgn_mul,sgn_minus,sgn_pos (by positivity),neg_one_mul,sf]⟩
  obtain ⟨e,q₁,q₂,q₃⟩ := ((h₁.go r₁ (tint2 u) n).and
    ((h₂.go r₂ (tint0 u) n).and (h₃.go r₃ (tint1 u) n))).exists
  apply ((((cap_solid u.m f (1-k.a) k.v 1 hf x0 y0 zero_lt_one).add q₁).add q₂).add q₃).pointwise
  intro t
  have p := peeled u.m f (1-k.a) k.v 1 u hf x0 y0 zero_lt_one rfl t
  have e₁ (x : H) : u.k.val • (u.m.val • x) = (u.m.val*u.k.val) • x := by
    rw [smul_smul,mul_comm]
  simp only [score,holes₃,c00,c11,c20,tint0,tint1,tint2,Scale.unit,Scale.ratio,Scale.prod,one_smul,
    undo,sf] at p ⊢
  simp only [g00,g11,g20,e₁] at p ⊢
  linear_combination -σ*p

end
end HexMesh.Cone.Sweep.Star
#print axioms HexMesh.Cone.Sweep.Star.starF
