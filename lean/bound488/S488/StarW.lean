import S488.CellW
import S488.Knob

/-! 151 cells for a pair whose first sheet carries the tilted cell. -/
namespace HexMesh.Cone.Sweep.Star
noncomputable section
open Collar Proj Filter Topology Equator Trident Frame4
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
variable {m : Scale} (k : Knob m.val) {f g : Frame4} {α β l w : ℝ}

lemma route₁ (h : 0 < f.o 3) (eq : g.d = α • f.a + β • f.b + (-l) • f.d + w • f.o)
    (hl : 0 < l) (c₁ : 0 < α+k.e*(-(l+1))+l*k.v) (c₂ : l*k.a < β+l-1) :
    ∀ᶠ z : ℝ in atTop, Route (s₁ m f (k.v-1) (2-k.a)) g (k.L f+z • f.o) keep₁ := by
  have m0 := m.pos
  have v0 := k.v0
  have l1 : 0 < l+1 := by positivity
  have c := div_pos (mul_pos k.c0 l1) v0
  refine lift_route (S:=s₁ m f (k.v-1) (2-k.a)) ⟨-k.e,-(m.val*(k.v-k.c)/k.v),1,-1⟩
    ⟨(α+k.e*(-(l+1))+l*k.v)/(l+1),m.val*(β+l-1-l*k.a+k.c*(l+1)/k.v)/(l+1),0,(w-1)/(l+1)⟩
    (1/(l+1)) h ?_ ?_ ⟨fun _ => ?_,nofun,nofun⟩ zero_lt_one (div_pos c₁ l1)
    (div_pos (mul_pos m0 (by linarith only [c,c₂])) l1) rfl (one_div_pos.mpr l1)
  · funext j
    simp only [Knob.L,Knob.y,Frame4.mix,s₁,tA,tP,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  · funext j
    simp only [eq,Knob.L,Knob.y,Frame4.mix,s₁,tA,tP,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul]
    field_simp
    ring
  · dsimp only
    linarith only [k.e1]

lemma route₂ (h : 0 < f.o 3) : ∀ᶠ z : ℝ in atTop,
    Route (s₂ f (k.v-1) (2-k.a)) (u₂ m f (k.v-1) (2-k.a)) (k.L f+z • f.o) keep₁ := by
  have m0 := m.pos
  have v0 := k.v0
  have y0 : 0 < 2-k.a := by linarith only [k.a1]
  have b0 : 0 < 1-k.a := by linarith only [k.a1]
  have q0 : 0 < k.v+1-k.a+m.val*(2-k.a) := by linarith only [v0,b0,mul_pos m0 y0]
  have n₂ := add_pos (mul_pos v0 k.h2) k.c0
  have n₃ := add_pos (mul_pos v0 k.h3) (mul_pos k.c0 (add_pos m0 zero_lt_one))
  have vq := mul_pos v0 q0
  have vy := mul_pos v0 y0
  refine lift_route (S:=s₂ f (k.v-1) (2-k.a))
    ⟨(k.c+2*k.e-k.a*k.e-k.v)/(2-k.a),
     (k.v^2+k.v+k.a*k.e*k.v-k.c*k.v-k.c-2*k.e*k.v)/(k.v*(2-k.a)),
     (k.v*(k.v+(1-k.a-k.c-2*k.e+k.a*k.e))+k.c)/(k.v*(2-k.a)),(k.a*k.v-k.c-k.v)/(k.v*(2-k.a))⟩
    ⟨(k.v*(k.v+(1-k.e+m.val*(1-k.a)-k.a))+k.c*(m.val+1))/(k.v*(k.v+1-k.a+m.val*(2-k.a))),
     ((k.a*(k.e+m.val)-k.c)*k.v-k.c*(1+2*m.val))/(k.v*(k.v+1-k.a+m.val*(2-k.a))),0,
     (k.a*m.val*k.v+k.a*k.v-k.c*m.val-k.c+k.e*k.v-m.val*k.v-k.v^2-k.v)/
       (k.v*(k.v+1-k.a+m.val*(2-k.a)))⟩
    (m.val*(k.v*(k.v+(1-k.a-k.c-2*k.e+k.a*k.e))+k.c)/(k.v*(k.v+1-k.a+m.val*(2-k.a))))
    h ?_ ?_ ⟨fun _ => ?_,nofun,nofun⟩ (div_pos n₂ vy) (div_pos n₃ vq) (div_pos k.h4 vq) rfl
    (div_pos (mul_pos m0 n₂) vq)
  · funext j
    simp only [Knob.L,Knob.y,Frame4.mix,s₂,tA,tD,tP,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  · funext j
    simp only [Knob.L,Knob.y,Frame4.mix,s₂,u₂,tA,tC,tD,tP,Frame4.c,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  · convert div_pos (add_pos (mul_pos b0 v0) k.c0) vy using 1
    field_simp
    ring

lemma route₃ (h : 0 < f.o 3) : ∀ᶠ z : ℝ in atTop,
    Route (s₃ m f (k.v-1) (2-k.a)) (u₃ m f (k.v-1) (2-k.a)) (k.L f+z • f.o) keep₁ := by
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
  refine lift_route (S:=s₃ m f (k.v-1) (2-k.a))
    ⟨-(k.a*k.e*k.v-k.c*m.val-k.c*k.v-k.c-k.e*k.v+m.val*k.v+k.v^2+k.v)/
       (k.v*(k.v+1+m.val*(2-k.a))),
     (k.e*k.v+m.val*k.v-k.c*m.val)/(k.v*(k.v+1+m.val*(2-k.a))),
     ((1+m.val)*k.v+(1+2*m.val-k.e*(1+2*m.val)+k.a*m.val*(k.e-1)-k.c*m.val))/
       (k.v+1+m.val*(2-k.a)),
     (k.a*m.val*k.v-k.c*m.val+k.e*k.v-m.val*k.v-k.v^2-k.v)/(k.v*(k.v+1+m.val*(2-k.a)))⟩
    ⟨((k.c-k.e*(k.a+m.val))*k.v+k.c*(m.val+1))/(k.v*(k.v+1+m.val*(2-k.a)+m.val*k.v)),
     (k.e*(1+m.val)*k.v-k.c*m.val)/(k.v*(k.v+1+m.val*(2-k.a)+m.val*k.v)),0,
     (k.a*m.val*k.v-k.c*m.val+k.e*m.val*k.v+k.e*k.v-m.val*k.v^2-2*m.val*k.v-k.v^2-k.v)/
       (k.v*(k.v+1+m.val*(2-k.a)+m.val*k.v))⟩
    (((1+m.val)*k.v+(1+2*m.val-k.e*(1+2*m.val)+k.a*m.val*(k.e-1)-k.c*m.val))/
      (k.v+1+m.val*(2-k.a)+m.val*k.v))
    h ?_ ?_ ⟨fun _ => ?_,nofun,nofun⟩ (div_pos k.h5 q0) (div_pos lo vr) (div_pos k.h7 vr) rfl
    (div_pos k.h5 q1)
  · funext j
    simp only [Knob.L,Knob.y,Frame4.mix,s₃,tA,tB,tC,tP,Frame4.c,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  · funext j
    simp only [Knob.L,Knob.y,Frame4.mix,s₃,u₃,tA,tB,tC,tP,Frame4.c,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  · convert div_pos (add_pos (mul_pos v0 k.h6) cm) vq using 1
    field_simp
    ring

lemma solid_pos (h : (base g).Solid) : g.Pos := ⟨h.a,h.b,h.c,h.d,h.o⟩

open Layout (tint1 tint2)
/-- One tilted cell and three disks around its new corner above `a`. -/
theorem starW {u : Args} {σ : ℤ} (nz : σ ≠ 0)
    (ha : f.a = g.a) (hb : f.b = u.m.val • g.b) (ho : f.o = g.o)
    (hf : (base f).Solid) (hg : (base g).Solid) (sf : sgn f.det = σ) (sg : sgn g.det = -σ)
    (hl : 0 < l) (lit : 1 < β+l) (eq : g.d = α • f.a + β • f.b + (-l) • f.d + w • f.o) :
    Realizes 151 (fun t => σ*(f.disk (tint2 u) t-(base g).coreCover u t)) := by
  obtain ⟨k,c₂,c₁⟩ := knob u.m.pos hl (show 0 < β+l-1 by linarith only [lit]) (-(l+1)) α
  have m0 := u.m.pos
  have x0 : 0 < k.v-1 := sub_pos.mpr k.v1
  have y0 : 0 < 2-k.a := by linarith only [k.a1]
  obtain ⟨z,r₁,r₂,r₃⟩ := ((route₁ k (g:=g) hf.o eq hl c₁ c₂).and
    ((route₂ k hf.o).and (route₃ k hf.o))).exists
  obtain ⟨p₁,p₂,p₃,p₄,p₅⟩ := frames u.m f (k.v-1) (2-k.a) hf x0 y0
  have h₁ : Link (s₁ u.m f (k.v-1) (2-k.a)) g σ := ⟨p₁,solid_pos hg,ha,
    by change (1/u.m.val) • f.b = g.b;rw [hb,undo],ho,
    by rw [det_s₁,sgn_mul,sgn_pos (one_div_pos.mpr m0),one_mul,sf],sg⟩
  have h₂ : Link (s₂ f (k.v-1) (2-k.a)) (u₂ u.m f (k.v-1) (2-k.a)) σ := ⟨p₂,p₃,rfl,rfl,rfl,
    by rw [det_s₂,sgn_mul,sgn_pos y0,one_mul,sf],
    by rw [det_u₂,sgn_mul,sgn_minus,sgn_pos (div_pos (add_pos x0 y0) m0),neg_one_mul,sf]⟩
  have h₃ : Link (s₃ u.m f (k.v-1) (2-k.a)) (u₃ u.m f (k.v-1) (2-k.a)) σ := ⟨p₄,p₅,rfl,rfl,rfl,
    by rw [det_s₃,sgn_mul,sgn_pos (by positivity),one_mul,sf],
    by rw [det_u₃,sgn_mul,sgn_minus,sgn_pos (by positivity),neg_one_mul,sf]⟩
  obtain ⟨e,g₁,g₂,g₃⟩ := ((h₁.go r₁ (tintA u) nz).and
    ((h₂.go r₂ (tint1 u) nz).and (h₃.go r₃ (tintC u) nz))).exists
  apply ((((lid_solid u.m f (k.v-1) (2-k.a) hf x0 y0).add g₁).add g₂).add g₃).pointwise
  intro t
  have e₂ (x : H) : u.z.val • ((1/u.m.val) • x) = (u.z.val/u.m.val) • x := by
    rw [smul_smul,mul_one_div]
  rw [peel u.m f (k.v-1) (2-k.a) u hf x0 y0 rfl t,cover_disk,sf]
  simp only [score,holes₁,cs₁,cs₂,cs₃,tintA,tint1,tintC,Scale.unit,Scale.ratio,one_smul,e₂]
  simp only [s₁,s₂,s₃]
  ring

end
end HexMesh.Cone.Sweep.Star
#print axioms HexMesh.Cone.Sweep.Star.starW
