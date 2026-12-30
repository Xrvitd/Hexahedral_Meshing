import Cone.LayoutDet

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj Filter Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Layout
variable (p : Params) (f : Frame4) (e : ℝ)


lemma center_pos (h : (base f).Solid) (he : 0 < e) : 0 < P f e 3 :=
  by
    simp only [P,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have b : 0 < f.b 3 := h.b
    have d : 0 < f.d 3 := h.d
    have o : 0 < f.o 3 := h.o
    positivity

lemma corners_pos (h : (base f).Solid) (he : 0 < e) :
    0 < E p f e 3 ∧ 0 < F f e 3 ∧ 0 < G f e 3 ∧ 0 < I p f e 3 := by
  have r := center_pos f e h he
  have a : 0 < f.a 3 := h.a
  have b : 0 < f.b 3 := h.b
  have c : 0 < f.c 3 := h.c
  have d : 0 < f.d 3 := h.d
  have m := p.mp
  simp only [E,F,G,I,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

lemma frames_pos (h : (base f).Solid) (t : (outer p f).Solid) (he : 0 < e) :
    (g00 f e).Pos ∧ (g01 p f e).Pos ∧ (g10 p f e).Pos ∧
      (g11 p f e).Pos ∧ (g20 p f e).Pos ∧ (g21 p f).Pos := by
  obtain ⟨x,y,z,u⟩ := corners_pos p f e h he
  simp only [Frame4.Pos,c00,c01,c10,c11,c20,c21]
  have i : 0 < ((1/p.m) • I p f e) 3 := by
    simp only [Pi.smul_apply,smul_eq_mul];exact mul_pos (one_div_pos.mpr p.mp) u
  have r : 0 < ((1/p.m) • f.d) 3 := by
    simp only [Pi.smul_apply,smul_eq_mul];exact mul_pos (one_div_pos.mpr p.mp) h.d
  have a : 0 < (p.m • F f e) 3 := by
    simp only [Pi.smul_apply,smul_eq_mul];exact mul_pos p.mp y
  exact ⟨⟨h.c,z,y,h.b,h.o⟩,⟨h.c,z,i,r,h.o⟩,⟨u,x,h.a,h.d,h.o⟩,⟨u,x,y,z,h.o⟩,
    ⟨h.a,t.b,a,x,h.o⟩,⟨h.a,t.b,t.c,t.d,h.o⟩⟩

lemma large (h : (base f).Solid) :
    ∀ᶠ e in tiny, 0 < k p e ∧ 0 < j p e ∧ 0 < U p f e 3 ∧
      0 < V p f e 3 ∧ 0 < W p f e 3 ∧ 0 < Z p f e 3 := by
  have m := p.mp
  have l := p.hl
  have a : 0 < f.a 3 := h.a
  have b : 0 < f.b 3 := h.b
  have d : 0 < f.d 3 := h.d
  have o : 0 < f.o 3 := h.o
  have ua := p.hv
  have ux := p.xp
  have K : ∀ᶠ e in tiny, 0 < k p e := by
    refine leading (g := fun _ => -(p.m^2+p.m/4)) (h:=fun _ => 1) p.m m
      (by fun_prop) (fun _ _ => zero_lt_one) ?_
    intro e _;unfold k;ring
  let r := fun e : ℝ => e/4*f.a 3+p.v*f.b 3+(e*p.v+e^2*p.x)*f.d 3+f.o 3+
    f.b 3+f.d 3+f.o 3-f.a 3
  have vc : Continuous r := by unfold r; fun_prop
  have ve (e : ℝ) (s : 0 < e) : V p f e 3 * e = f.b 3+e*r e := by
    simp only [V,U,F,P,r,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp;ring
  have Vp : ∀ᶠ e in tiny, 0 < V p f e 3 :=
    leading (h := fun e => e) _ b vc (fun _ h => h) ve
  have Wp : ∀ᶠ e in tiny, 0 < W p f e 3 := by
    refine leading (g:=fun e => r e+k p e*((1/p.m)*f.d 3-f.b 3)) (h:=fun e => e)
      _ b (by unfold k;fun_prop) (fun _ z => z) ?_
    intro e s
    simp only [W,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    rw [add_mul,ve e s]; ring
  have Zp : ∀ᶠ e in tiny, 0 < Z p f e 3 := by
    refine leading (g:=fun e => f.a 3/4+(p.v+e*p.x)*f.d 3 +
      p.m/((16*p.m+1)*p.l)*(e*(T p f 3-f.a 3-p.m*(f.d 3+f.o 3))-p.m*f.b 3))
      (h:=fun _ => 1) _ (add_pos (mul_pos ua b) o) (by fun_prop)
      (fun _ _ => zero_lt_one) ?_
    intro e s
    simp only [Z,j,U,E,P,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    field_simp;ring
  filter_upwards [small_pos,K,Vp,Wp,Zp] with e s t v w z
  refine ⟨t,by unfold j;positivity,?_,v,w,z⟩
  simp only [U,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  positivity

end Layout

end
end HexMesh.Cone.Sweep

