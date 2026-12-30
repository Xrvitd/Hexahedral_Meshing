import Cone.FlapRim
namespace HexMesh.Cone.Sweep.Flap
noncomputable section
open Collar Proj Filter Topology Equator Params
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
variable (m : Scale) (f : Frame4) (e : ℝ)


open Layout (tint0 tint1 tint2)
variable (u : Args)
lemma vanish (L : H) (x : ℝ) (z : Test) :
    (g00 f e).holes ((g00 f e).move L (short (g00 f e) x)) (tint0 u) skip1 z =
    - (g11 m f e).holes ((g11 m f e).move L (short (g11 m f e) x)) (tint1 u) skip2 z := by
  simp only [Frame4.holes,skip1,skip2,Bool.false_eq_true,if_true,if_false,sub_zero,
    zero_sub,add_zero,_root_.neg_neg,Frame4.move_c,short_c,c00,c11]
  rfl

lemma peeled (h : (base f).Solid) (he : 0 < e) (hm : u.m=m) (z : Test) :
    cap m f e z + ((g00 f e).disk (tint0 u) z - (g01 m f e).disk (tint0 u) z) +
      ((g11 m f e).disk (tint1 u) z - (g10 m f e).disk (tint1 u) z) =
    (base f).coreCover u z - (g20 m f e).disk (tint2 u) z := by
  rw [Axes.coreCover]
  simp only [Frame4.disk,tint0,tint1,tint2,c00,c01,c10,c11,c20,Scale.unit,
    Scale.prod,Scale.ratio,one_smul,hm]
  have ca (x : H) : (1/m.val) • (m.val • x) = x := by
    rw [smul_smul,one_div,inv_mul_cancel₀ m.pos.ne',one_smul]
  have cb (x : H) : (m.val*u.k.val) • ((1/m.val) • x) = u.k.val • x := by
    rw [smul_smul,show m.val*u.k.val*(1/m.val)=u.k.val by have m := m.pos;field_simp]
  have cc (x : H) : u.k.val • (m.val • x) = (m.val*u.k.val) • x := by rw [smul_smul,mul_comm]
  simp only [g00,g01,g10,g11,g20,base,ca,cb,cc,smul_smul m.val u.k.val]

  change _ = z.face f.a f.b f.c f.d + z.tri (u.z.val • f.c)
    ((m.val*u.k.val) • f.b) f.o - z.tri (u.z.val • f.c) (u.k.val • f.d) f.o +
    z.tri f.a (u.k.val • f.d) f.o -
    (z.face f.a (m.val • f.b) (m.val • F f e) (E m f e) +
     z.tri (F f e) ((m.val*u.k.val) • f.b) f.o -
     z.tri (F f e) (u.s.val • E m f e) f.o +
     z.tri f.a (u.s.val • E m f e) f.o)
  rw [← walls m f e h he z]
  ring

theorem cover (h : (base f).Solid) (he : 0 < e) :
    Realizes 109 (fun z => sgn f.det * ((base f).coreCover u z -
      (g20 u.m f e).disk (tint2 u) z)) := by
  obtain ⟨t,ht,rt⟩ := (small_pos.and (right_route u.m f e h he)).exists
  obtain ⟨p0,p1,p2,p3,_⟩ := frames_pos u.m f e h he
  have nz : sgn f.det ≠ 0 := sgn_ne h.nz
  have pm := u.m.pos
  have d0 : sgn (g00 f e).det = sgn f.det := by rw [det00,one_mul]
  have d1 : sgn (g01 u.m f e).det = -sgn f.det := by
    rw [det01,sgn_mul,sgn_minus,sgn_pos (div_pos he pm),neg_one_mul]
  have d2 : sgn (g10 u.m f e).det = -sgn f.det := by
    rw [det10,sgn_mul,sgn_minus,sgn_pos (mul_pos pm he),neg_one_mul]
  have d3 : sgn (g11 u.m f e).det = sgn f.det := by
    rw [det11,sgn_mul,sgn_pos (by positivity : 0 < e+u.m.val+1),one_mul]
  have a := rt.travel (tint0 u) nz d0 d1 rfl rfl rfl p0 p1
  have b := (left_route u.m f e h he ht).travel (tint1 u) nz d3 d2 rfl rfl rfl p3 p2
  obtain ⟨v,x,y⟩ := (a.and b).exists
  apply (((cap_solid u.m f e h he).add x).add y).pointwise
  intro z
  rw [←peeled u.m f e u h he rfl z]
  unfold score
  rw [vanish u.m f e u]
  ring
end
end HexMesh.Cone.Sweep.Flap
#print axioms HexMesh.Cone.Sweep.Flap.cover
