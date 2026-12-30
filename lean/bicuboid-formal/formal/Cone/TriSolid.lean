import Cone.TriCap
namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Equator Params
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
variable (m : Scale) (f : Frame4) (X Y e : ℝ)


lemma center_pos (h : (base f).Solid) (hx : 0 < X) (hy : 0 < Y) (he : 0 < e) : 0 < P f X Y e 3 :=
  by
    simp only [P,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have a : 0 < f.a 3 := h.a
    have b : 0 < f.b 3 := h.b
    have d : 0 < f.d 3 := h.d
    have o : 0 < f.o 3 := h.o
    positivity

lemma corners_pos (h : (base f).Solid) (hx : 0 < X) (hy : 0 < Y) (he : 0 < e) :
    0 < E m f X Y e 3 ∧ 0 < F f X Y e 3 ∧ 0 < G f X Y e 3 ∧ 0 < I m f X Y e 3 := by
  have r := center_pos f X Y e h hx hy he
  have a : 0 < f.a 3 := h.a
  have b : 0 < f.b 3 := h.b
  have c : 0 < f.c 3 := h.c
  have d : 0 < f.d 3 := h.d
  have pm := m.pos
  simp only [E,F,G,I,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

lemma frames_pos (h : (base f).Solid) (hx : 0 < X) (hy : 0 < Y) (he : 0 < e) :
    (g00 f X Y e).Pos ∧ (g01 m f X Y e).Pos ∧ (g10 m f X Y e).Pos ∧
      (g11 m f X Y e).Pos ∧ (g20 m f X Y e).Pos := by
  obtain ⟨x,y,z,u⟩ := corners_pos m f X Y e h hx hy he
  simp only [Frame4.Pos,c00,c01,c10,c11,c20]
  have i : 0 < ((1/m.val) • I m f X Y e) 3 := by
    simp only [Pi.smul_apply,smul_eq_mul];exact mul_pos (one_div_pos.mpr m.pos) u
  have r : 0 < ((1/m.val) • f.d) 3 := by
    simp only [Pi.smul_apply,smul_eq_mul];exact mul_pos (one_div_pos.mpr m.pos) h.d
  have a : 0 < (m.val • F f X Y e) 3 := by
    simp only [Pi.smul_apply,smul_eq_mul];exact mul_pos m.pos y
  exact ⟨⟨h.c,z,y,h.b,h.o⟩,⟨h.c,z,i,r,h.o⟩,⟨u,x,h.a,h.d,h.o⟩,⟨u,x,y,z,h.o⟩,
    ⟨h.a,by have h1 := h.b; have m0 := m.pos; change 0 < m.val*f.b 3; exact mul_pos m0 h1,a,x,h.o⟩⟩


def cap (z : Test) := slab z (f.a,E m f X Y e) (f.b,F f X Y e) (f.c,G f X Y e) (f.d,I m f X Y e)
lemma rails (h : (base f).Solid) (hx : 0 < X) (hy : 0 < Y) (he : 0 < e) :
    Runs (P f X Y e) (f.a,E m f X Y e) ∧ Runs (P f X Y e) (f.b,F f X Y e) ∧
    Runs (P f X Y e) (f.c,G f X Y e) ∧ Runs (P f X Y e) (f.d,I m f X Y e) := by
  obtain ⟨a,b,c,d⟩ := corners_pos m f X Y e h hx hy he
  exact ⟨⟨h.a,a,_,m.pos,rfl⟩,⟨h.b,b,_,zero_lt_one,by simp [F]⟩,
    ⟨h.c,c,_,zero_lt_one,by simp [G]⟩,⟨h.d,d,_,m.pos,rfl⟩⟩

lemma roof : Diag (E m f X Y e) (F f X Y e) (G f X Y e) (I m f X Y e) :=
  Diag.unit (by unfold E F G I Frame4.c;abel)

lemma cap_solid (h : (base f).Solid) (hx : 0 < X) (hy : 0 < Y) (he : 0 < e) :
    Realizes 1 (fun z => sgn f.det * cap m f X Y e z) := by
  obtain ⟨a,b,c,d⟩ := rails m f X Y e h hx hy he
  exact one a b c d f.quadrilateral (roof m f X Y e) (sgn_ne h.nz) (congrArg sgn (center f X Y e))

lemma walls (h : (base f).Solid) (hx : 0 < X) (hy : 0 < Y) (he : 0 < e) (z : Test) :
    cap m f X Y e z + z.face f.c (G f X Y e) (F f X Y e) f.b -
    z.face f.c (G f X Y e) ((1/m.val) • I m f X Y e) ((1/m.val) • f.d) -
    z.face (I m f X Y e) (E m f X Y e) f.a f.d +
    z.face (I m f X Y e) (E m f X Y e) (F f X Y e) (G f X Y e) +
    z.face f.a (m.val • f.b) (m.val • F f X Y e) (E m f X Y e) = z.face f.a f.b f.c f.d := by
  obtain ⟨a,b,c,d⟩ := rails m f X Y e h hx hy he
  obtain ⟨hE,hF,hG,hI⟩ := corners_pos m f X Y e h hx hy he
  have q : D (dropH (E m f X Y e)) (dropH (F f X Y e)) (dropH (G f X Y e)) (dropH (I m f X Y e)) := (roof m f X Y e).dropped hE hF hG hI
  have r := (d.side a).flip
  simp only [cap,slab,side,Test.face,drop_scale _ m.pos,drop_scale _ (one_div_pos.mpr m.pos)]
  rw [(b.side c).rotQ z,(c.side d).flipQ z,r.rotQ z,(d.side a).flipQ z,
    q.rot.rot.rotQ z,q.rot.rotQ z,q.rotQ z]
  ring


open Layout (tint0 tint1 tint2)
variable (u : Args)
lemma peeled (h : (base f).Solid) (hx : 0 < X) (hy : 0 < Y) (he : 0 < e) (hm : u.m=m) (z : Test) :
    cap m f X Y e z + ((g00 f X Y e).disk (tint0 u) z - (g01 m f X Y e).disk (tint0 u) z) +
      ((g11 m f X Y e).disk (tint1 u) z - (g10 m f X Y e).disk (tint1 u) z) =
    (base f).coreCover u z - (g20 m f X Y e).disk (tint2 u) z := by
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
    (z.face f.a (m.val • f.b) (m.val • F f X Y e) (E m f X Y e) +
     z.tri (F f X Y e) ((m.val*u.k.val) • f.b) f.o -
     z.tri (F f X Y e) (u.s.val • E m f X Y e) f.o +
     z.tri f.a (u.s.val • E m f X Y e) f.o)
  rw [← walls m f X Y e h hx hy he z]
  ring


end
end HexMesh.Cone.Sweep.Trident

