import Cone.Flap
namespace HexMesh.Cone.Sweep.Flap
noncomputable section
open Collar Proj Filter Topology Equator Params
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
variable (m : Scale) (f : Frame4) (e : ℝ)


lemma center_pos (h : (base f).Solid) (he : 0 < e) : 0 < P f e 3 :=
  by
    simp only [P,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have b : 0 < f.b 3 := h.b
    have d : 0 < f.d 3 := h.d
    have o : 0 < f.o 3 := h.o
    positivity

lemma corners_pos (h : (base f).Solid) (he : 0 < e) :
    0 < E m f e 3 ∧ 0 < F f e 3 ∧ 0 < G f e 3 ∧ 0 < I m f e 3 := by
  have r := center_pos f e h he
  have a : 0 < f.a 3 := h.a
  have b : 0 < f.b 3 := h.b
  have c : 0 < f.c 3 := h.c
  have d : 0 < f.d 3 := h.d
  have pm := m.pos
  simp only [E,F,G,I,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

lemma frames_pos (h : (base f).Solid) (he : 0 < e) :
    (g00 f e).Pos ∧ (g01 m f e).Pos ∧ (g10 m f e).Pos ∧
      (g11 m f e).Pos ∧ (g20 m f e).Pos := by
  obtain ⟨x,y,z,u⟩ := corners_pos m f e h he
  simp only [Frame4.Pos,c00,c01,c10,c11,c20]
  have i : 0 < ((1/m.val) • I m f e) 3 := by
    simp only [Pi.smul_apply,smul_eq_mul];exact mul_pos (one_div_pos.mpr m.pos) u
  have r : 0 < ((1/m.val) • f.d) 3 := by
    simp only [Pi.smul_apply,smul_eq_mul];exact mul_pos (one_div_pos.mpr m.pos) h.d
  have a : 0 < (m.val • F f e) 3 := by
    simp only [Pi.smul_apply,smul_eq_mul];exact mul_pos m.pos y
  exact ⟨⟨h.c,z,y,h.b,h.o⟩,⟨h.c,z,i,r,h.o⟩,⟨u,x,h.a,h.d,h.o⟩,⟨u,x,y,z,h.o⟩,
    ⟨h.a,by have h1 := h.b; have m0 := m.pos; change 0 < m.val*f.b 3; exact mul_pos m0 h1,a,x,h.o⟩⟩


def cap (z : Test) := slab z (f.a,E m f e) (f.b,F f e) (f.c,G f e) (f.d,I m f e)
lemma rails (h : (base f).Solid) (he : 0 < e) :
    Runs (P f e) (f.a,E m f e) ∧ Runs (P f e) (f.b,F f e) ∧
    Runs (P f e) (f.c,G f e) ∧ Runs (P f e) (f.d,I m f e) := by
  obtain ⟨a,b,c,d⟩ := corners_pos m f e h he
  exact ⟨⟨h.a,a,_,m.pos,rfl⟩,⟨h.b,b,_,zero_lt_one,by simp [F]⟩,
    ⟨h.c,c,_,zero_lt_one,by simp [G]⟩,⟨h.d,d,_,m.pos,rfl⟩⟩

lemma roof : Diag (E m f e) (F f e) (G f e) (I m f e) :=
  Diag.unit (by unfold E F G I Frame4.c;abel)

lemma cap_solid (h : (base f).Solid) (he : 0 < e) :
    Realizes 1 (fun z => sgn f.det * cap m f e z) := by
  obtain ⟨a,b,c,d⟩ := rails m f e h he
  exact one a b c d f.quadrilateral (roof m f e) (sgn_ne h.nz) (congrArg sgn (center f e))

lemma walls (h : (base f).Solid) (he : 0 < e) (z : Test) :
    cap m f e z + z.face f.c (G f e) (F f e) f.b -
    z.face f.c (G f e) ((1/m.val) • I m f e) ((1/m.val) • f.d) -
    z.face (I m f e) (E m f e) f.a f.d +
    z.face (I m f e) (E m f e) (F f e) (G f e) +
    z.face f.a (m.val • f.b) (m.val • F f e) (E m f e) = z.face f.a f.b f.c f.d := by
  obtain ⟨a,b,c,d⟩ := rails m f e h he
  obtain ⟨hE,hF,hG,hI⟩ := corners_pos m f e h he
  have q : D (dropH (E m f e)) (dropH (F f e)) (dropH (G f e)) (dropH (I m f e)) := (roof m f e).dropped hE hF hG hI
  have r := (d.side a).flip
  simp only [cap,slab,side,Test.face,drop_scale _ m.pos,drop_scale _ (one_div_pos.mpr m.pos)]
  rw [(b.side c).rotQ z,(c.side d).flipQ z,r.rotQ z,(d.side a).flipQ z,
    q.rot.rot.rotQ z,q.rot.rotQ z,q.rotQ z]
  ring


end
end HexMesh.Cone.Sweep.Flap
