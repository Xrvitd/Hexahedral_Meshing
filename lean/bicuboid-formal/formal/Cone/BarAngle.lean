import Cone.BarLight
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


/-- With a common lower ruling, the two opposite walls of the
    selected parity cannot both be flat while an intervening one bends. -/
lemma not_blocked (d : Heading p o Ω) (v : Vista p o Ω) (b : LowBars p)
    (z : Flat p 0) (u : ¬Flat p 1) (y : Flat p 2) : False := by
  obtain ⟨V,g⟩ := b
  obtain ⟨r,s,t,w,eq⟩ := expand4 d.f.nz V
  have q := d.matchP
  have pw : 0 < w := by
    obtain ⟨m,a,h⟩ := v.up
    have e := bar_level v g a h
    simp only [eq,map_add,map_smul,smul_eq_mul,q.a'.zero a.a0,q.b'.zero a.b0,
      q.d'.zero a.d0,mul_zero,zero_add] at e
    exact pos_of_mul_pos_left e (q.x'.pos h).le
  have tz : t = 0 := by
    obtain ⟨m,a⟩ := (upper_wall v.pic 0).2
    have e := bar_plane g v 0 a z
    have h := q.d'.pos (bright_wall v.pic v.up 0 a 3 (by decide) (by decide))
    simp only [eq,map_add,map_smul,smul_eq_mul,q.a'.zero a.a0,q.b'.zero a.b0,
      q.x'.zero a.d0,mul_zero,zero_add,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right h.ne'
  rw [tz,zero_smul,add_zero] at eq
  have ps : 0 ≤ s := by
    obtain ⟨m,a⟩ := (upper_wall v.pic 3).2
    have e := bar_test g _ (fun i => a.nonneg _ (v.pic.points i)) (onEdge (i:=3) a.d0 a.c0)
    have h := q.b'.pos (bright_wall v.pic v.up 3 a 1 (by decide) (by decide))
    simp only [eq,map_add,map_smul,smul_eq_mul,q.a'.zero a.b0,q.x'.zero a.c0,
      mul_zero,zero_add,add_zero] at e
    exact nonneg_of_mul_nonneg_left e h
  have red : 0 < r+w*d.f.a := by
    obtain ⟨m,a⟩ := (upper_wall v.pic 1).2
    have e := bar_pos g v 1 a u
    have h := q.a'.pos (bright_wall v.pic v.up 1 a 0 (by decide) (by decide))
    have x : m d.f.X = d.f.a*m d.f.A := by
      have e := congrArg m d.f.xy
      simp only [map_sub,map_smul,smul_eq_mul,q.b'.zero a.a0,q.y'.zero a.d0,mul_zero] at e
      linarith
    simp only [eq,map_add,map_smul,smul_eq_mul,x,q.b'.zero a.a0,mul_zero,add_zero,
      ←mul_assoc,←add_mul] at e
    exact pos_of_mul_pos_left e h.le
  obtain ⟨m,a⟩ := (upper_wall v.pic 2).2
  have e := bar_plane g v 2 a y
  have h := q.a'.pos (bright_wall v.pic v.up 2 a 0 (by decide) (by decide))
  have ma : m d.f.A = m d.f.B := by
    simpa only [map_add,q.c'.zero a.a0,q.d'.zero a.b0,add_zero] using congrArg m d.f.top
  have x : m d.f.X = (d.f.a-d.f.k)*m d.f.A := by
    have e := congrArg m d.f.wx
    simp only [map_sub,map_smul,smul_eq_mul,q.d'.zero a.b0,q.w'.zero a.c0,mul_zero] at e
    linarith
  simp only [eq,map_add,map_smul,smul_eq_mul,x,←ma,←mul_assoc,←add_mul] at e
  have ex := (mul_eq_zero.mp e).resolve_right h.ne'
  linarith only [ex,red,ps,mul_nonpos_of_nonneg_of_nonpos pw.le d.sign]
end
end HexMesh.Cone.Collar.Window
