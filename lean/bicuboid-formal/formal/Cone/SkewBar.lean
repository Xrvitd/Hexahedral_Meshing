import Cone.BarBound
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


/-- A negative lower difference yields a vector hitting JY and KZ.
The displacements at the other two corners have the right sign. -/
lemma skew_bar (b : LowerPlan p o) (r : b.f.k ≤ 0) :
    ∃ V, TestSide p V ∧ Strut (p 10) (p 6) V ∧ Strut (p 9) (p 5) V := by
  let V := (b.f.a-b.f.k) • b.f.A - b.f.X
  have q := b.matched
  refine ⟨V,?_,⟨(b.f.d-b.f.k)*b.f.D 3,b.f.W 3,mul_pos b.f.id' q.d'.1,q.w'.1,?_⟩,
    ⟨(b.f.a-b.f.k)*b.f.A 3,b.f.X 3,mul_pos b.f.ia q.a'.1,q.x'.1,?_⟩⟩
  · intro f y u
    rcases u.1 with w|w
    · have eq : V = b.f.b • b.f.B - b.f.Y - b.f.k • b.f.A := by
        unfold V;rw [←b.f.xy,sub_smul];abel
      rw [eq,map_sub,map_sub,map_smul,map_smul,q.y'.zero w,sub_zero,smul_eq_mul,smul_eq_mul]
      exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg r (q.a'.nn (y 9))).trans
        (mul_nonneg b.f.hb.le (q.b'.nn (y 8))))
    · rw [show V = _ from b.f.wx.symm,map_sub,map_smul,q.w'.zero w,sub_zero,smul_eq_mul]
      exact mul_nonneg b.f.id'.le (q.d'.nn (y 10))
  · rw [mul_smul,←q.d'.eq,←q.w'.eq];exact b.f.wx
  · rw [mul_smul,←q.a'.eq,←q.x'.eq]

lemma skew_level (v : Vista p o Ω) (r : TestSide p X) (t : Strut (p 9) (p 5) X)
    (s : Support Ω o (p 3) (p 2) (p 1) (p 0) m)
    (y : 0 < m (hom (p 7))) : 0 < m X := by
  obtain ⟨f,w,h,k⟩ := separator v.swap.pic v.down 0
  obtain ⟨a,b,ha,_,eq⟩ := t
  have e : f (hom (p 9)) < 0 := h
  have u : f (hom (p 5)) = 0 := w
  apply through v.swap.pic s y 0 (far_positive v.swap.pic s y 0) (fun j => (k j).le) w _ r.swap
  rw [←eq,map_sub,map_smul,map_smul,u,smul_zero,sub_zero,smul_eq_mul]
  exact mul_neg_of_pos_of_neg ha e

lemma skew_eval {a w : Space} (s : Strut a w X) (z : m (hom w)=0) :
    ∃ c : ℝ, 0 < c ∧ m X = c*m (hom a) := by
  obtain ⟨a,b,ha,_,q⟩ := s
  exact ⟨a,ha,by rw [←q,map_sub,map_smul,map_smul,z,smul_zero,sub_zero,smul_eq_mul]⟩

lemma skew_free (d : Heading p o Ω) (v : Vista p o Ω) (b : LowerPlan p o) (r : b.f.k ≤ 0)
    (z : Flat p 0) (u : ¬Flat p 1) (y : Flat p 2) : False := by
  obtain ⟨V,g,j,k⟩ := skew_bar b r
  obtain ⟨r,s,t,w,eq⟩ := expand4 d.f.nz V
  have q := d.matchP
  have pw : 0 < w := by
    obtain ⟨m,a,h⟩ := v.up
    have e := skew_level v g k a h
    simp only [eq,map_add,map_smul,smul_eq_mul,q.a'.zero a.a0,q.b'.zero a.b0,
      q.d'.zero a.d0,mul_zero,zero_add] at e
    exact pos_of_mul_pos_left e (q.x'.pos h).le
  have tz : t = 0 := by
    obtain ⟨m,a⟩ := (upper_wall v.pic 0).2
    have uq : m (hom (p 10))=0 := (lower_wall v.pic 0).1.zero a.d0 a.c0 ((flat_iff v.pic 0 a).mp z)
    obtain ⟨_,_,e⟩ := skew_eval j a.c0
    rw [uq,mul_zero] at e
    have h := q.d'.pos (bright_wall v.pic v.up 0 a 3 (by decide) (by decide))
    simp only [eq,map_add,map_smul,smul_eq_mul,q.a'.zero a.a0,q.b'.zero a.b0,
      q.x'.zero a.d0,mul_zero,zero_add,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right h.ne'
  rw [tz,zero_smul,add_zero] at eq
  have ps : 0 ≤ s := by
    obtain ⟨m,a⟩ := (upper_wall v.pic 3).2
    have e := g _ (fun i => a.nonneg _ (v.pic.points i)) (onEdge (i:=3) a.d0 a.c0)
    have h := q.b'.pos (bright_wall v.pic v.up 3 a 1 (by decide) (by decide))
    simp only [eq,map_add,map_smul,smul_eq_mul,q.a'.zero a.b0,q.x'.zero a.c0,
      mul_zero,zero_add,add_zero] at e
    exact nonneg_of_mul_nonneg_left e h
  have red : 0 < r+w*d.f.a := by
    obtain ⟨m,a⟩ := (upper_wall v.pic 1).2
    obtain ⟨c,pc,ec⟩ := skew_eval j a.d0
    have e : 0 < m V := ec.symm ▸ mul_pos pc (shine v 1 u a).1
    have h := q.a'.pos (bright_wall v.pic v.up 1 a 0 (by decide) (by decide))
    have x : m d.f.X = d.f.a*m d.f.A := by
      have e := congrArg m d.f.xy
      simp only [map_sub,map_smul,smul_eq_mul,q.b'.zero a.a0,q.y'.zero a.d0,mul_zero] at e
      linarith
    simp only [eq,map_add,map_smul,smul_eq_mul,x,q.b'.zero a.a0,mul_zero,add_zero,
      ←mul_assoc,←add_mul] at e
    exact pos_of_mul_pos_left e h.le
  obtain ⟨m,a⟩ := (upper_wall v.pic 2).2
  obtain ⟨_,_,e⟩ := skew_eval k a.d0
  rw [show m (hom (p 9))=0 from (flat_iff v.pic 2 a).mp y,mul_zero] at e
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
