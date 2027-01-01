import S488.Pair

/-! The apex can be moved, without touching the boundary, to a place where the
three-disk hub works and where the star works for the faces `WDAX` and `WDCZ`. -/
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
variable {p : Positions} {o x : Space} {Ω : Set Space}

lemma sgn_back {u t : ℝ} (h : 0 < (sgn u : ℝ)*t) : sgn t = sgn u := by
  rcases lt_trichotomy u 0 with k|k|k
  · rw [sgn_neg k] at h ⊢
    exact sgn_neg (by push_cast at h;linarith only [h])
  · rw [k,sgn_zero] at h
    simp at h
  · rw [sgn_pos k] at h ⊢
    exact sgn_pos (by simpa using h)

/-- A form that is zero at `W` and positive at `X`. Every apex on its positive
side satisfies the condition `Tip`. -/
lemma tip_form (a : Vista p o Ω) : ∃ ψ : FormH, 0 < ψ (hom (p 7)) ∧ ψ (hom (p 4)) = 0 ∧
    ∀ x, sense p x 0 = sense p o 0 → 0 < ψ (hom x) → Tip p x := by
  obtain ⟨l,s,y⟩ := a.up
  have hw : 0 < l (hom (p 4)) := outer_positive a.pic s y 3
  have hz : 0 < l (hom (p 5)) := outer_positive a.pic s y 2
  let T : H := (l (hom (p 7)))⁻¹ • hom (p 7) + (l (hom (p 5)))⁻¹ • hom (p 5)
  let ψ : FormH := (sense p o 0 : ℝ) • plane (hom (p 4)) (hom (p 3)) T
  have ev (z : H) : ψ z = (sense p o 0 : ℝ) * vol (hom (p 4)) (hom (p 3)) T z := rfl
  refine ⟨ψ,?_,?_,?_⟩
  · obtain ⟨α,β,γ,δ,hα,hβ,hγ,hδ,eq⟩ := a.pic.good.1 3
    obtain ⟨f,u⟩ := a.pic.support 3
    have fz : 0 < f (hom (p 5)) := (upper_lamp a.pic a.up 3
      ⟨u.pos,u.b0,u.c0,u.d0,u.a0,u.nonneg⟩).2.1
    have turn : J (p 4) (p 0) (p 7) (p 5) = -sense p o 0 :=
      (nearer u (a.pic.good.2.1 3) fz).trans ((a.pic.good.2.2 3).trans (by simp [winding]))
    have pos := pos_oriented (show J (p 4) (p 0) (p 7) (p 5) ≠ 0 by
      rw [turn];exact neg_ne_zero.mpr (a.pic.good.2.1 0))
    rw [show sgn (orient (p 4) (p 0) (p 7) (p 5)) = -sense p o 0 from turn] at pos
    have e := congrArg (plane (hom (p 4)) (hom (p 7)) (hom (p 5))) eq
    have c1 : plane (hom (p 4)) (hom (p 7)) (hom (p 5)) (hom (p 3)) =
        vol (hom (p 4)) (hom (p 3)) (hom (p 7)) (hom (p 5)) := (cycle _ _ _ _).symm
    have c2 : plane (hom (p 4)) (hom (p 7)) (hom (p 5)) (hom (p 0)) =
        orient (p 4) (p 0) (p 7) (p 5) := (cycle _ _ _ _).symm
    have e' : γ * vol (hom (p 4)) (hom (p 3)) (hom (p 7)) (hom (p 5)) =
        β * orient (p 4) (p 0) (p 7) (p 5) := by
      rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul] at e
      change α • plane _ _ _ (hom (p 4)) + γ • plane _ _ _ (hom (p 3)) =
        β • plane _ _ _ (hom (p 0)) + δ • plane _ _ _ (hom (p 7)) at e
      rw [p₁,p₂,c1,c2] at e
      simpa only [smul_eq_mul,mul_zero,zero_add,add_zero] using e
    have v : vol (hom (p 4)) (hom (p 3)) (hom (p 7)) (hom (p 5)) =
        β/γ * orient (p 4) (p 0) (p 7) (p 5) := by
      field_simp
      linarith only [e']
    rw [ev,swap₃,vadd,vmul,vmul,on₃,mul_zero,zero_add,v]
    have q := mul_pos (mul_pos (inv_pos.mpr hz) (div_pos hβ hγ)) pos
    push_cast at q
    linarith only [q]
  · rw [ev,on₁,mul_zero]
  · intro x same hx b c d b' c' d' r1 r2
    have e1 := congrArg l r1
    have e2 := congrArg l r2
    simp only [map_add,map_smul,smul_eq_mul,s.a0,s.c0,s.d0,mul_zero,zero_add,add_zero] at e1 e2
    have t : d • hom (p 7) + d' • hom (p 5) = l (hom (p 4)) • T := by
      have d1 : l (hom (p 4))*(l (hom (p 7)))⁻¹ = d := by
        rw [e1,mul_assoc,mul_inv_cancel₀ y.ne',mul_one]
      have d2 : l (hom (p 4))*(l (hom (p 5)))⁻¹ = d' := by
        rw [e2,mul_assoc,mul_inv_cancel₀ hz.ne',mul_one]
      simp only [T,smul_add,smul_smul,d1,d2]
    have h := vol_sgn (hom (p 4)) (hom (p 3)) T (hom x) zero_lt_one zero_lt_one hw zero_lt_one
    simp only [one_smul] at h
    rw [t,h,same]
    exact sgn_back hx

lemma ev4 (f : FormH) {y a b c d : H} {i j k r : ℝ} (e : y = i • a + j • b + k • c + r • d) :
    f y = i*f a + j*f b + k*f c + r*f d := by
  rw [e];simp only [map_add,map_smul,smul_eq_mul]

lemma under {x a r : ℝ} (h : x*a+r=0) (ha : 0 < a) (hr : 0 < r) : x < 0 := by
  by_contra! g
  linarith only [h,hr,mul_nonneg g ha.le]

/-- Coordinates in the basis `Y,Z,B,J`: a starting place on the edge `XW` and
the direction of `C`. -/
lemma footing (a : Vista p o Ω) (u : ¬Flat p 0) (v : ¬Flat p 1) :
    ∃ c₁ c₂ c₃ c₄ : ℝ, hom (p 1) = c₁ • hom (p 6) + c₂ • hom (p 5) + c₃ • hom (p 2) +
      c₄ • hom (p 10) ∧ c₁ < 0 ∧
    ∃ r s : ℝ, 0 < r ∧ 0 ≤ s ∧ ∃ q₁ q₂ q₃ q₄ : ℝ,
      r • hom (p 7) + s • hom (p 4) = q₁ • hom (p 6) + q₂ • hom (p 5) + q₃ • hom (p 2) +
        q₄ • hom (p 10) ∧ q₁ ≤ 0 ∧ q₂ < 0 ∧ 0 < q₃ ∧ 0 < q₄ := by
  have nd : vol (hom (p 6)) (hom (p 5)) (hom (p 2)) (hom (p 10)) ≠ 0 := v
  obtain ⟨F0,s0⟩ := (upper_wall a.pic 0).2
  obtain ⟨F1,s1⟩ := (upper_wall a.pic 1).2
  obtain ⟨F2,s2⟩ := (upper_wall a.pic 2).2
  obtain ⟨F3,s3⟩ := (upper_wall a.pic 3).2
  obtain ⟨G,g⟩ := (upper_wall a.swap.pic 3).2
  -- zeros
  have z0Y : F0 (hom (p 6)) = 0 := s0.c0
  have z0B : F0 (hom (p 2)) = 0 := s0.b0
  have z0X : F0 (hom (p 7)) = 0 := s0.d0
  have z1Y : F1 (hom (p 6)) = 0 := s1.d0
  have z1Z : F1 (hom (p 5)) = 0 := s1.c0
  have z1B : F1 (hom (p 2)) = 0 := s1.a0
  have z1C : F1 (hom (p 1)) = 0 := s1.b0
  have z2Z : F2 (hom (p 5)) = 0 := s2.d0
  have z2W : F2 (hom (p 4)) = 0 := s2.c0
  have z2C : F2 (hom (p 1)) = 0 := s2.a0
  have z3X : F3 (hom (p 7)) = 0 := s3.c0
  have z3W : F3 (hom (p 4)) = 0 := s3.d0
  have zGY : G (hom (p 6)) = 0 := g.d0
  have zGZ : G (hom (p 5)) = 0 := g.c0
  have zGJ : G (hom (p 10)) = 0 := g.a0
  -- positive values
  have p0Z : 0 < F0 (hom (p 5)) := (upper_lamp a.pic a.up 0 s0).1
  have p0J : 0 < F0 (hom (p 10)) := (shine a 0 u s0).2
  have p1W : 0 < F1 (hom (p 4)) := (upper_lamp a.pic a.up 1 s1).1
  have p1X : 0 < F1 (hom (p 7)) := (upper_lamp a.pic a.up 1 s1).2.1
  have p1J : 0 < F1 (hom (p 10)) := (shine a 1 v s1).1
  have p2Y : 0 < F2 (hom (p 6)) := (upper_lamp a.pic a.up 2 s2).2.1
  have p2J : 0 < F2 (hom (p 10)) := (upper_lamp a.pic a.up 2 s2).2.2.2
  have p2B : 0 < F2 (hom (p 2)) := bright_wall a.pic a.up 2 s2 1 (by decide) (by decide)
  have p3Z : 0 < F3 (hom (p 5)) := (upper_lamp a.pic a.up 3 s3).2.1
  have p3J : 0 < F3 (hom (p 10)) := (upper_lamp a.pic a.up 3 s3).2.2.1
  have p3B : 0 < F3 (hom (p 2)) := bright_wall a.pic a.up 3 s3 1 (by decide) (by decide)
  have pGW : 0 < G (hom (p 4)) := (upper_lamp a.swap.pic a.down 3 g).1
  have pGX : 0 < G (hom (p 7)) := (upper_lamp a.swap.pic a.down 3 g).2.1
  have fg := shine a.swap 3 (fun t => v ((flat_swap p 1).mp t)) g
  have pGB : 0 < G (hom (p 2)) := fg.1
  have pGC : 0 < G (hom (p 1)) := fg.2
  obtain ⟨x₁,x₂,x₃,x₄,ex⟩ := expand4 nd (hom (p 7))
  obtain ⟨w₁,w₂,w₃,w₄,ew⟩ := expand4 nd (hom (p 4))
  obtain ⟨c₁,c₂,c₃,c₄,ec⟩ := expand4 nd (hom (p 1))
  -- the point X
  have x4 : 0 < x₄ := by
    have e := ev4 F1 ex
    rw [z1Y,z1Z,z1B] at e
    exact pos_of_mul_pos_left (by linarith only [e,p1X] : 0 < x₄*F1 (hom (p 10))) p1J.le
  have x3 : 0 < x₃ := by
    have e := ev4 G ex
    rw [zGY,zGZ,zGJ] at e
    exact pos_of_mul_pos_left (by linarith only [e,pGX] : 0 < x₃*G (hom (p 2))) pGB.le
  have x2 : x₂ < 0 := by
    have e := ev4 F0 ex
    rw [z0Y,z0B,z0X] at e
    exact under (by linarith only [e] : x₂*F0 (hom (p 5))+x₄*F0 (hom (p 10))=0) p0Z
      (mul_pos x4 p0J)
  -- the point W
  have w4 : 0 < w₄ := by
    have e := ev4 F1 ew
    rw [z1Y,z1Z,z1B] at e
    exact pos_of_mul_pos_left (by linarith only [e,p1W] : 0 < w₄*F1 (hom (p 10))) p1J.le
  have w3 : 0 < w₃ := by
    have e := ev4 G ew
    rw [zGY,zGZ,zGJ] at e
    exact pos_of_mul_pos_left (by linarith only [e,pGW] : 0 < w₃*G (hom (p 2))) pGB.le
  have w1 : w₁ < 0 := by
    have e := ev4 F2 ew
    rw [z2Z,z2W] at e
    exact under (by linarith only [e] : w₁*F2 (hom (p 6))+
      (w₃*F2 (hom (p 2))+w₄*F2 (hom (p 10)))=0) p2Y (add_pos (mul_pos w3 p2B) (mul_pos w4 p2J))
  -- the point C
  have c3 : 0 < c₃ := by
    have e := ev4 G ec
    rw [zGY,zGZ,zGJ] at e
    exact pos_of_mul_pos_left (by linarith only [e,pGC] : 0 < c₃*G (hom (p 2))) pGB.le
  have c4 : c₄ = 0 := by
    have e := ev4 F1 ec
    rw [z1Y,z1Z,z1B,z1C] at e
    exact (mul_eq_zero.mp (by linarith only [e] : c₄*F1 (hom (p 10))=0)).resolve_right p1J.ne'
  have c1 : c₁ < 0 := by
    have e := ev4 F2 ec
    rw [z2Z,z2C,c4] at e
    exact under (by linarith only [e] : c₁*F2 (hom (p 6))+c₃*F2 (hom (p 2))=0) p2Y
      (mul_pos c3 p2B)
  refine ⟨c₁,c₂,c₃,c₄,ec,c1,?_⟩
  rcases le_or_gt x₁ 0 with h|h
  · exact ⟨1,0,zero_lt_one,le_rfl,x₁,x₂,x₃,x₄,by rw [one_smul,zero_smul,add_zero];exact ex,h,x2,x3,x4⟩
  have q3 : 0 < -w₁*x₃+x₁*w₃ := add_pos (mul_pos (neg_pos.mpr w1) x3) (mul_pos h w3)
  have q4 : 0 < -w₁*x₄+x₁*w₄ := add_pos (mul_pos (neg_pos.mpr w1) x4) (mul_pos h w4)
  have eq : -w₁ • hom (p 7) + x₁ • hom (p 4) = (0:ℝ) • hom (p 6) + (-w₁*x₂+x₁*w₂) • hom (p 5) +
      (-w₁*x₃+x₁*w₃) • hom (p 2) + (-w₁*x₄+x₁*w₄) • hom (p 10) := by
    rw [ex,ew]
    funext k
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨-w₁,x₁,neg_pos.mpr w1,h.le,0,_,_,_,eq,le_rfl,?_,q3,q4⟩
  have e := ev4 F3 eq
  rw [map_add,map_smul,map_smul,z3X,z3W,smul_zero,smul_zero] at e
  exact under (by linarith only [e] : (-w₁*x₂+x₁*w₂)*F3 (hom (p 5))+
    ((-w₁*x₃+x₁*w₃)*F3 (hom (p 2))+(-w₁*x₄+x₁*w₄)*F3 (hom (p 10)))=0) p3Z
    (add_pos (mul_pos q3 p3B) (mul_pos q4 p3J))

/-- `aimLit` with the additional condition `Tip`. -/
theorem aimStar (a : Vista p o Ω) (h : CanAim p) :
    ∃ x, Admissible p x ∧ outside p x = outside p o ∧ OpenRay p x ∧ LitAt p Ω o x ∧ Tip p x := by
  obtain ⟨ψ,ψX,ψW,tip⟩ := tip_form a
  choose f k using a.pic.support
  have done {X : H} (px : 0 < X 3) (py : 0 < ψ X) (all : ∀ i, 0 < f i X)
      (ray : OpenRay p (dropH X)) :
      ∃ x, Admissible p x ∧ outside p x = outside p o ∧ OpenRay p x ∧ LitAt p Ω o x ∧ Tip p x := by
    have r : Rep X (dropH X) := ⟨px,rfl⟩
    have lit : LitAt p Ω o (dropH X) := fun i => ⟨_,k i,r.from_pos (all i)⟩
    obtain ⟨ad,out⟩ := same_origin a.pic lit
    exact ⟨_,ad,out,ray,lit,tip _ (nearer (k 0) (a.pic.good.2.1 0) (r.from_pos (all 0)))
      (r.from_pos py)⟩
  by_cases v : Flat p 1
  · have t1 := small_linear (show 0 < hom (p 7) 3 from zero_lt_one) (hom o 3)
    obtain ⟨t,pt,px,py⟩ := (small_pos.and (t1.and (small_linear ψX (ψ (hom o))))).exists
    refine done (X:=hom (p 7) + t • hom o) px ?_ (fun i => ?_) (flat_move a v _)
    · rw [map_add,map_smul,smul_eq_mul];exact py
    · rw [map_add,map_smul,smul_eq_mul]
      exact add_pos_of_nonneg_of_pos ((k i).nonneg _ (a.pic.points _)) (mul_pos pt (k i).pos)
  obtain ⟨c₁,c₂,c₃,c₄,ec,hc,r,s,hr,hs,q₁,q₂,q₃,q₄,eq,h₁,h₂,h₃,h₄⟩ :=
    footing a (h.resolve_left v) v
  have nd : vol (hom (p 6)) (hom (p 5)) (hom (p 2)) (hom (p 10)) ≠ 0 := v
  obtain ⟨o₁,o₂,o₃,o₄,eo⟩ := expand4 nd (hom o)
  obtain ⟨δ,hδ,kδ⟩ := (small_pos.and (small_linear (neg_pos.mpr hc) (-o₁))).exists
  let V : H := hom (p 1) + δ • hom o
  let Q : H := r • hom (p 7) + s • hom (p 4)
  have ψQ : 0 < ψ Q := by
    simp only [Q,map_add,map_smul,smul_eq_mul,ψW,mul_zero,add_zero]
    exact mul_pos hr ψX
  have Q3 : 0 < Q 3 := by
    change 0 < r*1+s*1
    linarith only [hr,hs]
  obtain ⟨t,ht,p2,p3,p4,p5,p6⟩ := (small_pos.and
    ((small_linear (neg_pos.mpr h₂) (-(c₂+δ*o₂))).and ((small_linear h₃ (c₃+δ*o₃)).and
    ((small_linear h₄ (c₄+δ*o₄)).and ((small_linear ψQ (ψ V)).and
      (small_linear Q3 (V 3))))))).exists
  have p1 : q₁+t*(c₁+δ*o₁) < 0 := by linarith only [h₁,mul_pos ht kδ]
  have ex : Q + t • V = (q₁+t*(c₁+δ*o₁)) • hom (p 6) + (q₂+t*(c₂+δ*o₂)) • hom (p 5) +
      (q₃+t*(c₃+δ*o₃)) • hom (p 2) + (q₄+t*(c₄+δ*o₄)) • hom (p 10) := by
    simp only [Q,V]
    rw [eq,ec,eo]
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have g : Clear (hom (p 6)) (hom (p 5)) (hom (p 2)) (hom (p 10)) (Q + t • V) := by
    refine ⟨-(q₁+t*(c₁+δ*o₁))/(q₄+t*(c₄+δ*o₄)),-(q₂+t*(c₂+δ*o₂))/(q₄+t*(c₄+δ*o₄)),
      (q₃+t*(c₃+δ*o₃))/(q₄+t*(c₄+δ*o₄)),1/(q₄+t*(c₄+δ*o₄)),div_pos (neg_pos.mpr p1) p4,
      div_nonneg (by linarith only [p2]) p4.le,div_pos p3 p4,(one_div_pos.mpr p4).le,?_⟩
    rw [ex]
    have n4 := p4.ne'
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  refine done (X:=Q + t • V) p6 ?_ (fun i => ?_) (g.reframe (Rep.unit _) (Rep.unit _)
    (Rep.unit _) (Rep.unit _) ⟨p6,rfl⟩ (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _)
    (Rep.unit _))
  · rw [map_add,map_smul,smul_eq_mul];exact p5
  · simp only [Q,V,map_add,map_smul,smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (add_nonneg
      (mul_nonneg hr.le ((k i).nonneg _ (a.pic.points _)))
      (mul_nonneg hs ((k i).nonneg _ (a.pic.points _))))
      (mul_pos ht (add_pos_of_nonneg_of_pos ((k i).nonneg _ (a.pic.points _))
        (mul_pos hδ (k i).pos)))
end
end HexMesh.Cone.Collar.Window
#print axioms HexMesh.Cone.Collar.Window.aimStar
