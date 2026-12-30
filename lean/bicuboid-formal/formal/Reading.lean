import Cone.TriBound
import Mathlib.Tactic.FieldSimp

/-! Reading aids for the paper. Import the existing construction without changing it.
    Lines are projective: the homogeneous vector at a meeting point is nonzero
    but its last coordinate may vanish. -/
namespace HexMesh.Cone.Paper
noncomputable section

def onLine (x : H) (a b : Space) : Prop :=
  ∃ r s : ℝ, x = r • hom a + s • hom b

def joint (p q : Shape) : Prop :=
  ∃ x : H, x ≠ 0 ∧ onLine x p.A p.B ∧ onLine x p.C p.D ∧ onLine x q.C q.D

def horizon (p : Shape) : H := hom p.A - p.b • hom p.B

lemma horizon_ne (p : Shape) : horizon p ≠ 0 := by
  intro e
  have h := p.independent 1 (-p.b) 0 0 (by simpa [horizon,sub_eq_add_neg] using e)
  exact one_ne_zero h.1

lemma horizon_on (p : Shape) : onLine (horizon p) p.C p.D := by
  refine ⟨-p.c, p.d, ?_⟩
  unfold horizon
  rw [neg_smul]
  have eq := p.diagonal
  calc
    _ = (hom p.A + p.c • hom p.C) - p.b • hom p.B - p.c • hom p.C := by abel
    _ = _ := by rw [eq]; abel

lemma direction (p : Shape) (u v : ℝ)
    (h : onLine (u • hom p.A + v • hom p.B) p.C p.D) :
    v = -u * p.b := by
  obtain ⟨r,s,e⟩ := h
  have g : (p.c*u+r) • hom p.A + (p.c*v-r*p.b) • hom p.B +
      (-p.c*s-r*p.d) • hom p.D + (0:ℝ) • hom p.O = 0 := by
    funext k
    have l := congrFun e k
    have m := congrFun p.diagonal k
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at *
    linear_combination p.c*l + r*m
  obtain ⟨hu,hv,_,_⟩ := p.independent _ _ _ _ g
  apply mul_left_cancel₀ p.hc.ne'
  linear_combination hv + p.b*hu

theorem common_point_iff (p q : Shape) (ha : p.A = q.A) (hb : p.B = q.B) :
    joint p q ↔ p.b = q.b := by
  constructor
  · rintro ⟨x,nz,⟨u,v,rfl⟩,l,r⟩
    have s := direction p u v l
    rw [ha,hb] at r
    have t := direction q u v r
    have un : -u ≠ 0 := by
      intro h
      have h' : u=0 := neg_eq_zero.mp h
      simp [h',s] at nz
    exact mul_left_cancel₀ un (s.symm.trans t)
  · intro he
    have e : horizon p = horizon q := by unfold horizon; rw [ha,hb,he]
    exact ⟨_, horizon_ne p, ⟨1, -p.b, by simp [horizon,sub_eq_add_neg]⟩,
      horizon_on p, e.symm ▸ horizon_on q⟩

theorem ideal_iff (p : Shape) : horizon p 3 = 0 ↔ p.b = 1 := by
  change (1:ℝ)-p.b*1 = 0 ↔ p.b = 1
  rw [mul_one,sub_eq_zero,eq_comm]

def tick (p : Shape) (t : ℝ) := p.b*t/(1-t+p.b*t)

lemma metric (p : Shape) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    dropH ((1-t) • hom p.A + (p.b*t) • hom p.B) =
      (1-tick p t) • p.A + tick p t • p.B := by
  have pos : 0 < 1-t+p.b*t := by
    rcases lo.eq_or_lt with h|h
    · rw [←h]; simp
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hi) (mul_pos p.hb h)
  funext k
  change ((1-t)*hom p.A k.castSucc + p.b*t*hom p.B k.castSucc) /
    ((1-t)*1+p.b*t*1) = (1-tick p t)*p.A k + tick p t*p.B k
  have hom_at (a : Space) : hom a k.castSucc = a k := by fin_cases k <;> rfl
  rw [hom_at,hom_at,mul_one,mul_one]
  unfold tick
  have nz := pos.ne'
  have t0 : 1 - p.b*t/(1-t+p.b*t) = (1-t)/(1-t+p.b*t) := by
    rw [sub_eq_iff_eq_add, ← add_div, div_self nz]
  rw [t0,add_div,div_mul_eq_mul_div,div_mul_eq_mul_div]

lemma half_tick (p : Shape) : tick p (1/2) = p.b/(1+p.b) := by
  unfold tick
  have u : 0 < 1-1/2+p.b*(1/2) := by linarith [p.hb]
  have v : 0 < 1+p.b := by linarith [p.hb]
  rw [div_eq_div_iff u.ne' v.ne']
  ring

theorem one_tick_iff (p q : Shape) (ha : p.A = q.A) (hb : p.B = q.B) :
    tick p (1/2) = tick q (1/2) ↔ joint p q := by
  rw [common_point_iff p q ha hb, half_tick, half_tick]
  rw [div_eq_div_iff (show 1+p.b ≠ 0 by linarith [p.hb])
    (show 1+q.b ≠ 0 by linarith [q.hb])]
  constructor <;> intro h <;> linarith

theorem agreement (p q : Shape) (ha : p.A = q.A) (hb : p.B = q.B)
    (e : joint p q) (t : ℝ) : tick p t = tick q t := by
  unfold tick
  rw [(common_point_iff p q ha hb).mp e]



/- The tilted block. All arguments here are the already scaled vectors in H.
   reg is affine independence in homogeneous coordinates, preserved by
   multiplication of the four representatives by positive scalars. -/
def on (x a b : H) : Prop := ∃ r s : ℝ, x = r • a + s • b

def three (x a b c d e f : H) : Prop :=
  x ≠ 0 ∧ on x a b ∧ on x c d ∧ on x e f

theorem tilt_three_points {A B C D Y Z P : H} {m : ℝ}
    (hm : 0 < m) (left : A + C = m • B + D) (right : A + Y = B + Z)
    (reg : ∀ a b z p : ℝ, a • A + b • B + z • Z + p • P = 0 →
      a=0 ∧ b=0 ∧ z=0 ∧ p=0) :
    let E := A + m • P
    let F := B + P
    let G := Y + P
    let H' := Z + m • P
    let U := A - m • B
    let V := Z - A
    E + G = F + H' ∧
    three U A B C D E F ∧
    three P Y G F B H' Z ∧
    three V E H' Z A G F := by
  dsimp
  have hU : A - m • B ≠ 0 := by
    intro e
    exact one_ne_zero (reg 1 (-m) 0 0 (by simpa [sub_eq_add_neg] using e)).1
  have hP : P ≠ 0 := by
    intro e
    exact one_ne_zero (reg 0 0 0 1 (by simp [e])).2.2.2
  have hV : Z - A ≠ 0 := by
    intro e
    have e' : Z=A := sub_eq_zero.mp e
    exact one_ne_zero (reg (-1) 0 1 0 (by simp [e'])).2.2.1
  have zl : A - m • B = D - C := by
    calc
      _ = A + C - (m • B + C) := by abel
      _ = _ := by rw [left]; abel
  have zr : Z - A = Y - B := by
    calc
      _ = B + Z - (B + A) := by abel
      _ = _ := by rw [← right]; abel
  refine ⟨?_, ⟨hU,⟨1,-m,?_⟩,⟨-1,1,?_⟩,⟨1,-m,?_⟩⟩,
    ⟨hP,⟨-1,1,?_⟩,⟨1,-1,?_⟩,⟨m⁻¹,-m⁻¹,?_⟩⟩,
    ⟨hV,⟨-1,1,?_⟩,⟨1,-1,?_⟩,⟨1,-1,?_⟩⟩⟩
  · calc
      _ = A + Y + (P + m • P) := by abel
      _ = _ := by rw [right]; abel
  · simp [sub_eq_add_neg]
  · rw [zl]; simp only [neg_smul,one_smul]; abel
  · simp only [neg_smul,one_smul,smul_add]; abel
  · simp only [neg_smul,one_smul]; abel
  · simp only [neg_smul,one_smul]; abel
  · rw [neg_smul,smul_add,smul_smul,inv_mul_cancel₀ hm.ne',one_smul]; abel
  · simp only [neg_smul,one_smul]; abel
  · simp [sub_eq_add_neg]
  · rw [zr]; simp only [neg_smul,one_smul]; abel

/- An optional picture of the cut. Any linear functional with these basis
   values places the four base points strictly on one side of the cutting
   plane, P strictly on the other, and the entire line UV in the plane. -/
theorem cutting_plane {A B Y Z P : H} {m : ℝ}
    (hm : 0 < m) (right : A + Y = B + Z)
    (l : H →ₗ[ℝ] ℝ) (ha : l A=m) (hb : l B=1) (hz : l Z=m) (hp : l P= -1) :
    0 < l A ∧ 0 < l B ∧ 0 < l Y ∧ 0 < l Z ∧ l P < 0 ∧
    l (A+m • P) = 0 ∧ l (B+P) = 0 ∧ l (Y+P) = 0 ∧ l (Z+m • P) = 0 ∧
    l (A-m • B) = 0 ∧ l (Z-A) = 0 := by
  have hy : l Y = 1 := by
    have e := congrArg l right
    rw [map_add,map_add,ha,hb,hz] at e
    linarith
  simp [ha,hb,hy,hz,hp,hm]


/-- The basis used in the three-point proof is available for the exact
    pole of the uniform template. -/
theorem pole_basis (q : Axes) (hq : q.Solid) (a b z w : ℝ)
    (h : a • q.a + b • q.b + z • q.d + w • q.pole = 0) :
    a=0 ∧ b=0 ∧ z=0 ∧ w=0 := by
  have ee : a • q.a + (b+2*w) • q.b + (z+2*w) • q.d + w • q.o = 0 := by
    funext i
    have e := congrFun h i
    simp only [Axes.pole,Axes.c,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,Pi.zero_apply] at *
    linear_combination e
  obtain ⟨v₁,v₂,v₃,v₄⟩ := Collar.independent4 hq.nz _ _ _ _ ee
  exact ⟨v₁,by linarith,by linarith,v₄⟩

theorem plane_exists (q : Axes) (hq : q.Solid) (m : ℝ) :
    ∃ l : H →ₗ[ℝ] ℝ, l q.a=m ∧ l q.b=1 ∧ l q.d=m ∧ l q.pole= -1 := by
  let f : H →ₗ[ℝ] ℝ := {
    toFun := fun x => m*x 3 + (1-m)*x 0 - (3+3*m)*x 2
    map_add' := by intros; simp only [Pi.add_apply]; ring
    map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  let l := f.comp (Axes.chart hq.nz).symm.toLinearMap
  have ev (x : H) : l (q.toMap x) = m*x 3 + (1-m)*x 0 - (3+3*m)*x 2 := by
    change f ((Axes.chart hq.nz).symm (Axes.chart hq.nz x)) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  have ha : l q.a=m := by rw [←q.pointA, ev]; simp [hom,a0]
  have hb : l q.b=1 := by rw [←q.pointB, ev]; simp [hom,b0]
  have hd : l q.d=m := by rw [←q.pointD, ev]; simp [hom,d0]
  have ho : l q.o=m-(3+3*m) := by rw [←q.pointO, ev]; simp [hom,o0]
  refine ⟨l,ha,hb,hd,?_⟩
  simp only [Axes.pole,Axes.c,map_add,map_sub,ha,hb,hd,ho]
  ring


/-- The intermediate vertex is identical on both sides. This identity
    alone does not imply valid cells. Positivity is checked separately. -/
theorem meet (W S T L R : H) (q f g r : ℝ) (hr : 0 < r)
    (h : R-L = r • (T-S)) :
    (W+q • S)+f • L+(g+q/r) • R =
    (W+q • T)+g • R+(f+q/r) • L := by
  have e : (q/r) • (R-L) = q • (T-S) := by
    rw [h,smul_smul,div_mul_cancel₀ _ hr.ne']
  rw [smul_sub,smul_sub] at e
  rw [add_smul,add_smul]
  calc
    _ = W + q • S + f • L + g • R + (q/r) • L + ((q/r) • R - (q/r) • L) := by abel
    _ = _ := by rw [e]; abel

theorem counts :
    2*(1+3*4)*2+(1+2+3)=58 ∧ 1+3*58=175 ∧ 5*175=875 ∧
    20+3*58+2*175=544 ∧
    2*58-8=108 ∧ 175-2*8=159 ∧ 58+175-3*8=209 ∧
    20+108+159+209=496 ∧ 6+108+58+2*159=490 := by decide +kernel

/- Counting lemma for a fixed interface convention. 'degree' counts released
   radial triangles. A zero-degree cone would be independently meshed with
   one base and four patches of k quads. 'doubleCount' counts each released
   triangle at both incident cones. No lower bound on output cells follows. -/
theorem five_pairs (k releases : ℕ) (degree : Fin 10 → ℕ)
    (sealed : ∀ i, degree i = 0 → ∃ h f : ℕ, 6*h = 2*f + (1+4*k))
    (doubleCount : ∑ i, degree i = 2*releases) :
    5 ≤ releases ∧ (releases = 5 ↔ ∀ i, degree i = 1) := by
  have lo (i : Fin 10) : 1 ≤ degree i := by
    by_contra! h
    obtain ⟨u,v,w⟩ := sealed i (by omega)
    omega
  have ones : ∑ _ : Fin 10, (1 : ℕ) = 10 := by simp
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => lo i)
  refine ⟨by omega, ?_⟩
  constructor
  · intro h i
    by_contra hi
    have less : ∑ _ : Fin 10, (1 : ℕ) < ∑ j, degree j :=
      Finset.sum_lt_sum (fun j _ => lo j) ⟨i,Finset.mem_univ i,lt_of_le_of_ne (lo i) (Ne.symm hi)⟩
    omega
  · intro hall
    simp only [hall] at doubleCount
    omega

end
end HexMesh.Cone.Paper
open HexMesh.Cone.Paper
#print axioms common_point_iff
#print axioms ideal_iff
#print axioms HexMesh.Cone.Paper.metric
#print axioms tilt_three_points
#print axioms cutting_plane
#print axioms pole_basis
#print axioms plane_exists
#print axioms meet
#print axioms counts
#print axioms five_pairs
#print axioms one_tick_iff
#print axioms agreement
#print axioms HexMesh.Cone.Shell.Original.trident_intact
