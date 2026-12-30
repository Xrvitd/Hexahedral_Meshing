import Cone.Local

/-! Joining two pyramids without any grid laid down on the intervening triangle. -/
namespace HexMesh.Cone
noncomputable section
namespace Axes
variable {p q : Axes}

lemma expand (nz : p.det ≠ 0) (x : H) :
    ∃ a b d o : ℝ, x = a • p.a + b • p.b + d • p.d + o • p.o := by
  obtain ⟨r,hr⟩ := (chart nz).surjective x
  exact ⟨r 3-r 0-r 1-r 2,r 0,r 1,r 2,hr.symm⟩

lemma vol_expand (a b d o : ℝ) :
    vol p.a p.b (a • p.a + b • p.b + d • p.d + o • p.o) p.o = d * p.det := by
  simp only [vol,det,asRow,four,det3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def Hinge (p q : Axes) := p.a = q.a ∧ p.b = q.b ∧ p.o = q.o ∧ q.turn = -p.turn

lemma opposite (hp : p.Solid) (j : Hinge p q) :
    ∃ (r : Scale) (a b o : ℝ), q.d = a • p.a + b • p.b + (-r.val) • p.d + o • p.o := by
  obtain ⟨a,b,d,o,eq⟩ := expand hp.nz q.d
  have lower : d < 0 := by
    have e := j.2.2.2
    rw [turn,det,←j.1,←j.2.1,←j.2.2.1,eq,vol_expand,sgn_mul,turn] at e
    have sg : sgn d = -1 := mul_right_cancel₀ (sgn_ne hp.nz) (by rw [e,neg_one_mul])
    rcases lt_trichotomy d 0 with l|l|l
    · exact l
    · simp [l] at sg
    · rw [sgn_pos l] at sg; contradiction
  exact ⟨⟨-d,neg_pos.mpr lower⟩,a,b,o,by simpa using eq⟩

def param (u : Args) (a b o : ℝ) : Args :=
  let t := 1+|a|+|b|+|o|
  {u with
    y := ⟨t,by dsimp [t]; positivity⟩
    n := ⟨t+a,by unfold t; linarith [neg_le_abs a,abs_nonneg b,abs_nonneg o]⟩
    j := ⟨t+b,by unfold t; linarith [neg_le_abs b,abs_nonneg a,abs_nonneg o]⟩
    t := ⟨t+o,by unfold t; linarith [neg_le_abs o,abs_nonneg a,abs_nonneg b]⟩}

lemma offset_param (u : Args) (a b o : ℝ) :
    p.offset (param u a b o) = a • p.a + b • p.b + o • p.o := by
  simp [param,offset,Args.foot]

lemma aim (hp : p.Solid) (j : Hinge p q) (u : Args) :
    ∃ (r : Scale) (v : Args), q.chi v = -(r.val • p.chi v) ∧
      (∀ e, p.rim v e = p.rim u e) ∧ (∀ e, q.rim v e = q.rim u e) := by
  obtain ⟨r,a,b,o,eq⟩ := opposite hp j
  let v := param u (a/(1+r.val)) (b/(1+r.val)) (o/(1+r.val))
  refine ⟨r,v,?_,fun _ => rfl,fun _ => rfl⟩
  have off : q.offset v = p.offset v := by rw [offset,offset,j.1,j.2.1,j.2.2.1]
  have sq : q.d - p.offset v = -(r.val • (p.d - p.offset v)) := by
    rw [eq,show p.offset v = _ from offset_param u _ _ _]
    have hr : 0 < 1+r.val := add_pos zero_lt_one r.pos
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
    field_simp
    ring
  rw [chi,chi,off,sq,smul_neg,smul_comm]

lemma pole_pos (hp : p.Solid) (u : Args) :
    0 < p.a 3+p.b 3+p.o 3+p.chi u 3 := by
  have hy := u.y.pos; have hn := u.n.pos; have hj := u.j.pos; have ht := u.t.pos
  have a : 0 < u.depth-(u.n.val-u.y.val) := by unfold Args.depth; linarith
  have b : 0 < u.depth-(u.j.val-u.y.val) := by unfold Args.depth; linarith
  have o : 0 < u.depth-(u.t.val-u.y.val) := by unfold Args.depth; linarith
  apply pos_of_mul_pos_right _ u.depth_pos.le
  rw [chi,Pi.smul_apply,smul_eq_mul,mul_add,mul_inv_cancel_left₀ u.depth_pos.ne']
  simp only [Pi.sub_apply,offset,Args.foot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [hp.d,mul_pos a hp.a,mul_pos b hp.b,mul_pos o hp.o]

def waist (p : Axes) (u : Args) : Axes := ⟨p.a,p.b,p.a+p.chi u,p.o⟩
lemma waist_det (p : Axes) (u : Args) : (p.waist u).det = u.depth⁻¹ * p.det := by
  simp only [waist,chi,offset,Args.foot,det,vol,asRow,four,det3,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

theorem cross (hp : p.Solid) (hq : q.Solid) (j : Hinge p q) (u : Args) :
    Realizes 58 (fun e => p.turn * p.rim u e + q.turn * q.rim u e) := by
  obtain ⟨r,v,rel,pl,qr⟩ := aim hp j u
  have nz : (p.waist v).det ≠ 0 := by
    rw [waist_det]; exact mul_ne_zero (inv_pos.mpr v.depth_pos).ne' hp.nz
  have ht : (p.waist v).turn = p.turn := by
    rw [turn,waist_det,sgn_mul,sgn_pos (inv_pos.mpr v.depth_pos),one_mul]; rfl
  have rr : 0 < p.a 3+p.b 3+p.o 3-(v.replaceM r).m.val*p.chi v 3 := by
    have hh := pole_pos hq v
    rw [rel,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,←j.1,←j.2.1,←j.2.2.1] at hh
    rw [sub_eq_add_neg]; exact hh
  have ring6 := Belt.fill p (p.chi v) (v.replaceM r) nz hp.a hp.b hp.o (pole_pos hp v) rr
  apply (((Wing.fill p v hp).add (Wing.fill q v hq)).add ring6).pointwise
  intro e
  have mid : q.middle v e = p.middle v e := by
    simp only [middle,total,pivot,offset,j.1,j.2.1,j.2.2.1]
  have eq : q.chain v (q.chi v) e = p.chain v (-(r.val • p.chi v)) e := by
    rw [rel]
    simp only [chain,total,j.1,j.2.1,j.2.2.1]
  change p.turn * (p.rim v e - p.middle v e - p.chain v (p.chi v) e) +
    q.turn * (q.rim v e - q.middle v e - q.chain v (q.chi v) e) +
    (p.waist v).turn * (p.chain v (p.chi v) e - p.chain v (-(r.val • p.chi v)) e) = _
  rw [ht,mid,eq,j.2.2.2,pl,qr]
  ring

/-- One tilted block and three joint projections. -/
theorem paired (hp : p.Solid) (hq : q.Solid) (u : Args)
    (ha : p.a = q.a) (hb : p.b = u.m.val • q.b) (ho : p.o = q.o) (ht : q.turn = -p.turn) :
    Realizes 167 (fun e => p.turn * p.rim u e + q.turn * q.coreCover u e) := by
  have j : Hinge p (q.front u) := ⟨ha,hb,ho,by rw [frontTurn,ht]⟩
  apply ((cross hp (q.frontSolid u hq) j u).add (Core.fill q u hq)).pointwise
  intro e
  rw [frontTurn]
  ring
end Axes
end
end HexMesh.Cone
#print axioms HexMesh.Cone.Axes.paired
