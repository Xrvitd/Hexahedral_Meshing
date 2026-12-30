import Cone.Beam
namespace HexMesh.Cone.Collar
noncomputable section
set_option maxHeartbeats 1200000

/-- Given the other side's two weights on the waist edge, reach them up
to a common positive factor using two nonnegative offsets. -/
theorem strides (f : Roof) (hk : f.k ≤ 0) {α β : ℝ} (ha : 0 < α) (hb : 0 < β) :
    ∃ g : Glide f, (1+g.q)*α = (1+g.r)*β := by
  obtain ⟨h⟩ := f.exists_steps
  let X := (1+f.b*h.v)*α
  let Y := (1+f.c*h.v)*β
  let s := (max X Y - X) / ((f.b-f.k)*α)
  let t := (max X Y - Y) / ((f.c-f.k)*β)
  have bp := mul_pos f.ib ha
  have cp := mul_pos f.ic hb
  have ps : 0 ≤ s := div_nonneg (sub_nonneg.mpr (le_max_left _ _)) bp.le
  have pt : 0 ≤ t := div_nonneg (sub_nonneg.mpr (le_max_right _ _)) cp.le
  have ix : 0 < 1-f.k*s := sub_pos.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonpos_of_nonneg hk ps) zero_lt_one)
  have iy : 0 < 1-f.k*t := sub_pos.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonpos_of_nonneg hk pt) zero_lt_one)
  refine ⟨⟨h,s,t,ps,pt,ix,iy⟩,?_⟩
  have es : s*((f.b-f.k)*α) = max X Y - X := div_mul_cancel₀ _ bp.ne'
  have et : t*((f.c-f.k)*β) = max X Y - Y := div_mul_cancel₀ _ cp.ne'
  change (1+(f.b*h.v+(f.b-f.k)*s))*α = (1+(f.c*h.v+(f.c-f.k)*t))*β
  unfold X Y at es et
  linear_combination es - et

structure Vault (f : Roof) (g : Glide f) (o : Space) (l : FormH) (L : H) : Prop where
  orig : Rep L o
  high : 1 < l L
  e : 0 < g.E L 3
  b : 0 < g.F L 3
  c : 0 < g.G L 3
  d : 0 < g.K L 3

lemma vault (f : Roof) (g : Glide f) (o : Space) {l : FormH}
    (po : 0 < l (hom o)) (a : 0 < f.A 3) (b : 0 < f.B 3) (c : 0 < f.C 3) (d : 0 < f.D 3) :
    ∃ L, Vault f g o l L := by
  let t := 1 + (l (hom o))⁻¹ + |f.P 3| + |f.Q 3|
  have ht : 0 < t := by unfold t; positivity
  let L := t • hom o
  have eq : L 3 = t := mul_one t
  have hp : 0 < (f.P+L) 3 := by
    rw [Pi.add_apply,eq]; unfold t; linarith [inv_pos.mpr po,neg_le_abs (f.P 3),abs_nonneg (f.Q 3)]
  have hq : 0 < (f.Q+L) 3 := by
    rw [Pi.add_apply,eq]; unfold t; linarith [inv_pos.mpr po,neg_le_abs (f.Q 3),abs_nonneg (f.P 3)]
  refine ⟨L,(Rep.unit o).copy ht,?_,add_pos (mul_pos g.front a) (mul_pos g.pu hp),
      add_pos (mul_pos g.front b) (mul_pos g.pv hp),add_pos (mul_pos g.rear c) (mul_pos g.pw hq),
      add_pos (mul_pos g.rear d) (mul_pos g.pd hq)⟩
  rw [show L = t • hom o from rfl,map_smul,smul_eq_mul,←div_lt_iff₀ po,one_div]
  unfold t; linarith [abs_nonneg (f.P 3),abs_nonneg (f.Q 3)]

variable {f : Roof} (g : Glide f) (L : H)
lemma Glide.tuned (he : 0 < g.E L 3) (hf : 0 < g.F L 3) (hg : 0 < g.G L 3)
    (hj : 0 < g.K L 3) (hx : 0 < g.MX L 3) (hy : 0 < g.MY L 3) :
    Alike (dropH (g.E L)) (dropH (g.F L)) (dropH (g.G L)) (dropH (g.K L))
      (dropH (g.MY L)) (dropH (g.MX L)) := by
  refine equalize ⟨he,rfl⟩ ⟨hf,rfl⟩ ⟨hg,rfl⟩ ⟨hj,rfl⟩ ⟨hy,rfl⟩ ⟨hx,rfl⟩
    (mul_pos g.rear g.kv) (mul_pos f.ha (add_pos zero_lt_one g.pq)) ?_
    (g.roofEq L) (g.panel L).2
  unfold J;linear_combination -(1-f.k*g.t)*g.tuneNew

lemma Glide.matchSide {U V : H} {j k y z : Space} {α β γ δ : ℝ}
    (hf : 0 < g.F L 3) (hg : 0 < g.G L 3)
    (hy : Rep (g.MY L) y) (hz : Rep (g.MZ L) z) (hu : Rep U k) (hv : Rep V j)
    (ha : 0 < α) (agree : (1+g.q)*α = (1+g.r)*β)
    (other : α • g.MY L + γ • U = β • g.MZ L + δ • V) :
    Alike y z (dropH (g.G L)) (dropH (g.F L)) k j := by
  have a := (g.side L).2
  rw [add_comm _ (_ • g.MZ L),add_comm _ (_ • g.MY L)] at a
  refine equalize hy hz ⟨hg,rfl⟩ ⟨hf,rfl⟩ hu hv
    (mul_pos g.kv (add_pos zero_lt_one g.pr)) ha ?_ a.symm other
  linear_combination -(1+f.k*g.v)*agree

end
end HexMesh.Cone.Collar
