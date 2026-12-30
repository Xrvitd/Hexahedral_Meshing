import Cone.Invariant
namespace HexMesh.Cone.Collar
noncomputable section
set_option maxHeartbeats 1600000

/-- A scalar prescribed at the vertices satisfies the same linear relation
as their homogeneous representatives. The outer ring has value zero. -/
def Echo (a b c d : H) (r s t u : ℝ) :=
  ∃ i j k l : ℝ, 0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < l ∧
    i • a + k • c = j • b + l • d ∧ i*r+k*t=j*s+l*u

variable {a b c d x y z w : H} {r s t u : ℝ}

lemma Echo.edge (q : Echo a b y x r s 0 0) :
    (r = 0 ↔ s = 0) ∧ (r ≠ 0 → ∃ i j : ℝ, i ≠ 0 ∧ j ≠ 0 ∧
      r⁻¹ • a - s⁻¹ • b = i • x - j • y) := by
  obtain ⟨i,j,k,l,hi,hj,hk,hl,eq,zero⟩ := q
  simp only [mul_zero,add_zero] at zero
  constructor
  · simpa only [mul_eq_zero,hi.ne',hj.ne',false_or] using
      (show i*r=0 ↔ j*s=0 by rw [zero])
  intro nr
  have ns : s ≠ 0 := right_ne_zero_of_mul (zero ▸ mul_ne_zero hi.ne' nr)
  let c := (i*r)⁻¹
  have ci : c*i = r⁻¹ := by unfold c; field_simp
  have cj : c*j = s⁻¹ := by unfold c;rw [zero];field_simp
  have p : i • a - j • b = l • x - k • y := sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm _ _))
  have z := congrArg (fun h : H => c • h) p
  simp only [smul_sub,smul_smul,ci,cj] at z
  have nc : c ≠ 0 := inv_ne_zero (mul_ne_zero hi.ne' nr)
  exact ⟨_,_,mul_ne_zero nc hl.ne',mul_ne_zero nc hk.ne',z⟩

theorem zero_ring (warp : vol x y z w ≠ 0)
    (top : Echo a b c d r s t u) (xy : Echo a b y x r s 0 0)
    (yz : Echo b c z y s t 0 0) (zw : Echo c d w z t u 0 0)
    (wx : Echo d a x w u r 0 0) : r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0 := by
  rw [←xy.edge.1,←yz.edge.1,←xy.edge.1,←zw.edge.1,←yz.edge.1,←xy.edge.1]
  suffices r = 0 from ⟨this,this,this,this⟩
  by_contra nr
  have ns := xy.edge.1.not.mp nr
  have nt := yz.edge.1.not.mp ns
  have nu := zw.edge.1.not.mp nt
  obtain ⟨i,j,ni,_,a1⟩ := xy.edge.2 nr
  obtain ⟨k,l,_,_,a2⟩ := yz.edge.2 ns
  obtain ⟨m,n,_,_,a3⟩ := zw.edge.2 nt
  obtain ⟨p,q,_,_,a4⟩ := wx.edge.2 nu
  have tot : (i-q) • x + (k-j) • y + (m-l) • z + (p-n) • w = 0 := by
    rw [sub_smul,sub_smul,sub_smul,sub_smul]
    calc
      _ = (i • x-j • y) + (k • y-l • z) + (m • z-n • w) + (p • w-q • x) := by abel
      _ = 0 := by rw [←a1,←a2,←a3,←a4];abel
  obtain ⟨_,g,h,_⟩ := independent4 warp _ _ _ _ tot
  have hk := sub_eq_zero.mp g
  have hm := sub_eq_zero.mp h
  subst k;subst m
  let L := r⁻¹ • a - i • x
  have av : r⁻¹ • a = i • x + L := by unfold L;abel
  have bv : s⁻¹ • b = j • y + L := by
    unfold L; rw [sub_eq_sub_iff_sub_eq_sub.mp a1];abel
  have cv : t⁻¹ • c = l • z + L := by
    unfold L; rw [sub_eq_sub_iff_sub_eq_sub.mp a1,
      sub_eq_sub_iff_sub_eq_sub.mp a2];abel
  have dv : u⁻¹ • d = n • w + L := by
    unfold L; rw [sub_eq_sub_iff_sub_eq_sub.mp a1,
      sub_eq_sub_iff_sub_eq_sub.mp a2,sub_eq_sub_iff_sub_eq_sub.mp a3];abel
  obtain ⟨A,B,C,D,pa,_,_,_,eq,rel⟩ := top
  have t₀ : (A*r*i) • x + (-(B*s*j)) • y + (C*t*l) • z + (-(D*u*n)) • w = 0 := by
    have top' : (A*r) • (i • x + L) + (C*t) • (l • z + L) =
        (B*s) • (j • y + L) + (D*u) • (n • w + L) := by
      rw [←av,←bv,←cv,←dv,smul_smul,smul_smul,smul_smul,smul_smul,
        mul_inv_cancel_right₀ nr,mul_inv_cancel_right₀ ns,
        mul_inv_cancel_right₀ nt,mul_inv_cancel_right₀ nu,eq]
    funext e
    have h₀ := congrFun top' e
    simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at h₀ ⊢
    linear_combination h₀ - L e*rel
  exact mul_ne_zero (mul_ne_zero pa.ne' nr) ni (independent4 warp _ _ _ _ t₀).1
end
end HexMesh.Cone.Collar
