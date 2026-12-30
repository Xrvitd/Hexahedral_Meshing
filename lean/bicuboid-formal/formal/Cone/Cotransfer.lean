import Cone.Rigidity
namespace HexMesh.Cone.Collar
noncomputable section
set_option maxHeartbeats 1800000

variable {a b c d e f g h : H} {r s : ℝ} {m L K : FormH}

lemma proportional (q : Diag a b f e)
    (h₁ : m e = 0) (h₂ : m f = 0) (h₃ : L e = 0) (h₄ : L f = 0)
    (ha : m a = L a) : m b = L b := by
  obtain ⟨i,j,k,l,_,pj,_,_,eq⟩ := q
  have t := congrArg m eq
  have u := congrArg L eq
  simp only [map_add,map_smul,h₁,h₂,h₃,h₄,mul_zero,add_zero,smul_eq_mul,ha] at t u
  exact mul_left_cancel₀ pj.ne' (t.symm.trans u)

lemma Diag.echo (q : Diag a b c d) (l : FormH) : Echo a b c d (l a) (l b) (l c) (l d) := by
  obtain ⟨i,j,k,t,pi,pj,pk,pt,h⟩ := q
  exact ⟨i,j,k,t,pi,pj,pk,pt,h,by simpa only [map_add,map_smul,smul_eq_mul] using congrArg l h⟩

/-- Value transported over a spoke of the lower quadrilateral. -/
def Carry (a d e h : H) (m : FormH) (r : ℝ) :=
  (r = 0 ↔ m e = 0) ∧ ∀ L : FormH, L e = 0 → L h = 0 → m d = L d → m a - r = L a

lemma transport_height (q : Diag a d h e) (mh : m h = 0) : ∃ r, Carry a d e h m r := by
  obtain ⟨i,j,k,l,pi,_,_,pl,eq⟩ := q
  refine ⟨i⁻¹*(l*m e),by simp [pi.ne',pl.ne'],?_⟩
  intro L le lh ld
  have x := congrArg m eq
  have y := congrArg L eq
  simp only [map_add,map_smul,mh,le,lh,ld,mul_zero,add_zero,smul_eq_mul] at x y
  apply mul_left_cancel₀ pi.ne'
  rw [mul_sub,mul_inv_cancel_left₀ pi.ne']
  linear_combination x - y

structure Crossing (a b e f : H) (m : FormH) (r s : ℝ) : Prop where
  link : Diag a b f e
  witness : ∃ L : FormH, L e = 0 ∧ L f = 0 ∧ L a = m a-r ∧ L b = m b-s

lemma Crossing.pass (p : Crossing a b e f m r s)
    (x : K e = 0) (y : K f = 0) (z : K a = m a-r) : K b = m b-s := by
  obtain ⟨L,u,v,w,t⟩ := p.witness
  exact (proportional p.link x y u v (z.trans w.symm)).trans t

variable {a b c d e f g h o : Space}
lemma SpanStep.echo_side (p : SpanStep a b c d e f g h o)
    (nz : J a b d o ≠ 0) (z : m (hom h) = 0) (w : m (hom g) = 0)
    (x : Carry (hom a) (hom d) (hom e) (hom h) m r)
    (y : Carry (hom b) (hom c) (hom f) (hom g) m s) :
    Echo (hom a) (hom b) (hom c) (hom d) r s 0 0 ∧
    Crossing (hom a) (hom b) (hom e) (hom f) m r s := by
  let Q := plane (hom e) (hom f) (hom h)
  have qa : Q (hom a) ≠ 0 := p.above nz
  have qd : Q (hom d) ≠ 0 := by
    intro qd
    apply qa
    exact proportional p.da (show (0 : FormH) (hom h) = 0 from rfl)
      (show (0 : FormH) (hom e) = 0 from rfl) (p₃ _ _ _) (p₁ _ _ _) qd.symm |>.symm
  let K := (m (hom d)/Q (hom d)) • Q
  have kd : m (hom d) = K (hom d) := (div_mul_cancel₀ _ qd).symm
  have ke : K (hom e) = 0 := by simp [K,Q]
  have kf : K (hom f) = 0 := by simp [K,Q]
  have kh : K (hom h) = 0 := by simp [K,Q]
  have kg : K (hom g) = 0 := by
    have zg : Q (hom g) = 0 := p.high.flat
    simp [K,zg]
  have kc := proportional p.cd.rot.flip z w kh kg kd
  have ka := x.2 K ke kh kd
  have kb := y.2 K kf kg kc
  refine ⟨?_,p.ab,K,ke,kf,ka.symm,kb.symm⟩
  have t := p.low.echo (m-K)
  simp only [LinearMap.sub_apply,←ka,←kb,←kd,←kc,sub_self,sub_sub_cancel] at t
  exact t
end
end HexMesh.Cone.Collar
