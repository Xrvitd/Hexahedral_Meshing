import Cone.Shutter
namespace HexMesh.Cone.Collar
noncomputable section
set_option maxHeartbeats 1600000

/-- In a four-sided band with its upper face normalized to A+C=B+D,
the four lateral relations can be encoded by four positive numbers
and a single signed difference. -/
structure Roof where
  A : H
  B : H
  C : H
  D : H
  X : H
  Y : H
  Z : H
  W : H
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  k : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  ia : 0 < a-k
  ib : 0 < b-k
  ic : 0 < c-k
  id' : 0 < d-k
  top : A+C=B+D
  xy : a • A - X = b • B - Y
  yz : (b-k) • B - Y = (c-k) • C - Z
  zw : c • C - Z = d • D - W
  wx : (d-k) • D - W = (a-k) • A - X
  nz : vol A B D X ≠ 0

structure Steps (f : Roof) where
  u : ℝ
  v : ℝ
  hu : 0 < u
  hv : 0 < v
  ku : 0 < 1+f.k*u
  kv : 0 < 1+f.k*v
  tune : (1+f.k*u)*(f.a*(1+f.b*v)) = (1+f.k*v)*(f.b*(1+f.a*u))

namespace Roof
variable (f : Roof)

lemma exists_steps : Nonempty (Steps f) := by
  let low := max f.k 0
  have lo : low < min f.a f.b :=
    lt_min (max_lt (sub_pos.mp f.ia) f.ha) (max_lt (sub_pos.mp f.ib) f.hb)
  obtain ⟨x,hx,hx'⟩ := exists_between lo
  obtain ⟨xk,x0⟩ := max_lt_iff.mp hx
  obtain ⟨xa,xb⟩ := lt_min_iff.mp hx'
  let u := (f.a-x)/(f.a*(x-f.k))
  let v := (f.b-x)/(f.b*(x-f.k))
  have ha := f.ha
  have hb := f.hb
  have tx := sub_pos.mpr xk
  have up : 0 < u := div_pos (sub_pos.mpr xa) (mul_pos ha tx)
  have vp : 0 < v := div_pos (sub_pos.mpr xb) (mul_pos hb tx)
  have aux (a : ℝ) (ha : 0 < a) (ta : 0 < a-f.k) :
      0 < 1+f.k*((a-x)/(a*(x-f.k))) := by
    rw [show 1+f.k*((a-x)/(a*(x-f.k))) = (x*(a-f.k))/(a*(x-f.k)) by field_simp; ring]
    exact div_pos (mul_pos x0 ta) (mul_pos ha tx)
  refine ⟨⟨u,v,up,vp,aux _ ha f.ia,aux _ hb f.ib,?_⟩⟩
  unfold u v
  field_simp
  ring

def P := f.a • f.A - f.X
def Q := f.c • f.C - f.Z
lemma between : f.Q = f.P + f.k • (f.D-f.A) := by
  rw [Q,P,f.zw]
  have h := f.wx
  rw [sub_smul,sub_smul] at h
  rw [smul_sub]
  calc
    _ = ((f.d • f.D - f.k • f.D) - f.W) + f.k • f.D := by abel
    _ = _ := by rw [h]; abel

variable (s : Steps f) (L : H)
def E := f.A + s.u • (f.P+L)
def F := f.B + s.v • (f.P+L)
def G := f.C + s.v • (f.Q+L)
def J := f.D + s.u • (f.Q+L)
def MX := f.X + (f.a*s.u) • L
def MY := f.Y + (f.b*s.v) • L
def MZ := f.Z + (f.c*s.v) • L
def MW := f.W + (f.d*s.u) • L

lemma Eeq : f.E s L = (1+f.a*s.u) • f.A - s.u • f.X + s.u • L := by
  unfold E P; funext i; simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]; ring
lemma Feq : f.F s L = (1+f.b*s.v) • f.B - s.v • f.Y + s.v • L := by
  rw [F,P,f.xy]; funext i; simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]; ring
lemma Geq : f.G s L = (1+f.c*s.v) • f.C - s.v • f.Z + s.v • L := by
  unfold G Q; funext i; simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]; ring
lemma Jeq : f.J s L = (1+f.d*s.u) • f.D - s.u • f.W + s.u • L := by
  rw [J,Q,f.zw]; funext i; simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]; ring

lemma panel :
    Rise f.A f.B f.Y f.X (f.E s L) (f.F s L) (f.MY s L) (f.MX s L) L ∧
    (f.a*(1+f.b*s.v)) • f.E s L + (1+f.a*s.u) • f.MY s L =
      (f.b*(1+f.a*s.u)) • f.F s L + (1+f.b*s.v) • f.MX s L := by
  rw [Eeq,Feq]
  simpa only [one_mul] using skid (L:=L) f.ha f.hb s.hu s.hv (mul_pos f.ha s.hu)
    (mul_pos f.hb s.hv) zero_lt_one f.xy rfl rfl

lemma rightSide : Rise f.B f.C f.Z f.Y (f.F s L) (f.G s L) (f.MZ s L) (f.MY s L) L := by
  rw [Feq,Geq]
  exact (skid (L:=L) f.ib f.ic s.hv s.hv (mul_pos f.hb s.hv)
    (mul_pos f.hc s.hv) s.kv f.yz (by ring) (by ring)).1

lemma rear : Rise f.C f.D f.W f.Z (f.G s L) (f.J s L) (f.MW s L) (f.MZ s L) L := by
  rw [Geq,Jeq]
  exact (skid (L:=L) f.hc f.hd s.hv s.hu (mul_pos f.hc s.hv)
    (mul_pos f.hd s.hu) zero_lt_one f.zw rfl rfl).1

lemma leftSide : Rise f.D f.A f.X f.W (f.J s L) (f.E s L) (f.MX s L) (f.MW s L) L := by
  rw [Jeq,Eeq]
  exact (skid (L:=L) f.id' f.ia s.hu s.hu (mul_pos f.hd s.hu)
    (mul_pos f.ha s.hu) s.ku f.wx (by ring) (by ring)).1

lemma roofEq :
    (1+f.k*s.v) • f.E s L + (1+f.k*s.u) • f.G s L =
    (1+f.k*s.u) • f.F s L + (1+f.k*s.v) • f.J s L := by
  rw [E,G,F,J,f.between]
  funext i
  have e := congrFun f.top i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] at e ⊢
  linear_combination (1+f.k*s.u)*e

lemma cap (n : H →ₗ[ℝ] ℝ)
    (na : n f.A = s.u) (nb : n f.B = s.v) (nd : n f.D = s.u)
    (np : n f.P = 0) (nl : 0 < n L) {t : ℝ}
    (ht : 1 < t) (eq : vol f.A f.B f.D L = t * vol f.A f.B f.D f.X) :
    Rise f.A f.B f.C f.D (f.E s L) (f.F s L) (f.G s L) (f.J s L) L := by
  have cross : vol f.A f.B f.D (f.P+L) = (t-1)*vol f.A f.B f.D f.X := by
    rw [P,vadd,vsub,vmul,on₁,eq]; ring
  have pos := sub_pos.mpr ht
  have v0 : vol f.A f.B f.D (f.P+L) ≠ 0 := by rw [cross]; exact mul_ne_zero pos.ne' f.nz
  have hr := (f.panel s L).1
  refine ⟨Diag.unit f.top,⟨_,_,_,_,s.kv,s.ku,s.ku,s.kv,f.roofEq s L⟩,hr.ab,
    (f.rightSide s L).ab,(f.rear s L).ab,(f.leftSide s L).ab,?_,?_⟩
  · rw [E,vadd,on₁,zero_add,vmul,cross,eq,sgn_mul,sgn_pos s.hu,one_mul,
      sgn_mul,sgn_pos pos,one_mul,sgn_mul,sgn_pos (zero_lt_one.trans ht),one_mul]
  · let T := push n (f.P+L)
    have je : f.J s L = (1+f.k*s.u) • T f.D + (-f.k*s.u) • T f.A := by
      rw [J,f.between]
      simp only [T,pushing,nd,na]
      funext i; simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]; ring
    have big : vol (T f.A) (T f.B) (T f.D) L = (t+n L)*vol f.A f.B f.D f.X := by
      rw [pivot n v0,map_add,np,eq,cross]; ring
    have h1 : f.E s L = T f.A := by rw [E,show T f.A = _ from pushing _ _ _,na]
    have h2 : f.F s L = T f.B := by rw [F,show T f.B = _ from pushing _ _ _,nb]
    have tp := zero_lt_one.trans ht
    rw [h1,h2,je,scalarV,big,eq,sgn_mul,sgn_pos s.ku,one_mul,sgn_mul,sgn_pos (add_pos tp nl),
      one_mul,sgn_mul,sgn_pos tp,one_mul]

end Roof
end
end HexMesh.Cone.Collar
