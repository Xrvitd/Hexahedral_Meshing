import Cone.Stacks
/-! A cap motion with independent offsets on the two opposite side planes. -/
namespace HexMesh.Cone.Collar
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 2600

structure Glide (f : Roof) extends Steps f where
  s : ℝ
  t : ℝ
  hs : 0 ≤ s
  ht : 0 ≤ t
  front : 0 < 1-f.k*s
  rear : 0 < 1-f.k*t

namespace Glide
variable {f : Roof} (g : Glide f) (L : H)

def I := 1-f.k*g.s
def J := 1-f.k*g.t
def U := g.u+g.s
def V := g.v+g.s
def W := g.v+g.t
def D := g.u+g.t
def p := f.a*g.u+(f.a-f.k)*g.s
def q := f.b*g.v+(f.b-f.k)*g.s
def r := f.c*g.v+(f.c-f.k)*g.t
def w := f.d*g.u+(f.d-f.k)*g.t
lemma pu : 0 < g.U := add_pos_of_pos_of_nonneg g.hu g.hs
lemma pv : 0 < g.V := add_pos_of_pos_of_nonneg g.hv g.hs
lemma pw : 0 < g.W := add_pos_of_pos_of_nonneg g.hv g.ht
lemma pd : 0 < g.D := add_pos_of_pos_of_nonneg g.hu g.ht
lemma pp : 0 < g.p := add_pos_of_pos_of_nonneg (mul_pos f.ha g.hu) (mul_nonneg f.ia.le g.hs)
lemma pq : 0 < g.q := add_pos_of_pos_of_nonneg (mul_pos f.hb g.hv) (mul_nonneg f.ib.le g.hs)
lemma pr : 0 < g.r := add_pos_of_pos_of_nonneg (mul_pos f.hc g.hv) (mul_nonneg f.ic.le g.ht)
lemma pw' : 0 < g.w := add_pos_of_pos_of_nonneg (mul_pos f.hd g.hu) (mul_nonneg f.id'.le g.ht)

def E := g.I • f.A + g.U • (f.P + L)
def F := g.I • f.B + g.V • (f.P + L)
def G := g.J • f.C + g.W • (f.Q + L)
def K := g.J • f.D + g.D • (f.Q + L)
def MX := f.X + g.p • L
def MY := f.Y + g.q • L
def MZ := f.Z + g.r • L
def MW := f.W + g.w • L
lemma first : g.E L = (1+g.p) • f.A - g.U • f.X + g.U • L := by
  unfold E Roof.P I p U
  funext i; simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]; ring
lemma second : g.F L = (1+g.q) • f.B - g.V • f.Y + g.V • L := by
  rw [F,Roof.P,f.xy];unfold I q V
  funext i; simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]; ring
lemma third : g.G L = (1+g.r) • f.C - g.W • f.Z + g.W • L := by
  unfold G Roof.Q J r W
  funext i; simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]; ring
lemma fourth : g.K L = (1+g.w) • f.D - g.D • f.W + g.D • L := by
  rw [K,Roof.Q,f.zw];unfold J w D
  funext i; simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]; ring

lemma panel :
    Rise f.A f.B f.Y f.X (g.E L) (g.F L) (g.MY L) (g.MX L) L ∧
    (f.a*(1+g.q)) • g.E L + (g.I*(1+g.p)) • g.MY L =
      (f.b*(1+g.p)) • g.F L + (g.I*(1+g.q)) • g.MX L := by
  rw [first,second]
  exact skid f.ha f.hb g.pu g.pv g.pp g.pq g.front f.xy
    (by unfold p U;unfold I;ring) (by unfold q V;unfold I;ring)
lemma side :
    Rise f.B f.C f.Z f.Y (g.F L) (g.G L) (g.MZ L) (g.MY L) L ∧
    ((f.b-f.k)*(1+g.r)) • g.F L + ((1+f.k*g.v)*(1+g.q)) • g.MZ L =
      ((f.c-f.k)*(1+g.q)) • g.G L + ((1+f.k*g.v)*(1+g.r)) • g.MY L := by
  rw [second,third]
  exact skid f.ib f.ic g.pv g.pw g.pq g.pr g.kv f.yz
    (by unfold q V;ring) (by unfold r W;ring)
lemma back : Rise f.C f.D f.W f.Z (g.G L) (g.K L) (g.MW L) (g.MZ L) L := by
  rw [third,fourth]
  exact (skid (L:=L) f.hc f.hd g.pw g.pd g.pr g.pw' g.rear f.zw
    (by unfold r W;ring) (by unfold w D;ring)).1
lemma left : Rise f.D f.A f.X f.W (g.K L) (g.E L) (g.MX L) (g.MW L) L := by
  rw [fourth,first]
  exact (skid (L:=L) f.id' f.ia g.pd g.pu g.pw' g.pp g.ku f.wx
    (by unfold w D;ring) (by unfold p U;ring)).1

lemma roofEq :
    (g.J*(1+f.k*g.v)) • g.E L + (g.I*(1+f.k*g.u)) • g.G L =
    (g.J*(1+f.k*g.u)) • g.F L + (g.I*(1+f.k*g.v)) • g.K L := by
  rw [E,F,G,K,f.between]
  unfold U V W D I J
  funext i
  have e := congrFun f.top i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] at e ⊢
  linear_combination (1-f.k*g.s)*(1-f.k*g.t)*(1+f.k*g.u)*e

lemma tuneNew :
    (1+f.k*g.u)*(f.a*(1+g.q)) = (1+f.k*g.v)*(f.b*(1+g.p)) := by
  have a := g.tune
  unfold p q
  linear_combination (1-f.k*g.s)*a
end Glide
end
end HexMesh.Cone.Collar
