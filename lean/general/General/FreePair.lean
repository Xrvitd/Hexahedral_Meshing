import Cone.Hinge
import Cone.Straight

/-!
Two pyramids on a common radial triangle, with ARBITRARY weights at the four other corners.

Three core blocks on one of the two pyramids followed by one direct sweep. No equation between
the weights and no equation between the base coefficients is assumed. Only `Core.fill` and
`Axes.cross` are used.
-/
namespace HexMesh.Cone
noncomputable section

lemma Test.tri_unscale (e : Test) (r b o : H) {s : ℝ} (h : 0 < s) :
    e.tri r (s • b) (s • o) = e.tri ((1/s) • r) b o := by
  have t := Test.tri_scale e ((1/s) • r) b o h
  rw [smul_smul,mul_one_div_cancel h.ne',one_smul] at t
  exact t

namespace Axes
variable {p q : Axes}

/-- The arguments that read the rim of a pyramid as a core cover. The value `s` is free. -/
def recast (u : Args) (s : Scale) : Args :=
  {u with
    k := u.s
    s := s
    m := ⟨u.k.val/u.s.val,div_pos u.k.pos u.s.pos⟩
    z := ⟨1/u.m.val,one_div_pos.mpr u.m.pos⟩}

lemma rim_cover (p : Axes) (u : Args) (s : Scale) (e : Test) :
    p.rim u e = p.coreCover (recast u s) e := by
  have hk : (u.k.val/u.s.val) • (u.s.val • p.b) = u.k.val • p.b := by
    rw [smul_smul,div_mul_cancel₀ _ u.s.pos.ne']
  have h1 := Test.tri_unscale e p.c (u.k.val • p.b) p.o u.m.pos
  have h2 := Test.tri_unscale e p.c (u.s.val • p.d) p.o u.m.pos
  simp only [rim,Test.disk,coreCover,recast]
  rw [h1,h2,hk]

lemma rim_congr (p : Axes) {u v : Args} (hk : u.k.val = v.k.val) (hs : u.s.val = v.s.val)
    (hm : u.m.val = v.m.val) (e : Test) : p.rim u e = p.rim v e := by
  simp only [rim,Test.disk,hk,hs,hm]

lemma cover_congr (p : Axes) {u v : Args} (hk : u.k.val = v.k.val) (hm : u.m.val = v.m.val)
    (hz : u.z.val = v.z.val) (e : Test) : p.coreCover u e = p.coreCover v e := by
  simp only [coreCover,hk,hm,hz]

/-- The three sets of arguments. The free values are `v.m * v.k`, then `v.k`, then `v.s`. -/
def turn0 (v u : Args) : Args := {u with s := v.m.prod v.k}
def turn1 (v u : Args) : Args := recast (turn0 v u) v.k
def turn2 (v u : Args) : Args := recast (turn1 v u) v.s

/-- Three core blocks and four direct sweeps, 3·109 + 58 cells. The pyramid `p` carries a rim
with arguments `v`, the pyramid `q` a core cover with arguments `u`. The single hypothesis `hb`
says that both give the common blue corner the same homogeneous vector. -/
theorem free (hp : p.Solid) (hq : q.Solid) (v u : Args)
    (ha : p.a = q.a) (hb : v.k.val • p.b = (u.m.val*u.k.val) • q.b) (ho : p.o = q.o)
    (ht : q.turn = -p.turn) :
    Realizes 385 (fun e => p.turn * p.rim v e + q.turn * q.coreCover u e) := by
  have hK := v.k.pos
  have hM := v.m.pos
  have h1 := q.frontSolid (turn0 v u) hq
  have h2 := (q.front (turn0 v u)).frontSolid (turn1 v u) h1
  have h3 := ((q.front (turn0 v u)).front (turn1 v u)).frontSolid (turn2 v u) h2
  have eb : p.b = ((v.m.val*v.k.val)/v.k.val) • ((u.k.val/(v.m.val*v.k.val)) • (u.m.val • q.b)) := by
    have t : p.b = (1/v.k.val) • (v.k.val • p.b) := by
      rw [smul_smul,one_div_mul_cancel hK.ne',one_smul]
    rw [t,hb,smul_smul,smul_smul,smul_smul]
    congr 1
    field_simp
  have j : Hinge p (((q.front (turn0 v u)).front (turn1 v u)).front (turn2 v u)) :=
    ⟨ha,eb,ho,by rw [frontTurn,frontTurn,frontTurn,ht]⟩
  have em : (turn2 v u).m.val = v.m.val := by
    change (v.m.val*v.k.val)/v.k.val = v.m.val
    rw [mul_div_cancel_right₀ _ hK.ne']
  apply ((((cross hp h3 j (turn2 v u)).add (Core.fill q (turn0 v u) hq)).add
    (Core.fill _ (turn1 v u) h1)).add (Core.fill _ (turn2 v u) h2)).pointwise
  intro e
  have c1 : (q.front (turn0 v u)).coreCover (turn1 v u) e =
      (q.front (turn0 v u)).rim (turn0 v u) e := (rim_cover _ (turn0 v u) v.k e).symm
  have c2 : ((q.front (turn0 v u)).front (turn1 v u)).coreCover (turn2 v u) e =
      ((q.front (turn0 v u)).front (turn1 v u)).rim (turn1 v u) e :=
    (rim_cover _ (turn1 v u) v.s e).symm
  rw [frontTurn,frontTurn,frontTurn,
    rim_congr p (u := turn2 v u) (v := v) rfl rfl em e,
    cover_congr q (u := turn0 v u) (v := u) rfl rfl rfl e,c1,c2]
  ring
end Axes
end
end HexMesh.Cone

namespace HexMesh.Cone.Shell.Sheet
open Set Proj
noncomputable section
variable (p r : Sheet)

/-- Arguments that read the boundary of `r` as a core cover. -/
def coverArgs : Args := ⟨r.l,.unit,.unit,.unit,r.k.ratio r.l,.unit,r.y,.unit⟩

lemma coverRead (e : Test) : r.axes.coreCover r.coverArgs e = r.boundary e := by
  have hy : r.coverArgs.z.val • r.axes.c = r.rc.val • hom r.C := by
    rw [Ccorner,smul_smul]
    change (r.rc.val/r.ac.val*r.ac.val) • hom r.C = _
    rw [div_mul_cancel₀ _ r.ac.pos.ne']
  have hb : r.coverArgs.m.val • (r.coverArgs.k.val • r.axes.b) = r.wb.val • hom r.B := by
    change (r.k.val/r.l.val) • (r.l.val • r.axes.b) = _
    rw [smul_smul,div_mul_cancel₀ _ r.l.pos.ne',r.right]
  have hd : r.coverArgs.k.val • r.axes.d = r.wd.val • hom r.D := r.left
  rw [Axes.coreCover,r.face,hy,hb,hd]; rfl

/-- Two pyramids on the triangle ABO, on opposite sides of its plane. The weights of A and B are
common. The weights of the four other base corners, and both base shapes, are arbitrary. -/
theorem free (np : orient p.A p.B p.D p.O ≠ 0) (nr : orient r.A r.B r.D r.O ≠ 0)
    (ha : p.A = r.A) (hb : p.B = r.B) (ho : p.O = r.O)
    (a : p.ra = r.ra) (b : p.wb = r.wb)
    (s : sgn (orient r.A r.B r.D r.O) = -sgn (orient p.A p.B p.D p.O)) :
    Realizes 385 (fun e => sgn (orient p.A p.B p.D p.O) * p.boundary e +
      sgn (orient r.A r.B r.D r.O) * r.boundary e) := by
  have h1 : p.axes.a = r.axes.a := by simp only [axes,a,ha]
  have h2 : p.axes.o = r.axes.o := congrArg hom ho
  have h3 : r.axes.turn = -p.axes.turn := by rw [p.spin,r.spin,s]
  have h4 : p.directArgs.k.val • p.axes.b = (r.coverArgs.m.val*r.coverArgs.k.val) • r.axes.b := by
    change p.k.val • p.axes.b = (r.k.val/r.l.val*r.l.val) • r.axes.b
    rw [div_mul_cancel₀ _ r.l.pos.ne',p.right,r.right,b,hb]
  apply (Axes.free (p.solid np) (r.solid nr) p.directArgs r.coverArgs h1 h4 h2 h3).pointwise
  intro e
  rw [p.spin,r.spin,p.directRim _ rfl rfl rfl,r.coverRead]
end
end HexMesh.Cone.Shell.Sheet

#print axioms HexMesh.Cone.Axes.free
#print axioms HexMesh.Cone.Shell.Sheet.free
