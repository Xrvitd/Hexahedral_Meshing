import Cone.Coupling

namespace HexMesh.Cone.Shell
open Set Proj
noncomputable section

structure Sheet extends Shape where
  ra : Scale
  rc : Scale
  wb : Scale
  wd : Scale

namespace Sheet
variable (p r : Sheet)

def axes : Axes := ⟨p.ra.val • hom p.A, (p.ra.val*p.b) • hom p.B,
  (p.ra.val*p.d) • hom p.D, hom p.O⟩
def ab := p.ra.prod p.bs
def ac := p.ra.prod p.cs
def da := p.ra.prod p.ds
def k := p.wb.ratio p.ab
def l := p.wd.ratio p.da
def y := p.rc.ratio p.ac
def params : Args :=
  ⟨p.k,p.l,.unit,.unit,p.bs.ratio r.bs,.unit,r.y,.unit⟩

def boundary (e : Test) :=
  e.quad p.A p.B p.C p.D + e.tri (p.rc.val • hom p.C) (p.wb.val • hom p.B) (hom p.O)
    - e.tri (p.rc.val • hom p.C) (p.wd.val • hom p.D) (hom p.O)
    + e.tri (p.ra.val • hom p.A) (p.wd.val • hom p.D) (hom p.O)

lemma Ccorner : p.axes.c = (p.ra.val*p.c) • hom p.C := by
  change (p.ra.val*p.b) • hom p.B + (p.ra.val*p.d) • hom p.D - p.ra.val • hom p.A = _
  rw [mul_smul,mul_smul,mul_smul,←smul_add,←p.diagonal,smul_add,add_sub_cancel_left]

lemma face (e : Test) : e.face p.axes.a p.axes.b p.axes.c p.axes.d = e.quad p.A p.B p.C p.D := by
  rw [Test.face,Ccorner]
  simp only [axes,drop_scale _ p.ra.pos,drop_scale _ (mul_pos p.ra.pos p.hb),
    drop_scale _ (mul_pos p.ra.pos p.hc),drop_scale _ (mul_pos p.ra.pos p.hd),drop_hom]

lemma spin : p.axes.turn = sgn (orient p.A p.B p.D p.O) := by
  have h := vol_sgn (hom p.A) (hom p.B) (hom p.D) (hom p.O)
    p.ra.pos (mul_pos p.ra.pos p.hb) (mul_pos p.ra.pos p.hd) zero_lt_one
  rw [one_smul] at h
  exact h

lemma solid (nz : orient p.A p.B p.D p.O ≠ 0) : p.axes.Solid := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro he
    exact sgn_ne nz (p.spin.symm.trans ((congrArg sgn he).trans sgn_zero))
  · change 0 < p.ra.val*1; simpa using p.ra.pos
  · change 0 < p.ra.val*p.b*1; simpa using mul_pos p.ra.pos p.hb
  · rw [Ccorner]; change 0 < p.ra.val*p.c*1; simpa using mul_pos p.ra.pos p.hc
  · change 0 < p.ra.val*p.d*1; simpa using mul_pos p.ra.pos p.hd
  · exact zero_lt_one

lemma right : p.k.val • p.axes.b = p.wb.val • hom p.B := by
  change p.k.val • (p.ab.val • hom p.B) = _
  rw [smul_smul,show p.k.val * p.ab.val = p.wb.val from div_mul_cancel₀ _ p.ab.pos.ne']

lemma left : p.l.val • p.axes.d = p.wd.val • hom p.D := by
  change p.l.val • (p.da.val • hom p.D) = _
  rw [smul_smul,show p.l.val * p.da.val = p.wd.val from div_mul_cancel₀ _ p.da.pos.ne']

lemma first (e : Test) (h : p.ra.val = p.rc.val * (p.b/r.b/p.c)) :
    p.axes.rim (p.params r) e = p.boundary e := by
  let m := (p.params r).m
  have h1 : p.ra.val*p.c = m.val*p.rc.val := by
    rw [h,mul_assoc,div_mul_cancel₀ _ p.hc.ne',mul_comm]; rfl
  have eq : p.axes.c = m.val • (p.rc.val • hom p.C) := by
    rw [Ccorner,h1,mul_smul]
  rw [Axes.rim,Test.disk,p.face]
  change e.quad _ _ _ _ + e.tri p.axes.c (m.val • (p.k.val • p.axes.b)) (m.val • p.axes.o) -
    e.tri p.axes.c (m.val • (p.l.val • p.axes.d)) (m.val • p.axes.o) +
    e.tri p.axes.a (p.l.val • p.axes.d) p.axes.o = _
  rw [p.right,p.left,eq,Test.tri_scale _ _ _ _ m.pos,Test.tri_scale _ _ _ _ m.pos]
  rfl

lemma common (a : p.ra = r.ra) (b : p.B = r.B) :
    p.axes.b = (p.params r).m.val • r.axes.b := by
  change (p.ra.val*p.b) • hom p.B = (p.b/r.b) • ((r.ra.val*r.b) • hom r.B)
  rw [a,b,smul_smul]
  congr 1
  have t := r.hb
  field_simp

lemma second (e : Test) (a : p.ra = r.ra) (b : p.wb = r.wb) (c : p.B = r.B)
    (h : r.wd.val = p.wb.val * (r.d/p.b)) :
    r.axes.coreCover (p.params r) e = r.boundary e := by
  have hy : (p.params r).z.val • r.axes.c = r.rc.val • hom r.C := by
    rw [Ccorner,smul_smul]
    change (r.rc.val/r.ac.val*r.ac.val) • hom r.C = _
    rw [div_mul_cancel₀ _ r.ac.pos.ne']
  have hb : (p.params r).m.val • ((p.params r).k.val • r.axes.b) = r.wb.val • hom r.B := by
    rw [smul_comm,←p.common r a c]
    change p.k.val • p.axes.b = _
    rw [p.right,b,c]
  have hd : (p.params r).k.val • r.axes.d = r.wd.val • hom r.D := by
    change (p.wb.val/(p.ra.val*p.b)) • ((r.ra.val*r.d) • hom r.D) = _
    rw [h,a,smul_smul]
    congr 1
    have t := p.hb; have u := r.ra.pos
    field_simp
  rw [Axes.coreCover,r.face,hy,hb,hd]; rfl

theorem joint (np : orient p.A p.B p.D p.O ≠ 0) (nr : orient r.A r.B r.D r.O ≠ 0)
    (ha : p.A = r.A) (hb : p.B = r.B) (ho : p.O = r.O)
    (a : p.ra = r.ra) (b : p.wb = r.wb)
    (hr : p.ra.val = p.rc.val * (p.b/r.b/p.c))
    (hw : r.wd.val = p.wb.val * (r.d/p.b))
    (s : sgn (orient r.A r.B r.D r.O) = -sgn (orient p.A p.B p.D p.O)) :
    Realizes 167 (fun e => sgn (orient p.A p.B p.D p.O) * p.boundary e +
      sgn (orient r.A r.B r.D r.O) * r.boundary e) := by
  have h1 : p.axes.a = r.axes.a := by simp only [axes,a,ha]
  have h2 : p.axes.o = r.axes.o := congrArg hom ho
  have h3 : r.axes.turn = -p.axes.turn := by rw [p.spin,r.spin,s]
  apply (Axes.paired (p.solid np) (r.solid nr) (p.params r) h1 (p.common r a hb) h2 h3).pointwise
  intro e
  rw [p.spin,r.spin,p.first r e hr,p.second r e a b hb hw]
end Sheet
end
end HexMesh.Cone.Shell
