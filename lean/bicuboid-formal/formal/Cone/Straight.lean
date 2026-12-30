import Cone.Assignment

namespace HexMesh.Cone.Shell.Sheet
noncomputable section
variable (p r : Sheet)

/-- The disk parameter m represents an inverse radial weight here.
It need not be one even when the two base coefficients b agree. -/
def directArgs : Args := ⟨p.k,p.l,.unit,.unit,p.ac.ratio p.rc,.unit,.unit,.unit⟩

lemma directRim (u : Args) (hk : u.k.val = p.k.val) (hl : u.s.val = p.l.val)
    (hm : u.m.val = (p.ac.ratio p.rc).val) (e : Test) : p.axes.rim u e = p.boundary e := by
  have eq : p.axes.c = u.m.val • (p.rc.val • hom p.C) := by
    rw [p.Ccorner,smul_smul,hm,Scale.ratio,div_mul_cancel₀ _ p.rc.pos.ne']
    rfl
  rw [Axes.rim,Test.disk,p.face,hk,hl,p.right,p.left,eq,
    Test.tri_scale _ _ _ _ u.m.pos,Test.tri_scale _ _ _ _ u.m.pos]
  rfl

theorem straight (np : orient p.A p.B p.D p.O ≠ 0) (nr : orient r.A r.B r.D r.O ≠ 0)
    (ha : p.A = r.A) (hb : p.B = r.B) (ho : p.O = r.O)
    (a : p.ra = r.ra) (b : p.wb = r.wb) (same : p.b = r.b)
    (hr : r.rc.val = p.rc.val * (r.c/p.c))
    (hw : r.wd.val = p.wd.val * (r.d/p.d))
    (s : sgn (orient r.A r.B r.D r.O) = -sgn (orient p.A p.B p.D p.O)) :
    Realizes 58 (fun e => sgn (orient p.A p.B p.D p.O) * p.boundary e +
      sgn (orient r.A r.B r.D r.O) * r.boundary e) := by
  have hinge : Axes.Hinge p.axes r.axes := by
    simp only [Axes.Hinge,p.spin,r.spin,s]
    simp [axes,a,ha,hb,ho,same]
  have eqk : p.k.val = r.k.val := by
    change p.wb.val / (p.ra.val*p.b) = r.wb.val / (r.ra.val*r.b)
    rw [a,b,same]
  have eql : p.l.val = r.l.val := by
    change p.wd.val / (p.ra.val*p.d) = r.wd.val / (r.ra.val*r.d)
    rw [a,hw]
    have t := r.ra.pos
    have u := p.hd
    have v := r.hd
    field_simp
  have eqm : (p.ac.ratio p.rc).val = (r.ac.ratio r.rc).val := by
    change p.ra.val*p.c / p.rc.val = r.ra.val*r.c / r.rc.val
    rw [a,hr]
    have t := p.rc.pos
    have u := p.hc
    have v := r.hc
    field_simp
  apply (Axes.cross (p.solid np) (r.solid nr) hinge p.directArgs).pointwise
  intro e
  rw [p.spin,r.spin,p.directRim _ rfl rfl rfl,r.directRim _ eqk eql eqm]

end
end HexMesh.Cone.Shell.Sheet
