import Cone.Seams
import Cone.Assignment

namespace HexMesh.Cone
open Sweep Sweep.Layout
noncomputable section

namespace Axes
variable {p q : Axes}

/-- When the ratio exceeds one we can identify both seams. -/
theorem paired_tight (hp : p.Solid) (hq : q.Solid) (u : Args)
    (ha : p.a = q.a) (hb : p.b = u.m.val • q.b) (ho : p.o = q.o) (ht : q.turn = -p.turn)
    (big : 1 < u.m.val) :
    Realizes 159 (fun e => p.turn * p.rim u e + q.turn * q.coreCover u e) := by
  let r : Axes := ⟨q.a,q.b,p.d,q.o⟩
  have spin : p.turn = r.turn := by
    unfold turn det r
    dsimp only
    rw [ha,hb,ho]
    simpa only [one_smul] using
      (vol_sgn q.a q.b p.d q.o zero_lt_one u.m.pos zero_lt_one zero_lt_one)
  have op : Hinge q r := ⟨rfl,rfl,rfl,by rw [ht,_root_.neg_neg,spin]⟩
  obtain ⟨l,a,b,d,eq⟩ := opposite hq op
  obtain ⟨w,m,wa,wb,wl,wd⟩ := parameters _ a b _ d big l.pos
  let f : Frame4 := ⟨q.a,q.b,q.d,q.o⟩
  have x : T w f = p.d := by
    unfold T
    rw [wa,wb,wl,wd]
    exact eq.symm
  have y : outer w f = p := by
    unfold outer
    rw [x,m]
    change Axes.mk q.a (u.m.val • q.b) p.d q.o = p
    rw [←ha,←hb,←ho]
  have hb' : (base f).Solid := hq
  have h' := unified w f u hb' (by rw [y];exact hp) m.symm (by rw [y];exact ht)
  rw [y] at h'
  exact h'

end Axes

namespace Shell.Sheet
open Proj
variable (p r : Sheet)

theorem tight (large : r.b < p.b) (np : orient p.A p.B p.D p.O ≠ 0) (nr : orient r.A r.B r.D r.O ≠ 0)
    (ha : p.A = r.A) (hb : p.B = r.B) (ho : p.O = r.O)
    (a : p.ra = r.ra) (b : p.wb = r.wb)
    (hr : p.ra.val = p.rc.val * (p.b/r.b/p.c))
    (hw : r.wd.val = p.wb.val * (r.d/p.b))
    (s : sgn (orient r.A r.B r.D r.O) = -sgn (orient p.A p.B p.D p.O)) :
    Realizes 159 (fun e => sgn (orient p.A p.B p.D p.O) * p.boundary e +
      sgn (orient r.A r.B r.D r.O) * r.boundary e) := by
  have h1 : p.axes.a = r.axes.a := by simp only [axes,a,ha]
  have h2 : p.axes.o = r.axes.o := congrArg hom ho
  have h3 : r.axes.turn = -p.axes.turn := by rw [p.spin,r.spin,s]
  have big : 1 < (p.params r).m.val := (one_lt_div r.hb).mpr large
  apply (Axes.paired_tight (p.solid np) (r.solid nr) (p.params r) h1 (p.common r a hb) h2 h3 big).pointwise
  intro e
  rw [p.spin,r.spin,p.first r e hr,p.second r e a b hb hw]
end Shell.Sheet

end
end HexMesh.Cone
#print axioms HexMesh.Cone.Axes.paired_tight
#print axioms HexMesh.Cone.Shell.Sheet.tight

