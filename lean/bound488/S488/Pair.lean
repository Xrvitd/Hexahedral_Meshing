import S488.StarW
import S488.StarF
import Cone.TriMesh

/-! The star in the place of `flex_pair`: 151 cells for two sheets if one of
the two new corners is visible. The visibility tests need only signs of volumes. -/
namespace HexMesh.Cone.Shell
open Set Proj Sweep Collar
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Sheet
variable (p r : Sheet)

/-- The cell sits on the first sheet, the star is above `A`. -/
def LitA : Prop := ∃ α β l w : ℝ, 0 < l ∧ 1 < β+l ∧
  r.grid.d = α • p.grid.a + β • p.grid.b + (-l) • p.grid.d + w • p.grid.o
/-- The cell sits on the second sheet, the star is above `B`. -/
def LitB : Prop := ∃ α β l w : ℝ, 0 < l ∧ 1+p.b/r.b < α ∧
  p.grid.d = α • r.grid.a + β • r.grid.b + (-l) • r.grid.d + w • r.grid.o

theorem star (np : orient p.A p.B p.D p.O ≠ 0) (nr : orient r.A r.B r.D r.O ≠ 0)
    (ha : p.A = r.A) (hb : p.B = r.B) (ho : p.O = r.O)
    (a : p.ra = r.ra) (b : p.wb = r.wb)
    (hr : p.ra.val = p.rc.val * (p.b/r.b/p.c))
    (hw : r.wd.val = p.wb.val * (r.d/p.b))
    (s : sgn (orient r.A r.B r.D r.O) = -sgn (orient p.A p.B p.D p.O))
    (lit : p.LitA r ∨ p.LitB r) :
    Realizes 151 (fun e => sgn (orient p.A p.B p.D p.O) * p.boundary e +
      sgn (orient r.A r.B r.D r.O) * r.boundary e) := by
  have h1 : p.grid.a = r.grid.a := by simp only [grid,axes,a,ha]
  have h2 : p.grid.o = r.grid.o := congrArg hom ho
  have h3 : p.grid.b = (p.params r).m.val • r.grid.b := p.common r a hb
  have sp : sgn p.grid.det = sgn (orient p.A p.B p.D p.O) := p.spin
  have sr : sgn r.grid.det = -sgn (orient p.A p.B p.D p.O) := r.spin.trans s
  have main : Realizes 151 (fun t => sgn (orient p.A p.B p.D p.O) *
      (p.grid.disk (Layout.tint2 (p.params r)) t-
        (Trident.base r.grid).coreCover (p.params r) t)) := by
    rcases lit with ⟨α,β,l,w,hl,k,eq⟩|⟨α,β,l,w,hl,k,eq⟩
    · exact Star.starW (sgn_ne np) h1 h3 h2 (p.solid np) (r.solid nr) sp sr hl k eq
    · exact Star.starF (sgn_ne np) h1 h3 h2 (p.solid np) (r.solid nr) sp sr hl k eq
  apply main.pointwise
  intro e
  rw [←p.tint r hr,p.disk_grid,show Trident.base r.grid=r.axes from rfl,p.second r e a b hb hw,s]
  ring

variable {p r}
open Sweep.Equator in
/-- The diagonal plane at the common red corner sees both far corners. -/
lemma litA_of {m : ℝ} {σ : ℤ} (hm : 0 < m) (nz : σ ≠ 0) (a : p.grid.a = r.grid.a)
    (b : p.grid.b = m • r.grid.b) (o : p.grid.o = r.grid.o)
    (sp : sgn p.grid.det = σ) (sr : sgn r.grid.det = -σ)
    (t : sgn (vol p.grid.a p.grid.c (p.grid.d+r.grid.d) p.grid.o) = -σ) : p.LitA r := by
  have n : sgn p.grid.det ≠ 0 := by rw [sp];exact nz
  have nd : p.grid.det ≠ 0 := by intro e;rw [e,sgn_zero] at n;exact n rfl
  obtain ⟨α,β,δ,w,eq⟩ := expand4 nd r.grid.d
  have d0 : δ < 0 := by
    refine coef_neg (a:=vol p.grid.a p.grid.b r.grid.d p.grid.o) n ?_ ?_
    · have h := vol_sgn r.grid.a r.grid.b r.grid.d r.grid.o zero_lt_one hm zero_lt_one zero_lt_one
      simp only [one_smul] at h
      rw [a,b,o,h,sp]
      exact sr
    · rw [eq]
      exact Axes.vol_expand (p:=⟨p.grid.a,p.grid.b,p.grid.d,p.grid.o⟩) _ _ _ _
  have k : 1+δ-β < 0 := by
    refine coef_neg n (t.trans (congrArg Neg.neg sp.symm)) ?_
    rw [eq]
    simp only [Frame4.c,Frame4.det,vol,four,asRow,det3,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul]
    ring
  exact ⟨α,β,-δ,w,neg_pos.mpr d0,by linarith only [k],by rw [_root_.neg_neg];exact eq⟩

open Sweep.Equator in
/-- If the two far corners turn by less than a half turn around the common blue
corner, the star works for one of the two orders of the pair. -/
lemma litB_of {σ : ℤ} (nz : σ ≠ 0) (a : p.grid.a = r.grid.a)
    (b : p.grid.b = (p.b/r.b) • r.grid.b) (o : p.grid.o = r.grid.o)
    (sp : sgn p.grid.det = σ) (sr : sgn r.grid.det = -σ)
    (t : sgn (vol r.grid.b p.grid.c r.grid.c r.grid.o) = σ) : p.LitB r ∨ r.LitB p := by
  have pb := p.hb
  have rb := r.hb
  have hm : 0 < p.b/r.b := div_pos pb rb
  have n : sgn r.grid.det ≠ 0 := by rw [sr];exact neg_ne_zero.mpr nz
  have nd : r.grid.det ≠ 0 := by intro e;rw [e,sgn_zero] at n;exact n rfl
  obtain ⟨α,β,δ,w,eq⟩ := expand4 nd p.grid.d
  have d0 : δ < 0 := by
    refine coef_neg (a:=vol r.grid.a r.grid.b p.grid.d r.grid.o) n ?_ ?_
    · have h := vol_sgn r.grid.a r.grid.b p.grid.d r.grid.o zero_lt_one hm zero_lt_one zero_lt_one
      simp only [one_smul] at h
      rw [←h,←b,←a,←o,sr,_root_.neg_neg]
      exact sp
    · rw [eq]
      exact Axes.vol_expand (p:=⟨r.grid.a,r.grid.b,r.grid.d,r.grid.o⟩) _ _ _ _
  have k : -(α-1+δ) < 0 := by
    refine coef_neg n (t.trans (by rw [sr,_root_.neg_neg])) ?_
    rw [Frame4.c,a,b,eq]
    simp only [Frame4.c,Frame4.det,vol,four,asRow,det3,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul]
    ring
  have l0 : 0 < -δ := neg_pos.mpr d0
  rcases le_or_gt (p.b/r.b) (-δ) with g|g
  · exact .inl ⟨α,β,-δ,w,l0,by linarith only [k,g],by rw [_root_.neg_neg];exact eq⟩
  · refine .inr ⟨α/(-δ),β/(-δ)/(p.b/r.b),1/(-δ),w/(-δ),one_div_pos.mpr l0,?_,?_⟩
    · rw [lt_div_iff₀ l0]
      have q : r.b/p.b*(-δ) < 1 := by
        have q := mul_lt_mul_of_pos_left g (div_pos rb pb)
        rwa [show r.b/p.b*(p.b/r.b)=1 by field_simp] at q
      linarith only [k,q]
    · have dn := d0.ne
      rw [a,b,o,eq]
      funext j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      field_simp
      ring
end Sheet
end
end HexMesh.Cone.Shell

namespace HexMesh.Cone.Shell.Adaptive
open Ratios Collar Sweep
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {p : Positions} {o : Space} {q : Face → Shape}

/-- `flex_pair` with the star. For a reversed pair exchange `i` and `j`. -/
lemma flex_star (l : Admissible p o) (h : Ordered p o q)
    (r w : Id → Scale) (i j : Face) (a : (face i).a = (face j).a) (b : (face i).b = (face j).b)
    (t : winding j = -winding i)
    (lit : (leaf q r w i).LitA (leaf q r w j) ∨ (leaf q r w i).LitB (leaf q r w j))
    (red : (eqn q true i j .forward).Holds r) (blue : (eqn q false i j .forward).Holds w) :
    Realizes 151 (fun z => outer p o r w i z + outer p o r w j z) := by
  have nz (k : Face) : orient (q k).A (q k).B (q k).D (q k).O ≠ 0 := by
    rw [h.a,h.b,h.d,h.apex]; exact nzJ (l.2.1 k)
  have ai : (q i).A = (q j).A := by rw [h.a,h.a,a]
  have bi : (q i).B = (q j).B := by rw [h.b,h.b,b]
  have oi : (q i).O = (q j).O := by rw [h.apex,h.apex]
  have spin : sgn (orient (q j).A (q j).B (q j).D (q j).O) =
      -sgn (orient (q i).A (q i).B (q i).D (q i).O) := by
    simp only [h.a,h.b,h.d,h.apex]
    change sense p o j = -sense p o i
    rw [l.2.2 j,l.2.2 i,t,neg_mul]
  have boundary (k : Face) (z : Test) :
      sgn (orient (leaf q r w k).A (leaf q r w k).B (leaf q r w k).D (leaf q r w k).O) *
      (leaf q r w k).boundary z = outer p o r w k z := by
    simp only [Sheet.boundary,leaf,h.a,h.b,h.c,h.d,h.apex,outer,sense,footprint,patch]
  apply ((leaf q r w i).star (leaf q r w j) (nz i) (nz j) ai bi oi
    (congrArg r a) (congrArg w b) red blue spin lit).pointwise
  intro z
  rw [boundary,boundary]

lemma eqn_flip (red : Bool) (i j : Face) : eqn q red i j .reverse = eqn q red j i .forward := by
  cases red <;> rfl

/-- `W+cA=bD+dX` and `W+c'C=b'D+d'Z`: the plane `WAx` leaves `D` and the point
`dX+d'Z` of the waist diagonal on one side. -/
def Tip (p : Positions) (x : Space) : Prop := ∀ b c d b' c' d' : ℝ,
  hom (p 4) + c • hom (p 3) = b • hom (p 0) + d • hom (p 7) →
  hom (p 4) + c' • hom (p 1) = b' • hom (p 0) + d' • hom (p 5) →
  sgn (vol (hom (p 4)) (hom (p 3)) (d • hom (p 7) + d' • hom (p 5)) (hom x)) = sense p x 0

lemma tip_lit (l : Admissible p o) (h : Ordered p o q) (tip : Tip p o) (r w : Id → Scale) :
    (leaf q r w 3).LitA (leaf q r w 2) := by
  have s3 : sgn (leaf q r w 3).grid.det = -sense p o 0 := by
    rw [Double.spin h r w 3,l.2.2 3,show winding 3 = -1 by decide,neg_one_mul]
  have s2 : sgn (leaf q r w 2).grid.det = - -sense p o 0 := by
    rw [Double.spin h r w 2,l.2.2 2,show winding 2 = 1 by decide,one_mul,_root_.neg_neg]
  have d3 := (q 3).diagonal
  have d2 := (q 2).diagonal
  rw [h.a,h.b,h.c,h.d] at d3 d2
  have t := tip _ _ _ _ _ _ d3 d2
  have ra := (r 4).pos
  refine Sheet.litA_of ((leaf q r w 3).params (leaf q r w 2)).m.pos (neg_ne_zero.mpr (l.2.1 0))
    (by simp only [Sheet.grid,Sheet.axes,leaf,h.a];rfl)
    ((leaf q r w 3).common (leaf q r w 2) rfl (by simp only [leaf,h.b];rfl))
    (by simp only [Sheet.grid,Sheet.axes,leaf,h.apex]) s3 s2 ?_
  have e : (leaf q r w 3).grid.d+(leaf q r w 2).grid.d =
      (r 4).val • ((q 3).d • hom (p 7) + (q 2).d • hom (p 5)) := by
    rw [smul_add,smul_smul,smul_smul]
    simp only [Sheet.grid,Sheet.axes,leaf,h.d]
    rfl
  have ga : (leaf q r w 3).grid.a = (r 4).val • hom (p 4) := by
    simp only [Sheet.grid,Sheet.axes,leaf,h.a];rfl
  have gc : (leaf q r w 3).grid.c = ((r 4).val*(q 3).c) • hom (p 3) := by
    rw [Sheet.gridC];simp only [leaf,h.c];rfl
  have go : (leaf q r w 3).grid.o = (1:ℝ) • hom o := by
    rw [one_smul];simp only [Sheet.grid,Sheet.axes,leaf,h.apex]
  rw [e,ga,gc,go,vol_sgn _ _ _ _ ra (mul_pos ra (q 3).hc) ra zero_lt_one,_root_.neg_neg]
  exact t

lemma waist_lit (l : Admissible p o) (h : Ordered p o q)
    (t : J (p 7) (p 6) (p 4) o = -sense p o 0) (r w : Id → Scale) :
    (leaf q r w 8).LitB (leaf q r w 9) ∨ (leaf q r w 9).LitB (leaf q r w 8) := by
  have s8 : sgn (leaf q r w 8).grid.det = -sense p o 0 := by
    rw [Double.spin h r w 8,l.2.2 8,show winding 8 = -1 by decide,neg_one_mul]
  have s9 : sgn (leaf q r w 9).grid.det = - -sense p o 0 := by
    rw [Double.spin h r w 9,l.2.2 9,show winding 9 = 1 by decide,one_mul,_root_.neg_neg]
  have ra := (r 11).pos
  refine Sheet.litB_of (neg_ne_zero.mpr (l.2.1 0))
    (by simp only [Sheet.grid,Sheet.axes,leaf,h.a];rfl)
    ((leaf q r w 8).common (leaf q r w 9) rfl (by simp only [leaf,h.b];rfl))
    (by simp only [Sheet.grid,Sheet.axes,leaf,h.apex]) s8 s9 ?_
  have gb : (leaf q r w 9).grid.b = ((r 11).val*(q 9).b) • hom (p 7) := by
    simp only [Sheet.grid,Sheet.axes,leaf,h.b];rfl
  have gc : (leaf q r w 8).grid.c = ((r 11).val*(q 8).c) • hom (p 6) := by
    rw [Sheet.gridC];simp only [leaf,h.c];rfl
  have gc' : (leaf q r w 9).grid.c = ((r 11).val*(q 9).c) • hom (p 4) := by
    rw [Sheet.gridC];simp only [leaf,h.c];rfl
  have go : (leaf q r w 9).grid.o = (1:ℝ) • hom o := by
    rw [one_smul];simp only [Sheet.grid,Sheet.axes,leaf,h.apex]
  rw [gb,gc,gc',go,vol_sgn _ _ _ _ (mul_pos ra (q 9).hb) (mul_pos ra (q 8).hc)
    (mul_pos ra (q 9).hc) zero_lt_one]
  exact t

end
end HexMesh.Cone.Shell.Adaptive
#print axioms HexMesh.Cone.Shell.Adaptive.flex_star
#print axioms HexMesh.Cone.Shell.Adaptive.tip_lit
#print axioms HexMesh.Cone.Shell.Adaptive.waist_lit
