import Cone.TriSolid

/-! A disk with two seams left out costs 50 cells together with its partner.
The library's `Route.travel` already gives all three hubs one linear rate. -/
namespace HexMesh.Cone.Sweep.Star
noncomputable section
open Collar Proj Filter Topology Equator Trident
open Shell.Sheet (beamrail beamrail_scale)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

/-- the wall at `c`–`b` is swept, both walls at `d` are seams -/
def keep₁ : Cut := ⟨false,true,true⟩
/-- the wall at `a`–`d` is swept, both walls at `c` are seams -/
def keep₃ : Cut := ⟨true,true,false⟩

lemma lift_route {S T : Frame4} {L : H} {k : Cut} (x r : Rate) (ρ : ℝ)
    (ho : 0 < S.o 3) (hx : L = S.mix x) (hr : S.mix r = L + ρ • (T.d-S.d))
    (c : inside x k) (xd : 0 < x.d) (ra : 0 < r.a) (rb : 0 < r.b) (rd : r.d = 0)
    (pos : 0 < ρ) : ∀ᶠ z : ℝ in atTop, Route S T (L+z • S.o) k := by
  filter_upwards [high ho (L 3),high zero_lt_one x.o,high zero_lt_one r.o] with z h1 h2 h3
  rw [mul_one] at h2 h3
  refine ⟨h1,⟨x.a,x.b,x.d,x.o+z⟩,⟨r.a,r.b,0,r.o+z⟩,ρ,?_,⟨h2,c⟩,xd,⟨ra,rb,h3,rfl⟩,pos,?_⟩
  · rw [hx]
    funext j
    simp only [Frame4.mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · funext j
    have e := congrFun hr j
    simp only [Frame4.mix,rd,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at e ⊢
    linear_combination e

/-- what a route needs besides its poles -/
structure Link (S T : Frame4) (σ : ℤ) : Prop where
  s : S.Pos
  t : T.Pos
  a : S.a = T.a
  b : S.b = T.b
  o : S.o = T.o
  hs : sgn S.det = σ
  ht : sgn T.det = -σ

lemma Link.go {S T : Frame4} {L : H} {k : Cut} {σ : ℤ} (h : Link S T σ) (r : Route S T L k)
    (w : Dye) (nz : σ ≠ 0) : ∀ᶠ e in tiny,
    Realizes (k.cost+13+(uncut.cost+13)+6)
      (fun z => σ*(score S L (short S e) k w z-T.disk w z)) :=
  r.travel w nz h.hs h.ht h.a h.b h.o h.s h.t

lemma holes₁ (p : Frame4) (L : H) (e : ℝ) (w : Dye) (z : Test) :
    p.holes (p.move L (short p e)) w keep₁ z =
      tube z (beamrail L e (w.a.val • p.a)) (beamrail L e (w.d.val • p.d)) (beamrail L e p.o) -
      tube z (beamrail L e (w.c.val • p.c)) (beamrail L e (w.d.val • p.d)) (beamrail L e p.o) := by
  simp only [Frame4.holes,keep₁,Bool.false_eq_true,if_true,if_false,zero_sub,Frame4.move_c,short_c]
  change -tube z (w.c.val • beamrail L e p.c) (w.d.val • beamrail L e p.d) (beamrail L e p.o) +
    tube z (w.a.val • beamrail L e p.a) (w.d.val • beamrail L e p.d) (beamrail L e p.o) = _
  rw [beamrail_scale,beamrail_scale,beamrail_scale]
  ring

lemma holes₃ (p : Frame4) (L : H) (e : ℝ) (w : Dye) (z : Test) :
    p.holes (p.move L (short p e)) w keep₃ z =
      tube z (beamrail L e (w.c.val • p.c)) (beamrail L e (w.b.val • p.b)) (beamrail L e p.o) -
      tube z (beamrail L e (w.c.val • p.c)) (beamrail L e (w.d.val • p.d)) (beamrail L e p.o) := by
  simp only [Frame4.holes,keep₃,Bool.false_eq_true,if_true,if_false,add_zero,Frame4.move_c,short_c]
  change tube z (w.c.val • beamrail L e p.c) (w.b.val • beamrail L e p.b) (beamrail L e p.o) -
    tube z (w.c.val • beamrail L e p.c) (w.d.val • beamrail L e p.d) (beamrail L e p.o) = _
  rw [beamrail_scale,beamrail_scale,beamrail_scale]

/-- the colours of the second sheet, written as a disk -/
def tintA (u : Args) : Dye := ⟨.unit,u.m.prod u.k,u.z,u.k⟩

lemma cover_disk (g : Frame4) (u : Args) (z : Test) :
    (base g).coreCover u z = g.disk (tintA u) z := by
  simp only [Axes.coreCover,Frame4.disk,tintA,base,Scale.unit,Scale.prod,one_smul,smul_smul]
  rfl

end
end HexMesh.Cone.Sweep.Star
