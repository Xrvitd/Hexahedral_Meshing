import Cone.Patch

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj 
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


/-- The four radial weights have no prescribed relation. -/
structure Dye where
  a : Scale
  b : Scale
  c : Scale
  d : Scale

structure Cut where
  first : Bool
  second : Bool
  third : Bool

def uncut : Cut := ⟨false,false,false⟩
def units (k : Bool) : ℕ := if k then 0 else 4
def Cut.cost (x : Cut) := 1 + units x.first + units x.second + units x.third

structure Frame4 where
  a : H
  b : H
  d : H
  o : H

namespace Frame4
variable (p q : Frame4)
def c := p.b + p.d - p.a

def disk (w : Dye) (e : Test) :=
  e.face p.a p.b p.c p.d + e.tri (w.c.val • p.c) (w.b.val • p.b) p.o -
    e.tri (w.c.val • p.c) (w.d.val • p.d) p.o + e.tri (w.a.val • p.a) (w.d.val • p.d) p.o

def ring (w : Dye) (e : Test) :=
  rim e (w.a.val • (p.a,q.a)) (w.b.val • (p.b,q.b)) (p.o,q.o)

def holes (w : Dye) (x : Cut) (e : Test) :=
  (if x.first then tube e (w.c.val • (p.c,q.c)) (w.b.val • (p.b,q.b)) (p.o,q.o) else 0) -
  (if x.second then tube e (w.c.val • (p.c,q.c)) (w.d.val • (p.d,q.d)) (p.o,q.o) else 0) +
  (if x.third then tube e (w.a.val • (p.a,q.a)) (w.d.val • (p.d,q.d)) (p.o,q.o) else 0)

def Aligned (x : Cut) (L : H) (σ : ℤ) :=
  sgn (vol p.a p.b p.d L) = σ ∧
    (x.first = false → sgn (vol p.c p.b p.o L) = σ) ∧
    (x.second = false → sgn (vol p.c p.d p.o L) = -σ) ∧
    (x.third = false → sgn (vol p.a p.d p.o L) = σ)

lemma quadrilateral : Diag p.a p.b p.c p.d := Diag.unit (by unfold c;abel)
end Frame4

lemma empty : Realizes 0 (fun _ => 0) := ⟨Fin.elim0,by simp⟩

lemma part {L : H} {r b o : Rail} (u : Runs L r) (v : Runs L b) (w : Runs L o)
    {σ : ℤ} (nz : σ ≠ 0) (k : Bool) (sig : k = false → sgn (vol r.1 b.1 o.1 L) = σ) :
    Realizes (units k) (fun e => σ * (tube e r b o - if k then tube e r b o else 0)) := by
  cases k
  · simpa only [Bool.false_eq_true,if_false,sub_zero] using patch u v w nz (sig rfl)
  · apply empty.pointwise
    intro e; simp

lemma fan {p q : Frame4} {L : H} {σ : ℤ} (nz : σ ≠ 0) (w : Dye) (x : Cut)
    (a : Runs L (p.a,q.a)) (b : Runs L (p.b,q.b))
    (c : Runs L (p.c,q.c)) (d : Runs L (p.d,q.d)) (o : Runs L (p.o,q.o))
    (sig : p.Aligned x L σ) :
    Realizes x.cost (fun e => σ * (p.disk w e - q.disk w e - p.ring q w e - p.holes q w x e)) := by
  have h := one a b c d p.quadrilateral q.quadrilateral nz sig.1
  have a' := a.scale w.a.pos
  have b' := b.scale w.b.pos
  have c' := c.scale w.c.pos
  have d' := d.scale w.d.pos
  have first := part c' b' o nz x.first (fun g => by
    simpa only [Prod.smul_fst,one_smul] using (scaled_vol p.c p.b p.o L w.c.pos w.b.pos zero_lt_one |>.trans
      (by simpa only [one_smul] using sig.2.1 g)))
  have second := part c' d' o (neg_ne_zero.mpr nz) x.second (fun g => by
    simpa only [Prod.smul_fst,one_smul] using (scaled_vol p.c p.d p.o L w.c.pos w.d.pos zero_lt_one |>.trans
      (sig.2.2.1 g)))
  have third := part a' d' o nz x.third (fun g => by
    simpa only [Prod.smul_fst,one_smul] using (scaled_vol p.a p.d p.o L w.a.pos w.d.pos zero_lt_one |>.trans
      (sig.2.2.2 g)))
  apply (((h.add first).add second).add third).pointwise
  intro e
  simp only [slab,tube,Frame4.holes,Frame4.disk,Frame4.ring,rim,
    side_scale e _ _ w.a.pos w.b.pos,side_scale e _ _ w.c.pos w.b.pos,
    side_scale e _ _ w.c.pos w.d.pos,side_scale e _ _ w.a.pos w.d.pos,
    side_rev e b c,side_rev e d a,Prod.smul_fst,Prod.smul_snd]
  ring

end
end HexMesh.Cone.Sweep

