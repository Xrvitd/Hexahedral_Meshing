import Cone.SingleBound

/-! A reusable geometric certificate for jointly projected pairs.
The same edge can be omitted from both adjacent fans if the three
homogeneous rails coincide, including their positive weights. -/
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800


structure Marking where
  x : ℕ → Space
  edge : ℕ → H
  /-- The moved endpoint may depend on the other end of the seam. -/
  shifted : ℕ → ℕ → H
  o : H
  tip : ℕ → ℕ → H

structure Panel where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

namespace Marking
variable (m : Marking)
def rail (i j : ℕ) : Rail := (m.edge i, m.shifted i j)
def sides (i j : ℕ) (z : Test) :=
  z.tri (m.edge i) (m.edge j) m.o
def gap (i j : ℕ) (z : Test) :=
  tube z (m.rail i j) (m.rail j i) (m.o,m.tip i j)
def bill (p : Panel) (k : Cut) (z : Test) :=
  z.quad (m.x p.a) (m.x p.b) (m.x p.c) (m.x p.d) +
    m.sides p.c p.b z - m.sides p.c p.d z + m.sides p.a p.d z -
    ((if k.first then m.gap p.c p.b z else 0) -
     (if k.second then m.gap p.c p.d z else 0) +
     (if k.third then m.gap p.a p.d z else 0))

def seam (i j : ℕ) (r b o : Rail) : Prop :=
  r = m.rail i j ∧ b = m.rail j i ∧ o = (m.o,m.tip i j)

structure Reads (u : Panel) (k : Cut) (p q : Frame4) (w : Dye) : Prop where
  a : dropH p.a = m.x u.a
  b : dropH p.b = m.x u.b
  c : dropH p.c = m.x u.c
  d : dropH p.d = m.x u.d
  ra : w.a.val • p.a = (m.edge u.a)
  rb : w.b.val • p.b = (m.edge u.b)
  rc : w.c.val • p.c = (m.edge u.c)
  rd : w.d.val • p.d = (m.edge u.d)
  apex : p.o = m.o
  ab : k.first = true → m.seam u.c u.b (w.c.val • (p.c,q.c)) (w.b.val • (p.b,q.b)) (p.o,q.o)
  bc : k.second = true → m.seam u.c u.d (w.c.val • (p.c,q.c)) (w.d.val • (p.d,q.d)) (p.o,q.o)
  cd : k.third = true → m.seam u.a u.d (w.a.val • (p.a,q.a)) (w.d.val • (p.d,q.d)) (p.o,q.o)

lemma pay {p q : Frame4} {w : Dye} {k : Cut} {u : Panel} (r : m.Reads u k p q w) (z : Test) :
    p.disk w z - p.holes q w k z = m.bill u k z := by
  simp only [bill,Frame4.disk,Test.face,r.a,r.b,r.c,r.d,r.ra,r.rb,r.rc,r.rd,r.apex,sides]
  congr 1
  have joint {i j : ℕ} {r b o : Rail} {h : Bool} (ok : h = true → m.seam i j r b o) :
      (if h then tube z r b o else 0) = if h then m.gap i j z else 0 := by
    split
    · rename_i t
      obtain ⟨u,v,y⟩ := ok t
      rw [u,v,y]
      rfl
    rfl
  unfold Frame4.holes
  rw [joint r.ab,joint r.bc,joint r.cd]

/-- All fields are coordinate checks, with no mesh existence assumption. -/
def Joined (u v : Panel) (x y : Cut) (σ : ℤ) : Prop :=
  ∃ (p q : Frame4) (L R : H) (s t : Rate) (w : Dye) (ρ : ℝ),
    Ready p L R s x σ ∧ Ready q R L t y (-σ) ∧
    p.a=q.a ∧ p.b=q.b ∧ p.o=q.o ∧ 0 < ρ ∧ R-L = ρ • (q.d-p.d) ∧
    p.safe L R σ ∧ m.Reads u x p (p.move L s) w ∧ m.Reads v y q (q.move R t) w

lemma join {u v : Panel} {x y : Cut} {σ : ℤ} (nz : σ ≠ 0) (g : m.Joined u v x y σ) :
    Realizes (x.cost+13+(y.cost+13)+6) (fun z => σ * (m.bill u x z - m.bill v y z)) := by
  obtain ⟨p,q,L,R,s,t,w,ρ,h,k,a,b,o,pos,eq,safe,l,r⟩ := g
  apply (run w nz h k a b o pos eq safe).pointwise
  intro z
  unfold score
  rw [m.pay l,m.pay r]
end Marking

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Marking.join
