import Cone.Flight

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj 
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


open Frame4

structure Ready (p : Frame4) (L R : H) (s : Rate) (x : Cut) (σ : ℤ) : Prop where
  hp : p.Pos
  hs : s.Pos
  l : 0 < L 3
  first : p.Aligned x L σ
  second : (p.move L s).Aligned uncut R σ

def score (p : Frame4) (L : H) (s : Rate) (x : Cut) (w : Dye) (e : Test) :=
  p.disk w e - p.holes (p.move L s) w x e

variable {p q : Frame4} {L R : H} {σ : ℤ} {s t : Rate} {x y : Cut}

lemma run (w : Dye) (nz : σ ≠ 0)
    (left : Ready p L R s x σ) (right : Ready q R L t y (-σ))
    (a : p.a=q.a) (b : p.b=q.b) (o : p.o=q.o)
    {ρ : ℝ} (pos : 0 < ρ) (eq : R-L = ρ • (q.d-p.d)) (safe : p.safe L R σ) :
    Realizes (x.cost+13+(y.cost+13)+6)
      (fun e => σ * (score p L s x w e - score q R t y w e)) := by
  have neg := neg_ne_zero.mpr nz
  have u := go w nz left.hp left.hs left.l left.first
  have v := go w nz (advanced left.hp left.hs left.l) (Rate.also right.hs pos) right.l left.second
  have j := go w neg right.hp right.hs right.l right.first
  have k := go w neg (advanced right.hp right.hs right.l) (Rate.also left.hs pos) left.l right.second
  have r := runs_six (ρ:=ρ) w nz left.hp left.hs right.hs left.l right.l safe
  apply (((u.add v).add (j.add k)).add r).pointwise
  intro e
  have h := coincide (s:=s) (t:=t) pos eq a b o
  have no (f g : Frame4) : f.holes g w uncut e = 0 := by simp [holes,uncut]
  have z₁ : p.ring (p.move R t) w e = q.ring (q.move R t) w e := by
    simp only [ring,move,a,b,o]
  have z₂ : (p.move R t).ring ((p.move R t).move L (s.next ρ)) w e =
      (q.move R t).ring ((q.move R t).move L (s.next ρ)) w e := by simp only [ring,move,a,b,o]
  rw [z₁,z₂,h,no,no]
  unfold score
  ring

lemma onestep (p : Frame4) (L : H) (s : Rate) (w : Dye) (e : Test) :
    score p L s uncut w e = p.disk w e := by simp [score,holes,uncut]


end
end HexMesh.Cone.Sweep

