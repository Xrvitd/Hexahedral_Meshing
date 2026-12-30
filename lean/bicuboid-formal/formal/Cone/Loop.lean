import Cone.Fan

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj 
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


abbrev Loop := H × ℝ × ℝ

namespace Loop
variable (x : Loop) (L R : H)
def good := 0 < x.1 3 ∧ 0 < x.2.1 ∧ 0 < x.2.2
def left := x.1 + x.2.1 • L
def right := x.1 + x.2.2 • R
def apex := left x L + x.2.2 • R
def face (e : Test) := e.face x.1 (left x L) (apex x L R) (right x R)
def leg (L R : H) (e : Test) (x y : Loop) :=
  side e (x.1,left x L) (y.1,left y L) +
  side e (left x L,apex x L R) (left y L,apex y L R) -
  side e (x.1,right x R) (y.1,right y R) -
  side e (right x R,apex x L R) (right y R,apex y L R)

lemma turn : apex x L R = right x R + x.2.1 • L := by unfold apex left right;abel

variable {x y : Loop} {L R : H}

lemma good.add (p : good x) (q : good y) : good (x+y) :=
  ⟨add_pos p.1 q.1,add_pos p.2.1 q.2.1,add_pos p.2.2 q.2.2⟩

lemma good.scale (p : good x) {t : ℝ} (h : 0 < t) : good (t • x) :=
  ⟨mul_pos h p.1,mul_pos h p.2.1,mul_pos h p.2.2⟩

lemma legs (p : good x) (l : 0 < L 3) (r : 0 < R 3) :
    Runs L (x.1,left x L) ∧ Runs R (x.1,right x R) ∧
    Runs R (left x L,apex x L R) ∧ Runs L (right x R,apex x L R) ∧
    D (dropH x.1) (dropH (left x L)) (dropH (apex x L R)) (dropH (right x R)) := by
  have u : 0 < left x L 3 := add_pos p.1 (mul_pos p.2.1 l)
  have v : 0 < right x R 3 := add_pos p.1 (mul_pos p.2.2 r)
  have w : 0 < apex x L R 3 := add_pos u (mul_pos p.2.2 r)
  have z : Diag x.1 (left x L) (apex x L R) (right x R) := Diag.unit (by
    unfold apex left right;abel)
  exact ⟨⟨p.1,u,_,p.2.1,rfl⟩,⟨p.1,v,_,p.2.2,rfl⟩,⟨u,w,_,p.2.2,rfl⟩,
    ⟨v,w,_,p.2.1,turn _ _ _⟩,z.dropped p.1 u w v⟩

lemma corner (x y L R : H) (a b : ℝ) :
    vol x (x+a • L) (x+b • R) y = a*b*vol x y L R := by
  simp only [vol,four,asRow,det3,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring

lemma belt_one (p : good x) (q : good y) (l : 0 < L 3) (r : 0 < R 3)
    {σ : ℤ} (nz : σ ≠ 0) (sig : sgn (vol x.1 y.1 L R) = σ) :
    Realizes 1 (fun e => σ * (face x L R e - face y L R e + leg L R e x y)) := by
  obtain ⟨a,b,c,d,g⟩ := legs p l r
  obtain ⟨i,j,k,m,h⟩ := legs q l r
  have s := a.side i
  have t := c.side k
  have u := d.side m
  have v := b.side j
  have eq : J (dropH x.1) (dropH (left x L)) (dropH (right x R)) (dropH y.1) = σ := by
    rw [J,sig_drop p.1 a.2.1 b.2.1 q.1,left,right,corner,sgn_mul,sgn_pos (mul_pos p.2.1 p.2.2),one_mul,sig]
  apply (wrap g h s.flip t.flip u.rot.rot.rot v.rot.rot.rot (by rw [eq];exact nz)).pointwise
  intro e
  have t1 := s.flipQ e
  have t2 := t.flipQ e
  have t3 := (u.rot.rot.rotQ e).trans ((u.rot.rotQ e).trans (u.rotQ e))
  have t4 := (v.rot.rot.rotQ e).trans ((v.rot.rotQ e).trans (v.rotQ e))
  rw [eq]
  simp only [walls,face,leg,side,Test.face] at *
  rw [t1,t2,t3,t4]
  ring
end Loop

end
end HexMesh.Cone.Sweep

