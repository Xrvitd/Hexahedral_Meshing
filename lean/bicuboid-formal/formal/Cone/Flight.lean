import Cone.RimRun

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj 
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


structure Rate where
  a : ℝ
  b : ℝ
  d : ℝ
  o : ℝ

namespace Rate
def c (s : Rate) := s.b + s.d - s.a
def Pos (s : Rate) := 0 < s.a ∧ 0 < s.b ∧ 0 < s.c ∧ 0 < s.d ∧ 0 < s.o
def next (s : Rate) (r : ℝ) : Rate := ⟨s.a,s.b,s.d+1/r,s.o⟩
lemma also {s : Rate} (hs : s.Pos) {r : ℝ} (hr : 0 < r) : (s.next r).Pos := by
  refine ⟨hs.1,hs.2.1,?_,add_pos hs.2.2.2.1 (by positivity),hs.2.2.2.2⟩
  rw [show (s.next r).c = s.c+1/r by unfold next c;ring]
  exact add_pos hs.2.2.1 (by positivity)
end Rate

namespace Frame4
variable (p q : Frame4) (L R : H) (s t : Rate)
def Pos := 0 < p.a 3 ∧ 0 < p.b 3 ∧ 0 < p.c 3 ∧ 0 < p.d 3 ∧ 0 < p.o 3
def move : Frame4 := ⟨p.a+s.a • L,p.b+s.b • L,p.d+s.d • L,p.o+s.o • L⟩
lemma move_c : (p.move L s).c = p.c+s.c • L := by
  unfold move c Rate.c;dsimp only;rw [sub_smul,add_smul];abel

variable {p q L R s t}

lemma walk (hp : p.Pos) (hs : s.Pos) (l : 0 < L 3) :
    Runs L (p.a,(p.move L s).a) ∧ Runs L (p.b,(p.move L s).b) ∧
    Runs L (p.c,(p.move L s).c) ∧ Runs L (p.d,(p.move L s).d) ∧ Runs L (p.o,(p.move L s).o) := by
  have step (A : H) (k : ℝ) (x : 0 < A 3) (y : 0 < k) : Runs L (A,A+k • L) :=
    ⟨x,add_pos x (mul_pos y l),_,y,rfl⟩
  rw [move_c]
  exact ⟨step _ _ hp.1 hs.1, step _ _ hp.2.1 hs.2.1, step _ _ hp.2.2.1 hs.2.2.1,
    step _ _ hp.2.2.2.1 hs.2.2.2.1,step _ _ hp.2.2.2.2 hs.2.2.2.2⟩

lemma advanced (hp : p.Pos) (hs : s.Pos) (l : 0 < L 3) : (p.move L s).Pos := by
  obtain ⟨a,b,c,d,o⟩ := walk hp hs l
  exact ⟨a.2.1,b.2.1,c.2.1,d.2.1,o.2.1⟩

lemma go {x : Cut} (w : Dye) {σ : ℤ} (nz : σ ≠ 0)
    (hp : p.Pos) (hs : s.Pos) (l : 0 < L 3) (sig : p.Aligned x L σ) :
    Realizes x.cost (fun e => σ * (p.disk w e - (p.move L s).disk w e -
      p.ring (p.move L s) w e - p.holes (p.move L s) w x e)) := by
  obtain ⟨a,b,c,d,o⟩ := walk hp hs l
  exact fan nz w x a b c d o sig

lemma coincide {ρ : ℝ} (pos : 0 < ρ) (eq : R-L = ρ • (q.d-p.d))
    (a : p.a=q.a) (b : p.b=q.b) (o : p.o=q.o) :
    (p.move L s).move R (t.next ρ) = (q.move R t).move L (s.next ρ) := by
  have j : p.d+s.d • L+(t.d+1/ρ) • R = q.d+t.d • R+(s.d+1/ρ) • L := by
    have v := congrArg (fun x : H => (1/ρ) • x) eq
    dsimp only at v
    rw [smul_sub,smul_smul,one_div,inv_mul_cancel₀ pos.ne',one_smul] at v
    rw [add_smul,add_smul,one_div,show ρ⁻¹ • R=q.d-p.d+ρ⁻¹ • L from sub_eq_iff_eq_add.mp v]
    abel
  unfold move Rate.next
  dsimp only
  rw [a,b,o,j]
  congr 1 <;> abel

def safe (p : Frame4) (L R : H) (σ : ℤ) :=
  sgn (vol p.a p.b L R) = σ ∧ sgn (vol p.b p.o L R) = σ ∧ sgn (vol p.o p.a L R) = σ

lemma runs_six {ρ : ℝ} {σ : ℤ} (w : Dye) (nz : σ ≠ 0)
    (hp : p.Pos) (hs : s.Pos) (ht : t.Pos) (l : 0 < L 3) (r : 0 < R 3)
    (sig : p.safe L R σ) :
    Realizes 6 (fun e => σ * (p.ring (p.move L s) w e +
        (p.move L s).ring ((p.move L s).move R (t.next ρ)) w e -
        p.ring (p.move R t) w e - (p.move R t).ring ((p.move R t).move L (s.next ρ)) w e)) := by
  let A : Loop := (p.a,s.a,t.a)
  let B : Loop := (p.b,s.b,t.b)
  let O : Loop := (p.o,s.o,t.o)
  have ga : Loop.good A := ⟨hp.1,hs.1,ht.1⟩
  have gb : Loop.good B := ⟨hp.2.1,hs.2.1,ht.2.1⟩
  have go : Loop.good O := ⟨hp.2.2.2.2,hs.2.2.2.2,ht.2.2.2.2⟩
  have h (X Y : H) {a b : ℝ} (i : 0 < a) (j : 0 < b) (z : sgn (vol X Y L R) = σ) :
      sgn (vol (a • X) (b • Y) L R) = σ := by
    simpa only [one_smul] using (vol_sgn X Y L R i j zero_lt_one zero_lt_one).trans z
  apply (Loop.all_six nz (ga.scale w.a.pos) (gb.scale w.b.pos) go l r
    (h _ _ w.a.pos w.b.pos sig.1)
    (by simpa only [one_smul] using h _ _ w.b.pos zero_lt_one sig.2.1)
    (by simpa only [one_smul] using h _ _ zero_lt_one w.a.pos sig.2.2)).pointwise
  intro e
  simp only [Loop.bill,Loop.roundTrip,map_smul]
  have swap (x : Loop) : Loop.south L R x = (Loop.right x R, Loop.right x R+x.2.1 • L) := by
    change (_, Loop.apex x L R) = _
    rw [Loop.turn]
  simp only [swap]
  rfl

end Frame4

end
end HexMesh.Cone.Sweep

