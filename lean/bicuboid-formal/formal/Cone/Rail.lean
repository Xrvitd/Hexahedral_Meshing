import Cone.Shutter

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj 
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


/-- The two homogeneous endpoints of a line segment cut out by a sweep.
A rail is allowed to be scaled by a *common* positive number. -/
abbrev Rail := H × H

def Runs (L : H) (u : Rail) :=
  0 < u.1 3 ∧ 0 < u.2 3 ∧ ∃ t : ℝ, 0 < t ∧ u.2 = u.1 + t • L

variable {L : H} {a b c d : Rail}

lemma Runs.add (x : Runs L a) (y : Runs L b) : Runs L (a+b) := by
  obtain ⟨ha,ka,s,ps,e⟩ := x
  obtain ⟨hb,kb,t,pt,f⟩ := y
  refine ⟨add_pos ha hb,add_pos ka kb,s+t,add_pos ps pt,?_⟩
  change a.2+b.2=a.1+b.1+(s+t) • L
  rw [e,f,add_smul]; abel

lemma Runs.scale (x : Runs L a) {k : ℝ} (pk : 0 < k) : Runs L (k • a) := by
  obtain ⟨p,q,s,h,e⟩ := x
  refine ⟨mul_pos pk p,mul_pos pk q,k*s,mul_pos pk h,?_⟩
  change k • a.2 = k • a.1 + (k*s) • L
  rw [e,smul_add,smul_smul]

lemma Runs.side (x : Runs L a) (y : Runs L b) :
    D (dropH a.1) (dropH b.1) (dropH b.2) (dropH a.2) := by
  obtain ⟨ha,ka,s,ps,e⟩ := x
  obtain ⟨hb,kb,t,pt,f⟩ := y
  have q : Diag a.1 b.1 b.2 a.2 := by rw [e,f]; exact Collar.along _ _ _ ps pt
  exact q.dropped ha hb kb ka

def side (e : Test) (a b : Rail) := e.face a.1 b.1 b.2 a.2
lemma side_rev (e : Test) (x : Runs L a) (y : Runs L b) : side e b a = -side e a b :=
  (x.side y).revQ e

lemma side_scale (e : Test) (x y : Rail) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    side e (s • x) (t • y) = side e x y := by
  simp only [side,Test.face,Prod.smul_fst,Prod.smul_snd,drop_scale _ hs,drop_scale _ ht]

def slab (e : Test) (a b c d : Rail) :=
  e.face a.1 b.1 c.1 d.1 - e.face a.2 b.2 c.2 d.2 -
    side e a b - side e b c - side e c d - side e d a

lemma one (r : Runs L a) (s : Runs L b) (t : Runs L c) (u : Runs L d)
    (q : Diag a.1 b.1 c.1 d.1) (v : Diag a.2 b.2 c.2 d.2)
    {σ : ℤ} (nz : σ ≠ 0) (sig : sgn (vol a.1 b.1 d.1 L) = σ) :
    Realizes 1 (fun e => σ * slab e a b c d) := by
  have h : J (dropH a.1) (dropH b.1) (dropH d.1) (dropH a.2) = σ := by
    obtain ⟨k,p,g⟩ := r.2.2
    rw [J,sig_drop r.1 s.1 u.1 r.2.1,g,vadd,on₁,zero_add,vmul,sgn_mul,sgn_pos p,one_mul,sig]
  have w := wrap (q.dropped r.1 s.1 t.1 u.1) (v.dropped r.2.1 s.2.1 t.2.1 u.2.1)
    (r.side s) (s.side t) (t.side u) (u.side r) (by rw [h];exact nz)
  rw [h] at w
  exact w

lemma scaled_vol (a b c d : H) {r t u : ℝ} (pr : 0<r) (pt : 0<t) (pu : 0<u) :
    sgn (vol (r • a) (t • b) (u • c) d) = sgn (vol a b c d) := by
  simpa only [one_smul] using vol_sgn a b c d pr pt pu zero_lt_one

end
end HexMesh.Cone.Sweep

