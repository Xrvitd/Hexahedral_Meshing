import Cone.Rail

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj 
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


variable {L : H} {r b o : Rail}

def rim (e : Test) (r b o : Rail) :=
  side e r b + side e b ((2:ℝ) • b + o) + side e ((2:ℝ) • b + o) (b + (2:ℝ) • o) +
    side e (b+(2:ℝ) • o) o + side e o (r+o) + side e (r+o) r

def tube (e : Test) (r b o : Rail) :=
  e.tri r.1 b.1 o.1 - e.tri r.2 b.2 o.2 - rim e r b o

private lemma grids (a b c : H) :
    let x := a+c
    let y := (2:ℝ) • b+c
    let z := b+(2:ℝ) • c
    let p := (21:ℝ) • a+(14:ℝ) • b+(13:ℝ) • c
    let q := (15:ℝ) • a+(10:ℝ) • b+(23:ℝ) • c
    Diag a b y p ∧ Diag x q z c ∧ Diag a p q x ∧ Diag p y z q := by
  intro x y z p q
  refine ⟨⟨21,12,13,1,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩,
    ⟨15,1,10,12,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩,
    ⟨96,5,7,96,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩,
    ⟨5,32,64,7,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩⟩
  all_goals funext i; simp only [x,y,z,p,q,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring

private lemma spins (a b c d : H) :
    let x := a+c
    let y := (2:ℝ) • b+c
    let p := (21:ℝ) • a+(14:ℝ) • b+(13:ℝ) • c
    let q := (15:ℝ) • a+(10:ℝ) • b+(23:ℝ) • c
    let v := vol a b c d
    vol a b p d = 13*v ∧ vol x q c d = 10*v ∧ vol a p x d = 14*v ∧ vol p y q d = 576*v := by
  intro x y p q v
  refine ⟨?_,?_,?_,?_⟩
  all_goals simp only [x,y,p,q,v,vol,four,asRow,det3,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring

lemma patch (u : Runs L r) (v : Runs L b) (w : Runs L o)
    {σ : ℤ} (nz : σ ≠ 0) (sig : sgn (vol r.1 b.1 o.1 L) = σ) :
    Realizes 4 (fun e => σ * tube e r b o) := by
  let x := r+o
  let y := (2:ℝ) • b+o
  let z := b+(2:ℝ) • o
  let p := (21:ℝ) • r+(14:ℝ) • b+(13:ℝ) • o
  let q := (15:ℝ) • r+(10:ℝ) • b+(23:ℝ) • o
  have hx : Runs L x := u.add w
  have hy : Runs L y := (v.scale (by norm_num : (0:ℝ)<2)).add w
  have hz : Runs L z := v.add (w.scale (by norm_num : (0:ℝ)<2))
  have hp : Runs L p := ((u.scale (by norm_num : (0:ℝ)<21)).add
    (v.scale (by norm_num : (0:ℝ)<14))).add (w.scale (by norm_num : (0:ℝ)<13))
  have hq : Runs L q := ((u.scale (by norm_num : (0:ℝ)<15)).add
    (v.scale (by norm_num : (0:ℝ)<10))).add (w.scale (by norm_num : (0:ℝ)<23))
  obtain ⟨l₁,l₂,l₃,l₄⟩ := grids r.1 b.1 o.1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := grids r.2 b.2 o.2
  obtain ⟨s₁,s₂,s₃,s₄⟩ := spins r.1 b.1 o.1 L
  have t₁ := one u v hy hp l₁ h₁ nz (by
    change sgn (vol r.1 b.1 ((21:ℝ) • r.1+(14:ℝ) • b.1+(13:ℝ) • o.1) L) = _
    rw [s₁,sgn_mul,sgn_pos (by norm_num : (0:ℝ)<13),one_mul,sig])
  have t₂ := one hx hq hz w l₂ h₂ nz (by
    simp only [x,q,Prod.fst_add,Prod.smul_fst]
    rw [s₂,sgn_mul,sgn_pos (by norm_num : (0:ℝ)<10),one_mul,sig])
  have t₃ := one u hp hq hx l₃ h₃ nz (by
    simp only [x,p,Prod.fst_add,Prod.smul_fst]
    rw [s₃,sgn_mul,sgn_pos (by norm_num : (0:ℝ)<14),one_mul,sig])
  have t₄ := one hp hy hz hq l₄ h₄ nz (by
    simp only [p,y,q,Prod.fst_add,Prod.smul_fst]
    rw [s₄,sgn_mul,sgn_pos (by norm_num : (0:ℝ)<576),one_mul,sig])
  apply ((t₁.add t₂).add (t₃.add t₄)).pointwise
  intro e
  simp only [slab,side_rev e hp hy,side_rev e u hp,side_rev e hq hx,side_rev e hz hq,side_rev e hp hq]
  change _ = σ * (e.tri r.1 b.1 o.1 - e.tri r.2 b.2 o.2 -
    (side e r b + side e b y + side e y z + side e z o + side e o x + side e x r))
  simp only [Test.tri,x,y,z,p,q,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  ring

end
end HexMesh.Cone.Sweep

