import Cone.Triple
namespace HexMesh.Cone.Collar
noncomputable section
open Shell Shell.Adaptive
set_option maxHeartbeats 1400000

variable {p : Positions} {o : Space} {f : Roof}
lemma coefficient {i : Face} {A B C D : H}
    (a : Rep A (p (face i).a)) (b : Rep B (p (face i).b))
    (c : Rep C (p (face i).c)) (d : Rep D (p (face i).d))
    {α β γ δ : ℝ} (ha : 0 < α) (eq : α • A + γ • C = β • B + δ • D) :
    Ratio p i ((α*A 3)⁻¹*(β*B 3)) := by
  rw [a.eq,b.eq,c.eq,d.eq,smul_smul,smul_smul,smul_smul,smul_smul] at eq
  have q := congrArg (fun x : H => (α*A 3)⁻¹ • x) eq
  refine ⟨(α*A 3)⁻¹*(γ*C 3),(α*A 3)⁻¹*(δ*D 3),?_⟩
  simpa only [smul_add,smul_smul,inv_mul_cancel₀ (mul_pos ha a.1).ne',one_smul] using q

lemma agreeCoeff {i j : Face} {A B C D E F : H}
    (ad : Admissible p o) (s : Same p i j)
    (a : Rep A (p (face i).a)) (b : Rep B (p (face i).b))
    (c : Rep C (p (face i).c)) (d : Rep D (p (face i).d))
    (a' : Rep A (p (face j).a)) (b' : Rep B (p (face j).b))
    (e : Rep E (p (face j).c)) (f : Rep F (p (face j).d))
    {α β γ δ r t u v : ℝ} (ha : 0 < α) (hr : 0 < r)
    (z : α • A + γ • C = β • B + δ • D) (w : r • A + u • E = t • B + v • F) :
    α*t=β*r := by
  obtain ⟨q,hq⟩ := ad.order
  have e1 := (checked hq i _).mp (coefficient a b c d ha z)
  have e2 := (checked hq j _).mp (coefficient a' b' e f hr w)
  have y := e1.trans (((exact_test hq i j).mp s).trans e2.symm)
  have pa := a.1
  have pb := b.1
  field_simp at y
  linarith

lemma top_zero (t : Matches f (p 3) (p 2) (p 1) (p 0) (p 7) (p 6) (p 5) (p 4))
    (ad : Admissible p o) (s : Same p 2 3) : f.k = 0 := by
  have a := sub_eq_sub_iff_add_eq_add.mp f.zw
  have b := sub_eq_sub_iff_add_eq_add.mp f.wx
  rw [add_comm] at a
  rw [add_comm _ f.W] at b
  have y := agreeCoeff ad s t.w' t.d' t.c' t.z' t.w' t.d' t.a' t.x'
    zero_lt_one zero_lt_one (γ:=f.c) (δ:=1) (β:=f.d) (t:=f.d-f.k) (u:=f.a-f.k) (v:=1)
    (by rw [one_smul,one_smul];exact a)
    (by rw [one_smul,one_smul];exact b.symm)
  linarith

lemma bottom_zero (t : Matches f (p 9) (p 8) (p 11) (p 10) (p 5) (p 4) (p 7) (p 6))
    (ad : Admissible p o) (s : Same p 8 9) : f.k = 0 := by
  have a := sub_eq_sub_iff_add_eq_add.mp f.zw
  have b := sub_eq_sub_iff_add_eq_add.mp f.yz
  rw [add_comm _ f.Z] at a
  rw [add_comm _ f.Z] at b
  have y := agreeCoeff ad s t.c' t.z' t.w' t.d' t.c' t.z' t.y' t.b'
    f.hc f.ic (γ:=1) (δ:=f.d) (β:=1) (t:=1) (u:=1) (v:=f.b-f.k)
    (by rw [one_smul,one_smul];exact a)
    (by rw [one_smul,one_smul];exact b.symm)
  linarith
end
end HexMesh.Cone.Collar
