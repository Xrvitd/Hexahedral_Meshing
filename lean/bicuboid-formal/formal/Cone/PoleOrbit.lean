import Cone.FoldRing
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Orbit

/-- P ↦ a P + b preserves homogeneous representatives whose last entry is one. -/
structure Move where
  a : ℝ
  b : H
  last : a + b 3 = 1

namespace Move
def eval (f : Move) (x : H) := f.a • x + f.b

def after (f g : Move) : Move :=
  ⟨f.a*g.a,f.a • g.b + f.b,by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [f.last,congrArg (f.a * ·) g.last]⟩

lemma act (f g : Move) (p : H) :
    (f.after g).eval p = f.eval (g.eval p) := by
  simp only [eval,after,smul_smul,smul_add,add_assoc]

lemma carries {p : H} (f : Move) (hp : p 3=1) : f.eval p 3 = 1 := by
  simpa only [eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hp,mul_one] using f.last

def root (f : Move) := (1-f.a)⁻¹ • f.b

theorem close (f : Move) (ne : f.a ≠ 1) :
    f.root 3 = 1 ∧ f.eval f.root = f.root ∧ ∀ y, f.eval y = y → y = f.root := by
  have h := sub_ne_zero.mpr (Ne.symm ne)
  have m : (1-f.a) • f.root = f.b := by
    rw [root,smul_smul,mul_inv_cancel₀ h,one_smul]
  refine ⟨?_,?_,?_⟩
  · rw [root,Pi.smul_apply,smul_eq_mul,show f.b 3 = 1-f.a by linarith only [f.last],
        inv_mul_cancel₀ h]
  · rw [sub_smul,one_smul] at m
    rw [eval,←m]
    abel
  intro y e
  have t : (1-f.a) • y = f.b := by
    rw [sub_smul,one_smul]
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact e.symm)
  rw [root,←t,smul_smul,inv_mul_cancel₀ h,one_smul]
end Move

/-- The direction equation on a sweep is R - L = δ. The pole R may
use its own scale on this sweep, even if its neighbor stores R/(1+δ₃). -/
structure Hop where
  δ : H
  pos : 0 < 1+δ 3

namespace Hop
def scale (h : Hop) := 1+h.δ 3
def forward (h : Hop) : Move :=
  ⟨h.scale⁻¹,h.scale⁻¹ • h.δ,by
    rw [Pi.smul_apply,smul_eq_mul,←mul_one_add]
    exact inv_mul_cancel₀ h.pos.ne'⟩
def reverse (h : Hop) : Move :=
  ⟨h.scale,-h.δ,by simp [scale]⟩

lemma go (h : Hop) (p : H) : h.scale • h.forward.eval p - p = h.δ := by
  simp only [Move.eval,forward,smul_add,smul_smul,mul_inv_cancel₀
    (show h.scale ≠ 0 from h.pos.ne'),one_smul,add_sub_cancel_left]

lemma back (h : Hop) (p : H) : h.scale • p - h.reverse.eval p = h.δ := by
  simp only [Move.eval,reverse];abel

lemma same (h : Hop) (p q : H) (r : ℝ) :
    p + (r/h.scale) • (h.scale • q) = p + r • q := by
  rw [smul_smul,div_mul_cancel₀ r (show h.scale ≠ 0 from h.pos.ne')]

/-- Sweeps 2, 8, 20 run forward and sweep 4 is traversed backwards. -/
theorem ring (a b c d : Hop)
    (n : (d.reverse.after (c.forward.after (b.forward.after a.forward))).a ≠ 1) :
    ∃ x y z w : H, x 3=1 ∧ y 3=1 ∧ z 3=1 ∧ w 3=1 ∧
      a.scale • y-x = a.δ ∧ b.scale • z-y = b.δ ∧
      c.scale • w-z = c.δ ∧ d.scale • w-x = d.δ := by
  let f := d.reverse.after (c.forward.after (b.forward.after a.forward))
  obtain ⟨h,t,_⟩ := Move.close f n
  let y := a.forward.eval f.root
  let z := b.forward.eval y
  let w := c.forward.eval z
  have hy := a.forward.carries h
  have hz := b.forward.carries hy
  have hw := c.forward.carries hz
  refine ⟨f.root,y,z,w,h,hy,hz,hw,a.go _,b.go _,c.go _,?_⟩
  have e : d.reverse.eval w = f.root := by
    conv_rhs => rw [← t]
    change d.reverse.eval w =
      (d.reverse.after (c.forward.after (b.forward.after a.forward))).eval f.root
    rw [Move.act,Move.act,Move.act]
  rw [←e]
  exact d.back w
end Hop
end Orbit

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Orbit.Hop.ring
