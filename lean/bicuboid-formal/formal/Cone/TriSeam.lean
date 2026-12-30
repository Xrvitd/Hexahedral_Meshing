import Cone.TriRun

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

open Layout (tint0 tint1 tint2)
structure Stitch (r v f : Frame4) (w : Dye) (u : Args) : Prop where
  a : w.c.val • r.c = f.a
  d : w.b.val • r.b = u.k.val • f.d
  c : w.c.val • v.c = u.z.val • f.c

def start (U : H) (b : ℝ) (X : H) (t : ℝ) : Rail :=
  (X, X+(t+b*X 3) • U)

lemma transport {X Y : H} {a b : ℝ} (u : H) (eps : ℝ)
    (t s : ℝ) (eq : a • X = b • Y) (speed : a*t=b*s) :
    a • start u eps X t = b • start u eps Y s := by
  have g := congrFun eq 3
  simp only [Pi.smul_apply,smul_eq_mul] at g
  apply Prod.ext
  · exact eq
  · change a • (X+(t+eps*X 3) • u) = b • (Y+(s+eps*Y 3) • u)
    rw [smul_add,smul_add,smul_smul,smul_smul,eq]
    rw [show a*(t+eps*X 3)=b*(s+eps*Y 3) by linarith only [speed,congrArg (fun x => eps*x) g]]

def tip (U O : H) (b : ℝ) : Rail := (O,O+(b*O 3) • U)

lemma first (p : Frame4) (L : H) (s : Rate) (w : Dye) (a b : ℝ) (z : Test) :
    hole p L s skip1 w a b z = tube z
      (w.c.val • start (up L p.o a) b p.c s.c)
      (w.b.val • start (up L p.o a) b p.b s.b) (tip (up L p.o a) p.o b) := by
  simp only [hole,Frame4.holes,skip1,Bool.false_eq_true,if_true,if_false,sub_zero,
    add_zero,Frame4.move_c,excite_c]
  rfl

lemma second (p : Frame4) (L : H) (s : Rate) (w : Dye) (a b : ℝ) (z : Test) :
    hole p L s skip2 w a b z = -tube z
      (w.c.val • start (up L p.o a) b p.c s.c)
      (w.d.val • start (up L p.o a) b p.d s.d) (tip (up L p.o a) p.o b) := by
  simp only [hole,Frame4.holes,skip2,Bool.false_eq_true,if_true,if_false,zero_sub,
    add_zero,Frame4.move_c,excite_c]
  rfl

lemma third (p : Frame4) (L : H) (s : Rate) (w : Dye) (a b : ℝ) (z : Test) :
    hole p L s skip3 w a b z = tube z
      (w.a.val • start (up L p.o a) b p.a s.a)
      (w.d.val • start (up L p.o a) b p.d s.d) (tip (up L p.o a) p.o b) := by
  simp only [hole,Frame4.holes,skip3,Bool.false_eq_true,if_true,if_false,sub_zero,zero_add]
  rfl

namespace Tune
variable (p : Tune) {r v z f : Frame4} {w : Dye} {u : Args}

lemma stitchWeights (g : Fit p.toInput r v z f) (h : Stitch r v f w u) (pf : (base f).Solid) :
    w.c.val*p.i = 1 ∧ w.b.val*p.i = u.k.val*p.t ∧ w.c.val*p.i = u.z.val*p.h := by
  have x := h.a
  rw [g.linkA,smul_smul] at x
  have y := congrArg (fun q : H => p.t • q) h.d
  have t := congrArg (fun q : H => p.h • q) h.c
  dsimp only at y t
  rw [smul_comm,g.linkD,smul_smul,smul_comm p.t u.k.val,smul_smul] at y
  rw [smul_comm,g.linkC,smul_smul,smul_comm p.h u.z.val,smul_smul] at t
  have scalar {c d : ℝ} {F : H} (l : 0 < F 3) (k : c • F = d • F) : c=d := by
    exact mul_right_cancel₀ l.ne' (congrFun k 3)
  exact ⟨scalar pf.a (x.trans (one_smul ℝ f.a).symm),scalar pf.d y,scalar pf.c t⟩
end Tune

end
end HexMesh.Cone.Sweep.Trident

