import Cone.FoldChart

/-! The new shell has seven vertices of each colour. The six radial
equations form a tree in either colour if the last pair starts on VUIR.
All weights are thus positive explicit ratios. -/
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Fold

structure Rows (x : ℕ → Space) (o : Space) (σ : ℤ) where
  f0 : Chart x o σ 3 2 1 0
  f1 : Chart x o (-σ) 3 2 6 7
  f2 : Chart x o σ 6 5 1 2
  f3 : Chart x o (-σ) 6 5 9 10
  f4 : Chart x o σ 4 0 1 5
  f5 : Chart x o (-σ) 4 0 13 8
  f6 : Chart x o σ 9 8 4 5
  f7 : Chart x o (-σ) 9 8 11 10
  f8 : Chart x o (-σ) 11 7 6 10
  f9 : Chart x o σ 11 7 3 12
  f10 : Chart x o σ 13 12 3 0
  f11 : Chart x o (-σ) 13 12 11 8
  m0 : f0.b = f1.b
  m2 : f2.b = f3.b
  m4 : f4.b = f5.b
  m6 : f6.b = f7.b
  m8 : f8.b = f9.b

namespace Rows
variable {x : ℕ → Space} {o : Space} {σ : ℤ} (r : Rows x o σ)
def c0 := r.f1.cs.ratio r.f0.cs
def c2 := r.f3.cs.ratio r.f2.cs
def c4 := r.f5.cs.ratio r.f4.cs
def c6 := r.f7.cs.ratio r.f6.cs
def c8 := r.f9.cs.ratio r.f8.cs
def c10 := (r.f11.bs.ratio r.f10.bs).ratio r.f11.cs
def d0 := r.f1.ds.ratio r.f0.ds
def d2 := r.f3.ds.ratio r.f2.ds
def d4 := r.f5.ds.ratio r.f4.ds
def d6 := r.f7.ds.ratio r.f6.ds
def d8 := r.f9.ds.ratio r.f8.ds
def d10 := r.f10.ds.ratio r.f11.bs

def w : W
  | 1 => .unit
  | 6 => r.c0
  | 9 => r.c2
  | 13 => r.c4
  | 11 => r.c4.ratio r.c10
  | 4 => (r.c4.ratio r.c10).ratio r.c6
  | 3 => r.c0.prod r.c8
  | 5 => .unit
  | 8 => r.d4
  | 10 => r.d6
  | 2 => r.d6.ratio r.d2
  | 12 => r.d6.prod r.d8
  | 0 => (r.d6.prod r.d8).prod r.d10
  | 7 => ((r.d6.prod r.d8).prod r.d10).prod r.d0
  | _ => .unit

def equations : Prop :=
  ((r.w 6).val = (r.w 1).val * (r.f1.c/r.f0.c) ∧
   (r.w 7).val = (r.w 0).val * (r.f1.d/r.f0.d)) ∧
  ((r.w 9).val = (r.w 1).val * (r.f3.c/r.f2.c) ∧
   (r.w 10).val = (r.w 2).val * (r.f3.d/r.f2.d)) ∧
  ((r.w 13).val = (r.w 1).val * (r.f5.c/r.f4.c) ∧
   (r.w 8).val = (r.w 5).val * (r.f5.d/r.f4.d)) ∧
  ((r.w 11).val = (r.w 4).val * (r.f7.c/r.f6.c) ∧
   (r.w 10).val = (r.w 5).val * (r.f7.d/r.f6.d)) ∧
  ((r.w 3).val = (r.w 6).val * (r.f9.c/r.f8.c) ∧
   (r.w 12).val = (r.w 10).val * (r.f9.d/r.f8.d)) ∧
  ((r.w 13).val = (r.w 11).val * (r.f11.b/r.f10.b/r.f11.c) ∧
   (r.w 0).val = (r.w 12).val * (r.f10.d/r.f11.b))

theorem weights : r.equations := by
  have a := div_mul_cancel₀ r.c4.val r.c10.pos.ne'
  have b := div_mul_cancel₀ (r.c4.ratio r.c10).val r.c6.pos.ne'
  have c := div_mul_cancel₀ r.d6.val r.d2.pos.ne'
  simp only [equations,w,Scale.prod,Scale.ratio,Scale.unit,one_mul]
  simp only [c0,c2,c4,c6,c8,c10,d0,d2,d4,d6,d8,d10,Shape.bs,Shape.cs,Shape.ds,
    Scale.ratio] at a b c ⊢
  simp only [a,b,c,and_self]
end Rows

end Fold

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Fold.Rows.weights
