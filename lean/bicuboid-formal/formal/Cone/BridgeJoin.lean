import Cone.BridgeMatch
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Fold

open Shell.Adaptive

structure Sight (x : ℕ → Space) (σ : ℤ) (o : Space) : Prop where
  s0 : J (x 3) (x 2) (x 0) o = σ
  s1 : J (x 3) (x 2) (x 7) o = -σ
  s2 : J (x 6) (x 5) (x 2) o = σ
  s3 : J (x 6) (x 5) (x 10) o = -σ
  s4 : J (x 4) (x 0) (x 5) o = σ
  s5 : J (x 4) (x 0) (x 8) o = -σ
  s6 : J (x 9) (x 8) (x 5) o = σ
  s7 : J (x 9) (x 8) (x 10) o = -σ
  s8 : J (x 11) (x 7) (x 10) o = -σ
  s9 : J (x 11) (x 7) (x 12) o = σ
  s10 : J (x 13) (x 12) (x 0) o = σ
  s11 : J (x 13) (x 12) (x 8) o = -σ

structure JoinData (q : Positions) (o : Space) where
  x : ℕ → Space
  start : ∀ i : Shell.Id, x i.val = q i
  f : Beam
  loc : Placed x f
  crossed : Crossed x f
  depth : J (x 3) (x 0) (x 7) (x 12) = sense q o 0
  first : Same q 0 1
  side : Same q 4 5
  last : Same q 6 7

variable {q : Positions} {o : Space}

namespace JoinData
variable (t : JoinData q o)
theorem obtain_fold (ad : Admissible q o) {v : Space}
    (s : Sight t.x (sense q o 0) v) : Nonempty (ReadyFold q o true) := by
  have nz := ad.2.1 0
  have nn := neg_ne_zero.mpr nz
  have orig (i : Face) :
      D (t.x (face i).a.val) (t.x (face i).b.val)
        (t.x (face i).c.val) (t.x (face i).d.val) := by
    rw [t.start,t.start,t.start,t.start]
    exact ad.1 i
  have pr (i j : Face) (same : Same q i j) (a : (face i).a = (face j).a)
      (b : (face i).b = (face j).b) :
      Alike (t.x (face i).a.val) (t.x (face i).b.val) (t.x (face i).c.val)
        (t.x (face i).d.val) (t.x (face j).c.val) (t.x (face j).d.val) := by
    rw [t.start,t.start,t.start,t.start,t.start,t.start]
    obtain ⟨r,⟨c,d,h⟩,⟨g,k,l⟩⟩ := same
    exact ⟨r,c,d,g,k,h,by rw [a,b];exact l⟩
  obtain ⟨f0⟩ := chart_of (x:=t.x) (a:=3) (b:=2) (c:=1) (d:=0) (orig 0) nz s.s0
  obtain ⟨f1⟩ := chart_of (x:=t.x) (a:=3) (b:=2) (c:=6) (d:=7) (orig 1) nn s.s1
  obtain ⟨f2⟩ := chart_of (x:=t.x) (a:=6) (b:=5) (c:=1) (d:=2) (orig 4) nz s.s2
  obtain ⟨f3⟩ := chart_of (x:=t.x) (a:=6) (b:=5) (c:=9) (d:=10) (orig 5) nn s.s3
  obtain ⟨f4⟩ := chart_of (x:=t.x) (a:=4) (b:=0) (c:=1) (d:=5) (orig 2) nz s.s4
  obtain ⟨f5⟩ := chart_of (x:=t.x) (a:=4) (b:=0) (c:=13) (d:=8) t.loc.left nn s.s5
  obtain ⟨f6⟩ := chart_of (x:=t.x) (a:=9) (b:=8) (c:=4) (d:=5) (orig 7) nz s.s6
  obtain ⟨f7⟩ := chart_of (x:=t.x) (a:=9) (b:=8) (c:=11) (d:=10) (orig 6) nn s.s7
  obtain ⟨f8⟩ := chart_of (x:=t.x) (a:=11) (b:=7) (c:=6) (d:=10) (orig 8) nn s.s8
  obtain ⟨f9⟩ := chart_of (x:=t.x) (a:=11) (b:=7) (c:=3) (d:=12) t.loc.right nz s.s9
  obtain ⟨f10⟩ := chart_of (x:=t.x) (a:=13) (b:=12) (c:=3) (d:=0) t.loc.top nz s.s10
  obtain ⟨f11⟩ := chart_of (x:=t.x) (a:=13) (b:=12) (c:=11) (d:=8) t.loc.base nn s.s11
  have h0 := f0.compare f1 (pr 0 1 t.first rfl rfl)
  have h2 := f2.compare f3 (pr 4 5 t.side rfl rfl)
  have h6 := f7.compare f6 (pr 6 7 t.last rfl rfl)
  let r : Rows t.x v (sense q o 0) :=
    ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,
      h0,h2,t.crossed.left t.loc f4 f5,h6.symm,t.crossed.right t.loc f8 f9⟩
  exact ⟨⟨t.x,v,t.start,r,
    t.loc.folds (board t.x v r.w) rfl (orig 3) (orig 9) t.depth,
    fun _ => t.loc.direction f10 f11⟩⟩
end JoinData

end Fold

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Fold.JoinData.obtain_fold
