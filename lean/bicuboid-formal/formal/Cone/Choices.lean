import Cone.Forest
import Cone.Straight

namespace HexMesh.Cone.Shell.Adaptive
open Ratios
noncomputable section

/-- Direct consumes no extra block. Forward puts the tilted block on the second
face, reverse on the first. Only direct tests equality of the ab coefficients. -/
inductive Mode where
  | direct | forward | reverse

def select (go swap : Bool) : Mode :=
  if go then .direct else if swap then .reverse else .forward

structure Mask where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool

namespace Mask
variable (m : Mask)

def u := select m.a m.b
def v := select m.b m.a
def w := select m.c (m.a || m.b || m.d || m.e)
def x := select m.d false
def y := select m.e ((m.a || m.b) && !m.d)
end Mask

def ends (red : Bool) (i j : Face) : Mode → Ends
  | .forward => if red then ((face i).a,(face i).c) else ((face j).d,(face i).b)
  | .reverse => if red then ((face j).a,(face j).c) else ((face i).d,(face j).b)
  | .direct => if red then ((face j).c,(face i).c) else ((face j).d,(face i).d)

def edges (m : Mask) (red : Bool) :=
  [ends red 0 1 m.u,ends red 2 3 m.v,ends red 4 5 m.w,ends red 6 7 m.x,ends red 8 9 m.y]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem acyclic (m : Mask) (red : Bool) : forest (edges m red) = true := by
  have check : ∀ a b c d e r : Bool, forest (edges ⟨a,b,c,d,e⟩ r) = true := by decide +kernel
  exact check m.a m.b m.c m.d m.e red

variable (q : Face → Shape)

def gain (red : Bool) (i j : Face) : Mode → Scale
  | .forward => if red then redStep q i j else blueStep q i j
  | .reverse => if red then redStep q j i else blueStep q j i
  | .direct => if red then (q j).cs.ratio (q i).cs else (q j).ds.ratio (q i).ds

def eqn (red : Bool) (i j : Face) (m : Mode) : Eqn := ⟨ends red i j m,gain q red i j m⟩

def Solves (m : Mask) (red : Bool) (w : Id → Scale) :=
    (eqn q red 0 1 m.u).Holds w ∧ (eqn q red 2 3 m.v).Holds w ∧
    (eqn q red 4 5 m.w).Holds w ∧ (eqn q red 6 7 m.x).Holds w ∧ (eqn q red 8 9 m.y).Holds w

theorem weights (m : Mask) (red : Bool) : ∃ w, Solves q m red w := by
  let es := [eqn q red 0 1 m.u,eqn q red 2 3 m.v,eqn q red 4 5 m.w,
    eqn q red 6 7 m.x,eqn q red 8 9 m.y]
  obtain ⟨w,h⟩ := solve es (acyclic m red)
  simp only [es,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true] at h
  exact ⟨w,h⟩

end
end HexMesh.Cone.Shell.Adaptive
