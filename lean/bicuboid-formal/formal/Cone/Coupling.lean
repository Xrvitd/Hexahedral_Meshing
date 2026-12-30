import Cone.Shell
import Cone.Around

/-! The two systems each have five edges on six vertices. Each list
below propagates positive weights from its root (red 1 and blue 0).
All diagonal coefficients may vary independently. -/
namespace HexMesh.Cone
noncomputable section
def Shape.bs (p : Shape) : Scale := ⟨p.b,p.hb⟩
def Shape.cs (p : Shape) : Scale := ⟨p.c,p.hc⟩
def Shape.ds (p : Shape) : Scale := ⟨p.d,p.hd⟩
end
end HexMesh.Cone
namespace HexMesh.Cone.Shell
noncomputable section
variable (q : Face → Shape)

def redStep (i j : Face) := ((q i).bs.ratio (q j).bs).ratio (q i).cs
def blueStep (i j : Face) := (q j).ds.ratio (q i).bs

def red : Id → Scale
  | 3 => redStep q 0 1
  | 4 => redStep q 2 3
  | 6 => redStep q 4 5
  | 11 => (redStep q 4 5).prod (redStep q 8 9)
  | 9 => ((redStep q 4 5).prod (redStep q 8 9)).prod (redStep q 6 7)
  | _ => .unit

def blue : Id → Scale
  | 7 => blueStep q 2 3
  | 2 => (blueStep q 2 3).ratio (blueStep q 0 1)
  | 8 => (blueStep q 2 3).prod (blueStep q 8 9)
  | 5 => ((blueStep q 2 3).prod (blueStep q 8 9)).prod (blueStep q 6 7)
  | 10 => (((blueStep q 2 3).prod (blueStep q 8 9)).prod
              (blueStep q 6 7)).prod (blueStep q 4 5)
  | _ => .unit

def Aligned (i j : Face) :=
  (red q (face i).a).val = (red q (face i).c).val * (redStep q i j).val ∧
  (blue q (face j).d).val = (blue q (face i).b).val * (blueStep q i j).val

theorem tree_solvable :
    Aligned q 0 1 ∧ Aligned q 2 3 ∧ Aligned q 4 5 ∧ Aligned q 6 7 ∧ Aligned q 8 9 := by
  have h := (blueStep q 0 1).pos
  simp [Aligned,face,red,blue,Scale.unit,Scale.ratio,Scale.prod,div_mul_cancel₀ _ h.ne']

end
end HexMesh.Cone.Shell
#print axioms HexMesh.Cone.Shell.tree_solvable
