/-
Arithmetic witness for the S08 input. All numbers are homogeneous integers.
The geometric slab theorem and the identification of the prescribed boundary
lie outside this finite check. Indexing matches S08/boundary.json.
-/
set_option maxHeartbeats 800000
namespace ThinSample
structure P where
  x : Int
  y : Int
  z : Int
  w : Int
  deriving Inhabited
def s : Array P := #[⟨-11490,8520,-2570,50097⟩,
  ⟨-361170,39960,-34490,1985289⟩,
  ⟨-382210,22940,-39230,2929223⟩,
  ⟨-20245,13550,-5120,196757⟩,
  ⟨5,30,-5,1⟩,
  ⟨-45,-30,5,561⟩,
  ⟨-75,-10,-5,801⟩,
  ⟨115,10,5,1⟩,
  ⟨646,-68,70,143⟩,
  ⟨6690,-12140,3710,146871⟩,
  ⟨24630,-11620,4330,155613⟩,
  ⟨5210,-220,410,481⟩]

def wall (p : P) : Int := -12482*p.x+37363*p.y+212028*p.z+1660*p.w
def bound (i : Nat) : Bool :=
  let p := s[i]!
  decide (0 < p.w) && decide (0 ≤ wall p) && decide (13*wall p ≤ 406844*p.w) &&
  ((wall p == 0) == ([3,0,4,7].contains i))

theorem slab : s.size = 12 ∧ (List.range 12).all bound = true ∧
    13*wall s[8]! = 406844*s[8]!.w := by decide +kernel

def chordNum (p q : P) : Int :=
  (p.x*q.w-q.x*p.w)^2 + (p.y*q.w-q.y*p.w)^2 + (p.z*q.w-q.z*p.w)^2

def ratioNum : Int := chordNum s[0]! s[7]! * 13^2 * (12482^2+37363^2+212028^2)
def ratioDen : Int := (s[0]!.w*s[7]!.w*406844)^2

theorem spanRatio : 0 < ratioDen ∧
    797^2*ratioDen < ratioNum ∧ ratioNum < 798^2*ratioDen ∧
    108*76^2*ratioDen < ratioNum := by decide +kernel
#print axioms slab
#print axioms spanRatio
end ThinSample
