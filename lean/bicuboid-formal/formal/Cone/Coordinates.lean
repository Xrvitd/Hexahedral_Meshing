import Cone.TwoStep

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj 
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


/- All sign tests below are in the local coordinates A,B,D,O.
No size or angle estimate is assumed of this frame. -/
namespace Rate
def col (u : Rate) : H := ![u.a,u.b,u.d,u.o]
@[simp] lemma v₂ (u : Rate) : u.col 2 = u.d := rfl
@[simp] lemma v₃ (u : Rate) : u.col 3 = u.o := rfl
@[simp] lemma v₀ (u : Rate) : u.col 0 = u.a := rfl
@[simp] lemma v₁ (u : Rate) : u.col 1 = u.b := rfl
def dot (s x : Rate) := s.a*x.a+s.b*x.b+s.d*x.d+s.o*x.o

def test (x : Rate) (c : Cut) :=
  0 < x.o ∧ (c.first=false → 0 < x.a+x.d) ∧
    (c.second=false → 0 < x.a+x.b) ∧ (c.third=false → 0 < x.b)
def back (s x y : Rate) : Rate :=
  let f := 1+s.dot x
  let g := s.dot y
  ⟨f*y.a-g*x.a,f*y.b-g*x.b,f*y.d-g*x.d,f*y.o-g*x.o⟩

def join (x y : Rate) :=
  0 < x.d*y.o-x.o*y.d ∧ 0 < x.d*y.a-x.a*y.d ∧ 0 < x.d*y.b-x.b*y.d
end Rate

namespace Frame4
variable (p : Frame4)
def det := vol p.a p.b p.d p.o
def mix (u : Rate) := u.a • p.a + u.b • p.b + u.d • p.d + u.o • p.o
def basis : H →ₗ[ℝ] H where
  toFun x := x 0 • p.a + x 1 • p.b + x 2 • p.d + x 3 • p.o
  map_add' x y := by simp only [Pi.add_apply,add_smul];abel
  map_smul' t x := by simp only [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply]

def A : Rate := ⟨1,0,0,0⟩
def B : Rate := ⟨0,1,0,0⟩
def C : Rate := ⟨-1,1,1,0⟩
def D₀ : Rate := ⟨0,0,1,0⟩
def O : Rate := ⟨0,0,0,1⟩
@[simp] lemma atA : p.mix A = p.a := by simp [mix,A]
@[simp] lemma atB : p.mix B = p.b := by simp [mix,B]
@[simp] lemma atC : p.mix C = p.c := by simp [mix,C,c];abel
@[simp] lemma atD : p.mix D₀ = p.d := by simp [mix,D₀]
@[simp] lemma atO : p.mix O = p.o := by simp [mix,O]

lemma coord_volume (u v w x : Rate) :
    vol (p.mix u) (p.mix v) (p.mix w) (p.mix x) =
      (-vol u.col v.col w.col x.col)*p.det := by
  have t := vol_linear p.basis A.col B.col D₀.col O.col
  have eq : vol A.col B.col D₀.col O.col = -1 := by
    norm_num [vol,A,B,D₀,O,asRow,four,det3]
  change vol (p.mix A) (p.mix B) (p.mix D₀) (p.mix O) = _ at t
  rw [atA,atB,atD,atO,eq] at t
  change p.det = _ at t
  change vol (p.basis u.col) (p.basis v.col) (p.basis w.col) (p.basis x.col) = _
  rw [vol_linear,t];ring

lemma surfaces (x : Rate) :
    vol p.a p.b p.d (p.mix x) = x.o*p.det ∧
    vol p.c p.b p.o (p.mix x) = (x.a+x.d)*p.det ∧
    vol p.c p.d p.o (p.mix x) = -((x.a+x.b)*p.det) ∧
    vol p.a p.d p.o (p.mix x) = x.b*p.det := by
  have a := p.coord_volume A B D₀ x
  have b := p.coord_volume C B O x
  have c := p.coord_volume C D₀ O x
  have d := p.coord_volume A D₀ O x
  simp only [atA,atB,atC,atD,atO] at a b c d
  rw [a,b,c,d]
  norm_num [vol,four,det3,asRow,A,B,C,D₀,O]
  all_goals repeat' first | constructor | ring1

lemma corners (x y : Rate) :
    vol p.a p.b (p.mix x) (p.mix y) = (x.d*y.o-x.o*y.d)*p.det ∧
    vol p.b p.o (p.mix x) (p.mix y) = (x.d*y.a-x.a*y.d)*p.det ∧
    vol p.o p.a (p.mix x) (p.mix y) = (x.d*y.b-x.b*y.d)*p.det := by
  have a := p.coord_volume A B x y
  have b := p.coord_volume B O x y
  have c := p.coord_volume O A x y
  simp only [atA,atB,atO] at a b c
  rw [a,b,c]
  norm_num [vol,four,det3,asRow,A,B,O]
  all_goals repeat' first | constructor | ring1

variable {p} {k : Cut} {s x y : Rate} {L R : H} {σ : ℤ}
lemma safe_of (d : sgn p.det = σ) (l : L = p.mix x) (r : R = p.mix y) (j : x.join y) :
    p.safe L R σ := by
  obtain ⟨e,f,g⟩ := p.corners x y
  simp only [safe,l,r,e,f,g,sgn_mul,sgn_pos j.1,sgn_pos j.2.1,sgn_pos j.2.2,one_mul,d,and_self]
lemma align (d : sgn p.det = σ) (l : x.test k) :
    p.Aligned k (p.mix x) σ := by
  obtain ⟨a,b,c,h⟩ := p.surfaces x
  rw [Aligned,a,b,c,h]
  refine ⟨?_,fun u => ?_,fun u => ?_,fun u => ?_⟩
  · rw [sgn_mul,sgn_pos l.1,one_mul,d]
  · rw [sgn_mul,sgn_pos (l.2.1 u),one_mul,d]
  · rw [sgn_minus,sgn_mul,sgn_pos (l.2.2.1 u),one_mul,d]
  · rw [sgn_mul,sgn_pos (l.2.2.2 u),one_mul,d]
end Frame4

end
end HexMesh.Cone.Sweep

