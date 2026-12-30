import Cone.Ready

/-! Addition of a ten-cell shell. The side quadrilaterals of the ten cells
cancel in the original directed surface sum. -/
namespace HexMesh.Cone.Collar
noncomputable section
open Shell Shell.Adaptive Proj
set_option maxHeartbeats 1200000

def Layer (p t : Positions) (o : Space) :=
  ∀ i, Rise (hom (p (face i).a)) (hom (p (face i).b)) (hom (p (face i).c)) (hom (p (face i).d))
    (hom (t (face i).a)) (hom (t (face i).b)) (hom (t (face i).c)) (hom (t (face i).d)) (hom o)

namespace Layer
variable {p t : Positions} {o : Space}

lemma sense_eq (l : Layer p t o) (i : Face) : sense t o i = sense p o i := (l i).turn
lemma inside (l : Layer p t o) (a : Admissible p o) : Admissible t o := by
  refine ⟨fun i => (l i).high,fun i => ?_,fun i => ?_⟩
  · rw [l.sense_eq]; exact a.2.1 i
  · rw [l.sense_eq,l.sense_eq,a.2.2 i]

def strip (p t : Positions) (z : Test) (r b : Id) :=
  z.quad (p r) (p b) (t b) (t r)

def around (p t : Positions) (z : Test) (i : Face) :=
  let f := face i
  strip p t z f.a f.b - strip p t z f.c f.b + strip p t z f.c f.d - strip p t z f.a f.d

def piece (p t : Positions) (o : Space) (i : Face) (z : Test) :=
  sense p o i * (footprint p z i - footprint t z i - around p t z i)

lemma one (l : Layer p t o) (a : Admissible p o) (i : Face) : Realizes 1 (piece p t o i) := by
  have r := l i
  have bc : D (p (face i).b) (p (face i).c) (t (face i).c) (t (face i).b) := r.bc
  have da : D (p (face i).d) (p (face i).a) (t (face i).a) (t (face i).d) := r.da
  have he : J (p (face i).a) (p (face i).b) (p (face i).d) (t (face i).a) = sense p o i := r.depth
  apply (wrap r.low r.high r.ab r.bc r.cd r.da (he.symm ▸ a.2.1 i)).pointwise
  intro z
  simp only [he,piece,walls,footprint,around,strip,bc.revQ z,da.revQ z]
  ring

theorem realizes (l : Layer p t o) (a : Admissible p o) :
    Realizes 10 (fun z => outside p o z - outside t o z) := by
  have h := l.one a
  apply (((((h 0).add (h 1)).add ((h 2).add (h 3))).add ((h 4).add (h 5))).add
      ((h 6).add (h 7)) |>.add ((h 8).add (h 9))).pointwise
  intro z
  refine (ring_sum (fun i => piece p t o i z)).symm.trans ?_
  have eq : ∑ i, winding i * sense p o 0 * around p t z i = 0 := by
    rw [ring_sum]; simp only [around,face,winding]; ring
  unfold piece outside
  rw [show sense t o = sense p o from funext l.sense_eq,
    show sense p o = fun i => winding i * sense p o 0 from funext a.2.2]
  simp only [
    mul_sub,Finset.sum_sub_distrib]
  rw [eq,sub_zero]

theorem combine {n : ℕ} (l : Layer p t o) (a : Admissible p o)
    (h : Realizes n (outside t o)) : Realizes (10+n) (outside p o) := by
  apply ((l.realizes a).add h).pointwise
  intro z; ring
end Layer
end
end HexMesh.Cone.Collar
