import Cone.Directed

namespace HexMesh.Cone.Shell.Adaptive
open Ratios HexMesh.Cone.Collar
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {p : Positions} {o : Space} {q : Face → Shape}

/-- When the top longitude is straight, the last tilt remains free. -/
def sideLast (u : Bool) := select false u
def slide (red u : Bool) :=
  [ends red 0 1 .direct, ends red 2 3 .direct, ends red 4 5 .direct,
   ends red 6 7 .reverse, ends red 8 9 (sideLast u)]

theorem slide_acyclic (red u : Bool) : forest (slide red u) = true := by
  cases red <;> cases u <;> decide +kernel

lemma slide_weights (q : Face → Shape) (red u : Bool) :
    ∃ w, (eqn q red 0 1 .direct).Holds w ∧ (eqn q red 2 3 .direct).Holds w ∧
      (eqn q red 4 5 .direct).Holds w ∧ (eqn q red 6 7 .reverse).Holds w ∧
      (eqn q red 8 9 (sideLast u)).Holds w := by
  let es := [eqn q red 0 1 .direct,eqn q red 2 3 .direct,eqn q red 4 5 .direct,
    eqn q red 6 7 .reverse,eqn q red 8 9 (sideLast u)]
  obtain ⟨w,h⟩ := solve es (slide_acyclic red u)
  simp only [es,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true] at h
  exact ⟨w,h⟩

theorem slide_mesh (l : Admissible p o) (h : Ordered p o q)
    (top : Same p 0 1) (mid : Same p 4 5)
    (a : Same p 2 3) (r : Rising p)
    (u : Bool) (v : Better q 8 9 (sideLast u) true) :
    Realizes 492 (outside p o) := by
  obtain ⟨x,r0,r1,r2,r3,r4⟩ := slide_weights q true u
  obtain ⟨w,w0,w1,w2,w3,w4⟩ := slide_weights q false u
  have a0 := flex_pair l h x w 0 1 rfl rfl (by decide) .direct
    (fun _ => top) false (by intro t;cases t) r0 w0
  have a1 := flex_pair l h x w 2 3 rfl rfl (by decide) .direct
    (fun _ => a) false (by intro t;cases t) r1 w1
  have a2 := flex_pair l h x w 4 5 rfl rfl (by decide) .direct
    (fun _ => mid) false (by intro t;cases t) r2 w2
  have a3 := flex_pair l h x w 6 7 rfl rfl (by decide) .reverse
    (by intro t;cases t) true (fun _ => rising_lt r h) r3 w3
  have a4 := flex_pair l h x w 8 9 rfl rfl (by decide) (sideLast u)
    (by cases u <;> intro t <;> cases t) true v r4 w4
  apply ((((a0.add a1).add a2).add a3).add a4).pointwise
  intro z
  refine (ring_sum (fun i => outer p o x w i z)).symm.trans ?_
  unfold outer outside
  rw [show sense p o = fun i => winding i * sense p o 0 from funext (l.2.2)]
  exact telescope (footprint p z) (patch p o x w z) _


lemma slide_cases (l : Admissible p o) (top : Same p 0 1) (mid : Same p 4 5)
    (a : Same p 2 3) (r : Rising p ∨ Same p 6 7) :
    ∃ n ≤ 492, Realizes n (outside p o) := by
  obtain ⟨q,h⟩ := l.order
  rcases r with s|s
  · rcases lt_trichotomy (q 8).b (q 9).b with lo|eq|hi
    · exact ⟨492,le_rfl,slide_mesh l h top mid a s true (fun _ => lo)⟩
    · exact ⟨399,by decide,project l ⟨true,true,true,false,true⟩
        ⟨fun _ => top,fun _ => a,fun _ => mid,by simp,fun _ => (exact_test h _ _).mpr eq⟩⟩
    · exact ⟨492,le_rfl,slide_mesh l h top mid a s false (fun _ => hi)⟩
  · exact ⟨399,by decide,project l ⟨true,true,true,true,false⟩
      ⟨fun _ => top,fun _ => a,fun _ => mid,fun _ => s,by simp⟩⟩

end
end HexMesh.Cone.Shell.Adaptive
#print axioms HexMesh.Cone.Shell.Adaptive.slide_acyclic
#print axioms HexMesh.Cone.Shell.Adaptive.slide_mesh
