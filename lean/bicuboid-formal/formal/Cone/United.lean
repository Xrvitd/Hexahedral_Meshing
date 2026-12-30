import Cone.LowMove

namespace HexMesh.Cone.Shell.Adaptive
open Ratios HexMesh.Cone.Collar
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {p : Positions} {o : Space} {q : Face → Shape}

theorem unite_mesh (l : Admissible p o) (h : Ordered p o q)
    (top : Same p 0 1) (mid : Same p 4 5) (g : OpenRay p o)
    (a : Advance p) (r : Rising p)
    (u : Bool) (v : Better q 8 9 (last u) true) :
    Realizes 585 (outside p o) := by
  obtain ⟨x,r0,r1,r2,r3,r4⟩ := chain_weights q true u
  obtain ⟨w,w0,w1,w2,w3,w4⟩ := chain_weights q false u
  have fused := Double.merged l h x w top mid r0 w0 r2 w2 g
  have a1 := flex_pair l h x w 2 3 rfl rfl (by decide) .reverse
    (by intro t;cases t) true (fun _ => advance_lt a h) r1 w1
  have a3 := flex_pair l h x w 6 7 rfl rfl (by decide) .reverse
    (by intro t;cases t) true (fun _ => rising_lt r h) r3 w3
  have a4 := flex_pair l h x w 8 9 rfl rfl (by decide) (last u)
    (by cases u <;> intro t <;> cases t) true v r4 w4
  apply (((fused.add a1).add a3).add a4).pointwise
  intro z
  rw [add_right_comm (outer p o x w 0 z + outer p o x w 1 z) (outer p o x w 4 z + outer p o x w 5 z)]
  refine (ring_sum (fun i => outer p o x w i z)).symm.trans ?_
  unfold outer outside
  rw [show sense p o = fun i => winding i * sense p o 0 from funext (l.2.2)]
  exact telescope (footprint p z) (patch p o x w z) _

lemma unite_cases (l : Admissible p o) (top : Same p 0 1) (mid : Same p 4 5) (g : OpenRay p o)
    (a : Advance p) (r : Rising p ∨ Same p 6 7) :
    ∃ n ≤ 585, Realizes n (outside p o) := by
  obtain ⟨q,h⟩ := l.order
  rcases r with s|s
  · rcases lt_trichotomy (q 8).b (q 9).b with lo|eq|hi
    · exact ⟨585,le_rfl,unite_mesh l h top mid g a s true (fun _ => lo)⟩
    · exact ⟨508,by decide,project l ⟨true,false,true,false,true⟩
        ⟨fun _ => top,by simp,fun _ => mid,by simp,fun _ => (exact_test h _ _).mpr eq⟩⟩
    · exact ⟨585,le_rfl,unite_mesh l h top mid g a s false (fun _ => hi)⟩
  · exact ⟨500,by decide,improve₂ l top mid s a⟩

theorem thread_mesh (l : Admissible p o) (h : Ordered p o q)
    (top : Same p 0 1) (mid : Same p 4 5) (g : OpenRay p o)
    (a : Same p 2 3) (r : Rising p)
    (u : Bool) (v : Better q 8 9 (sideLast u) true) :
    Realizes 484 (outside p o) := by
  obtain ⟨x,r0,r1,r2,r3,r4⟩ := slide_weights q true u
  obtain ⟨w,w0,w1,w2,w3,w4⟩ := slide_weights q false u
  have fused := Double.merged l h x w top mid r0 w0 r2 w2 g
  have a1 := flex_pair l h x w 2 3 rfl rfl (by decide) .direct
    (fun _ => a) false (by intro t;cases t) r1 w1
  have a3 := flex_pair l h x w 6 7 rfl rfl (by decide) .reverse
    (by intro t;cases t) true (fun _ => rising_lt r h) r3 w3
  have a4 := flex_pair l h x w 8 9 rfl rfl (by decide) (sideLast u)
    (by cases u <;> intro t <;> cases t) true v r4 w4
  apply (((fused.add a1).add a3).add a4).pointwise
  intro z
  rw [add_right_comm (outer p o x w 0 z + outer p o x w 1 z) (outer p o x w 4 z + outer p o x w 5 z)]
  refine (ring_sum (fun i => outer p o x w i z)).symm.trans ?_
  unfold outer outside
  rw [show sense p o = fun i => winding i * sense p o 0 from funext (l.2.2)]
  exact telescope (footprint p z) (patch p o x w z) _


lemma thread_cases (l : Admissible p o) (top : Same p 0 1) (mid : Same p 4 5) (g : OpenRay p o)
    (a : Same p 2 3) (r : Rising p ∨ Same p 6 7) :
    ∃ n ≤ 484, Realizes n (outside p o) := by
  obtain ⟨q,h⟩ := l.order
  rcases r with s|s
  · rcases lt_trichotomy (q 8).b (q 9).b with lo|eq|hi
    · exact ⟨484,le_rfl,thread_mesh l h top mid g a s true (fun _ => lo)⟩
    · exact ⟨399,by decide,project l ⟨true,true,true,false,true⟩
        ⟨fun _ => top,fun _ => a,fun _ => mid,by simp,fun _ => (exact_test h _ _).mpr eq⟩⟩
    · exact ⟨484,le_rfl,thread_mesh l h top mid g a s false (fun _ => hi)⟩
  · exact ⟨399,by decide,project l ⟨true,true,true,true,false⟩
      ⟨fun _ => top,fun _ => a,fun _ => mid,fun _ => s,by simp⟩⟩

end
end HexMesh.Cone.Shell.Adaptive
#print axioms HexMesh.Cone.Shell.Adaptive.unite_mesh
#print axioms HexMesh.Cone.Shell.Adaptive.thread_mesh
