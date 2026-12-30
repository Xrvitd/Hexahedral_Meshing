import Cone.Sequence

/-! Split a large check into independent corners so that the kernel
can discard the reduction cache between proofs. -/
namespace HexMesh.Cone
namespace Table
def node (d : Table) (i : ℕ) (c : Corner) : Prop :=
    pos (d.v i c).w = true ∧
    0 < det3 (integer (d.oriented i (0,c.1))) (integer (d.oriented i (1,c.2.1)))
      (integer (d.oriented i (2,c.2.2))) ∧
    ∀ s : Side, if OnSide c s then zero (dot (d.w i s) (d.v i c)) = true
               else pos (dot (d.w i s) (d.v i c)) = true
instance (d : Table) (i : ℕ) (c : Corner) : Decidable (d.node i c) := by
  unfold node; infer_instance
theorem nodes {d : Table} {i : ℕ}
    (a : d.node i (false,false,false)) (b : d.node i (false,false,true))
    (c : d.node i (false,true,false)) (f : d.node i (false,true,true))
    (g : d.node i (true,false,false)) (h : d.node i (true,false,true))
    (j : d.node i (true,true,false)) (k : d.node i (true,true,true))
    (s : ∀ l, d.seam i l) : Part d i 1 := by
  intro l
  fin_cases l
  refine ⟨?_,s⟩
  rintro ⟨_|_,_|_,_|_⟩
  · exact a
  · exact b
  · exact c
  · exact f
  · exact g
  · exact h
  · exact j
  · exact k
end Table
end HexMesh.Cone
