import Cone.Check
namespace HexMesh.Cone
def Part (d : Table) (start len : ℕ) : Prop :=
  ∀ j : Fin len, d.ok (start+j.val)
instance (d : Table) (start len : ℕ) : Decidable (Part d start len) := by unfold Part; infer_instance
theorem join {d : Table} {a b c : ℕ} (left : Part d a b) (right : Part d (a+b) c) :
    Part d a (b+c) := by
  intro j
  by_cases h : j.val < b
  · exact left ⟨j.val,h⟩
  · have r := right ⟨j.val-b,by omega⟩
    change d.ok (a+b+(j.val-b)) at r
    rwa [show a+b+(j.val-b)=a+j.val by omega] at r
theorem finish {d : Table} (h : Part d 0 d.n) (r : ∀ k : Fin d.b, d.exposed k.val) : d.Valid :=
  ⟨fun i => by simpa only [zero_add] using h i,r⟩
end HexMesh.Cone
