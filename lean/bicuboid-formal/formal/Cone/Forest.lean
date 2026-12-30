import Cone.Coupling

/-! A short certificate for networks of positive ratios. Contract one edge
and rescale the remaining equations. A loop signals a cycle and is rejected.
The proof uses no logarithms, real equality test or numerical linear algebra. -/
namespace HexMesh.Cone.Shell.Ratios
noncomputable section

abbrev Ends := Id × Id

def redirect (e : Ends) (i : Id) := if i = e.1 then e.2 else i

def merge (e h : Ends) : Ends := (redirect e h.1, redirect e h.2)

def check : ℕ → List Ends → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | n + 1, e :: es => (e.1 != e.2) && check n (es.map (merge e))

def forest (es : List Ends) := check es.length es
lemma contract (e : Ends) (es : List Ends) :
    forest (e :: es) = ((e.1 != e.2) && forest (es.map (merge e))) := by
  simp only [forest,List.length_cons,List.length_map,check]

structure Eqn where
  edge : Ends
  gain : Scale

def Eqn.Holds (g : Eqn) (w : Id → Scale) :=
  (w g.edge.1).val = (w g.edge.2).val * g.gain.val

def Eqn.factor (e : Eqn) (i : Id) := if i = e.edge.1 then e.gain else Scale.unit

def Eqn.adjust (e h : Eqn) : Eqn :=
  ⟨merge e.edge h.edge, (h.gain.prod (e.factor h.edge.2)).ratio (e.factor h.edge.1)⟩

def Eqn.restore (e : Eqn) (w : Id → Scale) (i : Id) :=
  (w (redirect e.edge i)).prod (e.factor i)

lemma Eqn.here (e : Eqn) (w : Id → Scale) (ne : e.edge.1 ≠ e.edge.2) :
    e.Holds (e.restore w) := by
  simp [Holds,restore,redirect,Scale.prod,factor,ne.symm,Scale.unit]

lemma Eqn.there (e h : Eqn) (w : Id → Scale) (g : (e.adjust h).Holds w) :
    h.Holds (e.restore w) := by
  have pos := (e.factor h.edge.1).pos
  change (w (redirect e.edge h.edge.1)).val =
    (w (redirect e.edge h.edge.2)).val *
      (h.gain.val * (e.factor h.edge.2).val / (e.factor h.edge.1).val) at g
  simp only [Holds,restore,Scale.prod,g]
  rw [mul_assoc,div_mul_cancel₀ _ pos.ne']
  ring

theorem solve (es : List Eqn) (h : forest (es.map Eqn.edge) = true) :
    ∃ w : Id → Scale, ∀ e ∈ es, e.Holds w := by
  cases es with
  | nil => exact ⟨fun _ => Scale.unit,by simp⟩
  | cons e tail =>
    rw [List.map_cons,contract,Bool.and_eq_true,bne_iff_ne] at h
    have h' : forest ((tail.map e.adjust).map Eqn.edge) = true := by
      rw [List.map_map]; rw [List.map_map] at h
      exact h.2
    obtain ⟨w,t⟩ := solve (tail.map e.adjust) h'
    refine ⟨e.restore w,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|k
    · exact u.here w h.1
    · exact e.there u w (t _ (List.mem_map_of_mem k))
termination_by es.length
decreasing_by subst es; simp

end
end HexMesh.Cone.Shell.Ratios
