import Cone.Warp
namespace HexMesh.Cone.Collar
open Shell Shell.Adaptive
noncomputable section
variable {o : Space} {p t : Positions} {d : ℕ}

/-- No iteration of this kind of layer can flatten a warped waist or
change the two specified longitudinal compatibility tests. -/
theorem Stack.persistent (path : Stack o d p t) (ad : Admissible p o) (w : ¬Planar p) :
    ¬Planar t ∧ (Same t 2 3 ↔ Same p 2 3) ∧ (Same t 8 9 ↔ Same p 8 9) := by
  induction path with
  | base => exact ⟨w,Iff.rfl,Iff.rfl⟩
  | next l _ ih =>
    obtain ⟨u,v⟩ := l.invariant ad w
    obtain ⟨x,y,z⟩ := ih (l.inside ad) (l.warp ad w)
    exact ⟨x,y.trans u,z.trans v⟩

/-- Lower bound for the cost expression of the fixed five-pair template.
This does not bound other hexahedral meshes. -/
theorem Stack.limit (path : Stack o d p t) (ad : Admissible p o) (w : ¬Planar p)
    (top : ¬Same p 2 3) (bot : ¬Same p 8 9) (m : Mask) (ok : m.Allowed t) :
    m.count ≤ 3 ∧ 508+10*d ≤ 10*d+m.size := by
  obtain ⟨_,up,low⟩ := path.persistent ad w
  have b : m.b = false := Bool.eq_false_iff.mpr (fun h => top (up.mp (ok.2.1 h)))
  have e : m.e = false := Bool.eq_false_iff.mpr (fun h => bot (low.mp (ok.2.2.2.2 h)))
  have h : m.count ≤ 3 := by
    unfold Mask.count;rw [b,e]
    cases m.a <;> cases m.c <;> cases m.d <;> decide
  exact ⟨h,by have r := cost m; omega⟩

end
end HexMesh.Cone.Collar
