import Solid
import Mathlib.Analysis.Convex.Extreme

namespace HexMesh
noncomputable section

/-- Face in the supporting-hyperplane definition for a polytope, including
both improper faces (use a constant functional for those). -/
def Cut (S F : Set Space) : Prop :=
  ∃ a : Form, (∀ x ∈ S, 0 ≤ val a x) ∧ {x ∈ S | val a x = 0} = F

lemma Cut.extreme {S F : Set Space} (h : Cut S F) : IsExtreme ℝ S F := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨fun x hx => hx.1, ?_⟩
  rintro x hx y hy z ⟨_,hz⟩ ⟨s,t,hs,ht,he,rfl⟩
  refine ⟨hx,?_⟩
  rw [val_blend _ _ _ _ _ he] at hz
  have hn := mul_nonneg ht.le (ha y hy)
  by_contra h0
  have hp := mul_pos hs (lt_of_le_of_ne (ha x hx) (Ne.symm h0))
  exact (ne_of_gt (add_pos_of_pos_of_nonneg hp hn)) hz

variable {f : Walls} {v : Corner → Space}

lemma Frame.subface (H : Frame f v) {P : Corner → Prop} (hp : Subcube P) :
    Cut (body v) (part v P) := by
  obtain ⟨g,hn,hz⟩ := (H.face_iff P).mpr hp
  refine ⟨g,?_,H.exposed_eq P g hn hz⟩
  intro x hx
  apply nonneg_hull _ hx
  rintro _ ⟨c,rfl⟩
  exact hn c

lemma Frame.trace (H : Frame f v) {P : Corner → Prop} (hp : Subcube P) (c : Corner) :
    v c ∈ part v P ↔ P c := by
  obtain ⟨g,hn,hz⟩ := (H.face_iff P).mpr hp
  rw [← H.exposed_eq P g hn hz,Set.mem_setOf_eq,hz]
  exact and_iff_right (H.vertex c)

lemma Frame.all_faces (H : Frame f v) (F : Set Space) :
    Cut (body v) F ↔ ∃ P, Subcube P ∧ part v P = F := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    have hn := fun c => hg _ (H.vertex c)
    exact ⟨(fun c => val g (v c) = 0),H.subcube ⟨g,hn,fun _ => Iff.rfl⟩,
      (H.exposed_eq _ g hn (fun _ => Iff.rfl)).symm⟩
  · rintro ⟨P,hp,rfl⟩
    exact H.subface hp

lemma Frame.extremes (H : Frame f v) : (body v).extremePoints ℝ = Set.range v := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨c,rfl⟩
  have hc : Subcube (fun d => d = c) := by
    intro d hd
    apply testBit_ext
    intro i
    obtain ⟨w,hw,h⟩ := hd i
    subst w
    exact h.symm
  have hh := (H.subface hc).extreme
  have he : part v (fun d => d = c) = {v c} := by
    simp [part]
  rw [he] at hh
  exact hh.mem_extremePoints

lemma Frame.side_corners (H : Frame f v) (s : Side) :
    (part v (fun c => OnSide c s)).extremePoints ℝ = v '' {c | OnSide c s} := by
  have hs : Subcube (fun c => OnSide c s) :=
    H.subcube ⟨inward f s,fun c => (H.side c s).1,fun c => (H.side c s).2⟩
  rw [(H.subface hs).extreme.extremePoints_eq,H.extremes]
  ext x
  constructor
  · rintro ⟨hx,⟨c,rfl⟩⟩
    exact ⟨c,(H.trace hs c).mp hx,rfl⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨(H.trace hs c).mpr hc,Set.mem_range_self _⟩

end
end HexMesh
