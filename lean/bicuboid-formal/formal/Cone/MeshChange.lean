import Cone.Change
namespace HexMesh.Cone
noncomputable section
open Set

namespace Proj
variable (L : Chart) {v : Corner → Space}
lemma psub (v : Corner → Space) (P : Corner → Prop) : part v P ⊆ body v := by
  apply convexHull_mono
  rintro _ ⟨c,_,rfl⟩
  exact mem_range_self c

lemma vsub (v : Corner → Space) (c : Corner) : v c ∈ body v :=
  subset_convexHull ℝ _ (mem_range_self c)

lemma part_eq (hs : body v ⊆ good L) (P : Corner → Prop) :
    part (fun c => act L (v c)) P = act L '' part v P := by
  unfold part
  rw [image_hull L (show v '' {c | P c} ⊆ good L by
    rintro _ ⟨c,_,rfl⟩
    exact hs (vsub _ _)),image_image]

lemma body_eq (hs : body v ⊆ good L) :
    body (fun c => act L (v c)) = act L '' body v := by
  unfold body
  rw [image_hull L (show range v ⊆ good L by
    rintro _ ⟨c,rfl⟩
    exact hs (vsub _ _))]
  congr 1
  ext x
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨_,mem_range_self c,rfl⟩
  · rintro ⟨_,⟨c,rfl⟩,rfl⟩
    exact ⟨c,rfl⟩

lemma faces_eq (hs : body v ⊆ good L)
    (hv : ∀ F, Cut (body v) F ↔ ∃ P, Subcube P ∧ part v P = F)
    (F : Set Space) : Cut (body (fun c => act L (v c))) F ↔
      ∃ P, Subcube P ∧ part (fun c => act L (v c)) P = F := by
  rw [body_eq L hs]
  constructor
  · intro h
    have hp := pushCut L.symm (safe L hs) h
    rw [undo L hs] at hp
    obtain ⟨P,hP,e⟩ := (hv _).mp hp
    refine ⟨P,hP,?_⟩
    rw [part_eq L hs,e]
    exact undo L.symm (h.extreme.1.trans (safe L hs))
  · rintro ⟨P,hP,rfl⟩
    rw [part_eq L hs]
    exact pushCut L hs ((hv _).mpr ⟨P,hP,rfl⟩)
end Proj

lemma Mesh.contained {I : Type} {v : I → Corner → Space} {K : Set Space} (h : Mesh v K)
    (i : I) : body (v i) ⊆ K := by
  rw [h.cover]
  exact subset_iUnion (fun j => body (v j)) i

open Proj in
theorem Mesh.transport {I : Type} {v : I → Corner → Space} {K : Set Space} (h : Mesh v K)
    (L : Chart) (hk : K ⊆ good L) :
    Mesh (fun i c => act L (v i c)) (act L '' K) := by
  have hs (i : I) := (h.contained i).trans hk
  have hv (i : I) (c : Corner) := hs i (vsub _ c)
  refine ⟨?_,?_,?_,?_,fun i => faces_eq L (hs i) (h.faces i),?_,?_,?_⟩
  · rw [h.cover,image_iUnion]
    exact congrArg iUnion (funext fun i => (body_eq L (hs i)).symm)
  · intro i
    rw [body_eq L (hs i),int_eq L (hs i)]
    exact (h.solid i).image _
  · intro i a b eq
    exact h.corners i (inj L (hv i a) (hv i b) eq)
  · intro i
    refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
    rintro _ ⟨c,rfl⟩
    have hp : Subcube (fun d => d = c) := by
      intro d hd
      apply testBit_ext
      intro j
      obtain ⟨w,hw,he⟩ := hd j
      exact he.symm.trans (congrArg (fun d => testBit d j) hw)
    have e := ((faces_eq L (hs i) (h.faces i) _).mpr ⟨_,hp,rfl⟩).extreme
    simp only [part, Set.setOf_eq_eq_singleton, image_singleton,convexHull_singleton] at e
    exact e.mem_extremePoints
  · intro i P hP c
    rw [part_eq L (hs i)]
    constructor
    · rintro ⟨x,hx,e⟩
      have eq := inj L (hs i (psub _ _ hx)) (hv i c) e
      exact (h.trace i P hP c).mp (eq ▸ hx)
    · exact fun hc => ⟨_,(h.trace i P hP c).mpr hc,rfl⟩
  · intro i j ne
    rw [body_eq L (hs i),body_eq L (hs j),int_eq L (hs i),int_eq L (hs j)]
    rw [disjoint_iff_inter_eq_empty,← (inj L).image_inter (interior_subset.trans (hs i))
      (interior_subset.trans (hs j)),disjoint_iff_inter_eq_empty.mp (h.separate i j ne),image_empty]
  · intro i j
    rw [body_eq L (hs i),body_eq L (hs j),←(inj L).image_inter (hs i) (hs j)]
    exact pushCut L (hs i) (h.contact i j)

end
end HexMesh.Cone
