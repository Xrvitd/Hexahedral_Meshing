import Cone.Radial
import Cone.Hinge

/-! Labelling of the ten faces uses matching edges first, with their red
    endpoint before their blue endpoint. Vertex numbers 0..3, 4..7, 8..11
    describe corresponding corners of the two caps and the waist in between. -/
namespace HexMesh.Cone.Shell
open Set
abbrev Id := Fin 12
abbrev Face := Fin 10
abbrev SideId := Fin 4
abbrev Positions := Id → Space

structure Quad where
  a : Id
  b : Id
  c : Id
  d : Id

def face : Face → Quad
  | 0 => ⟨3,2,1,0⟩
  | 1 => ⟨3,2,6,7⟩
  | 2 => ⟨4,0,1,5⟩
  | 3 => ⟨4,0,3,7⟩
  | 4 => ⟨6,5,1,2⟩
  | 5 => ⟨6,5,9,10⟩
  | 6 => ⟨9,8,11,10⟩
  | 7 => ⟨9,8,4,5⟩
  | 8 => ⟨11,7,6,10⟩
  | 9 => ⟨11,7,4,8⟩

def Quad.ids (q : Quad) : Set Id := {q.a,q.b,q.c,q.d}

structure Rib where
  red : Id
  blue : Id
  marked : Bool

def Quad.rib (q : Quad) : SideId → Rib
  | 0 => ⟨q.a,q.b,true⟩
  | 1 => ⟨q.c,q.b,false⟩
  | 2 => ⟨q.c,q.d,false⟩
  | 3 => ⟨q.a,q.d,false⟩

def Rib.ids (e : Rib) : Set Id := {e.red,e.blue}
noncomputable section
def surface (p : Positions) (i : Face) := convexHull ℝ (p '' (face i).ids)

lemma corners (p : Positions) (i : Face) :
    surface p i = convexHull ℝ ({p (face i).a,p (face i).b,p (face i).c,p (face i).d} : Set Space) := by
  simp only [surface,Quad.ids,image_insert_eq,image_singleton]

lemma filled (p : Positions) (i : Face) : (surface p i).Nonempty := by
  rw [corners]
  exact ⟨_,subset_convexHull ℝ _ (mem_insert _ _)⟩

structure Regular (p : Positions) (o : Space) (i : Face) : Prop where
  full : AffineIndependent ℝ
    (![p (face i).a,p (face i).b,p (face i).d,o] : Fin 4 → Space)
  diagonal : (openSegment ℝ (p (face i).a) (p (face i).c) ∩
    openSegment ℝ (p (face i).b) (p (face i).d)).Nonempty

structure Embedded (p : Positions) (Ω : Set Space) : Prop where
  skin : frontier Ω = ⋃ i, surface p i
  meet : ∀ i j, i ≠ j → surface p i ∩ surface p j =
    convexHull ℝ (p '' ((face i).ids ∩ (face j).ids))
  extreme : ∀ i j, i ≠ j → IsExtreme ℝ (surface p i) (surface p i ∩ surface p j)
  proper : ∀ i j, i ≠ j → ∃ q ∈ surface p i, q ∉ surface p j


lemma Embedded.side {p : Positions} {Ω : Set Space} (e : Embedded p Ω) (i : Face) :
    surface p i ⊆ frontier Ω := e.skin.symm ▸ subset_iUnion (surface p) i
end
end HexMesh.Cone.Shell

