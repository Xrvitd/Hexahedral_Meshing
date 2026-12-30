import Cone.Motion

/-! One ten-cell collar forces exact agreement at a cap. One projection
costs 58 cells and each remaining pair costs 167. -/
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

variable {p t : Positions} {o : Space} {Ω : Set Space}

def UpperPlan (p : Positions) (o : Space) :=
  Plan o (p 3) (p 2) (p 1) (p 0) (p 7) (p 6) (p 5) (p 4) (p 11) (p 10) (p 9) (p 8)
def LowerPlan (p : Positions) (o : Space) :=
  Plan o (p 9) (p 8) (p 11) (p 10) (p 5) (p 4) (p 7) (p 6) (p 1) (p 0) (p 3) (p 2)

lemma upperPlan (a : Upper p o Ω) (op : TopOpen p o Ω) (ad : Admissible p o) (v : ∀ j, p j ∈ Ω) :
    Nonempty (UpperPlan p o) :=
  prepare a (panels ad).2.turn2 (ad.2.1 0) op (v 3) (v 2) (v 11) (v 10) (v 9) (v 8)

lemma lowerPlan (b : Lower p o Ω) (op : BottomOpen p o Ω) (ad : Admissible p o) (v : ∀ j, p j ∈ Ω) :
    Nonempty (LowerPlan p o) :=
  prepare b (panels ad).1.turn2 (ad.2.1 6) op (v 9) (v 8) (v 1) (v 0) (v 3) (v 2)

lemma two_sides
    (a : Lifted o (p 3) (p 2) (p 1) (p 0) (p 7) (p 6) (p 5) (p 4)
       (t 3) (t 2) (t 1) (t 0) (t 7) (t 6) (t 5) (t 4))
    (b : Lifted o (p 9) (p 8) (p 11) (p 10) (p 5) (p 4) (p 7) (p 6)
       (t 9) (t 8) (t 11) (t 10) (t 5) (t 4) (t 7) (t 6)) :
    Layer p t o := by
  intro i
  fin_cases i
  · exact a.roof
  · exact a.xy
  · exact a.zw.rot.rot.flip
  · exact a.wx.rot.rot.rot
  · exact a.yz.rot.rot.rot.flip
  · exact b.wx.rot.rot.rot.flip
  · exact b.roof
  · exact b.xy
  · exact b.zw.flip
  · exact b.yz.rot

def turnTop (h : UpperPlan p o) (L : H) : Positions :=
  ![dropH (h.f.J h.s L),dropH (h.f.G h.s L),dropH (h.f.F h.s L),dropH (h.f.E h.s L),
    h.land L (p 4),h.land L (p 5),h.land L (p 6),h.land L (p 7),
    h.land L (p 8),h.land L (p 9),h.land L (p 10),h.land L (p 11)]

def turnBottom (h : LowerPlan p o) (L : H) : Positions :=
  ![h.land L (p 0),h.land L (p 1),h.land L (p 2),h.land L (p 3),
    h.land L (p 4),h.land L (p 5),h.land L (p 6),h.land L (p 7),
    dropH (h.f.F h.s L),dropH (h.f.E h.s L),dropH (h.f.J h.s L),dropH (h.f.G h.s L)]

lemma top_layer (h : UpperPlan p o) {L : H} (z : Room h.f h.s o h.l L) (ad : Admissible p o) :
    Layer p (turnTop h L) o :=
  two_sides (h.outer z) (h.other z (panels ad).2.turn2).turn2

lemma bottom_layer (h : LowerPlan p o) {L : H} (z : Room h.f h.s o h.l L) (ad : Admissible p o) :
    Layer p (turnBottom h L) o :=
  two_sides (h.other z (panels ad).1.turn2).turn2 (h.outer z)

theorem mantle (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω) (ho : o ∈ interior Ω)
    (ad : Admissible p o) : Realizes 736 (outside p o) := by
  obtain ⟨a,b⟩ := skins e k c ho ad
  have v := all_vertices e k
  rcases alternatives e k ho a b with top|bot
  · obtain ⟨h⟩ := upperPlan a top ad v
    obtain ⟨L,z⟩ := h.enough
    have layer := top_layer h z ad
    have hit : Same (turnTop h L) 0 1 := topSame (h.tune z)
    exact layer.combine ad (project (layer.inside ad) ⟨true,false,false,false,false⟩
      ⟨fun _ => hit,by simp,by simp,by simp,by simp⟩)
  · obtain ⟨h⟩ := lowerPlan b bot ad v
    obtain ⟨L,z⟩ := h.enough
    have layer := bottom_layer h z ad
    have hit : Same (turnBottom h L) 6 7 := bottomSame (h.tune z)
    exact layer.combine ad (project (layer.inside ad) ⟨false,false,false,true,false⟩
      ⟨by simp,by simp,by simp,fun _ => hit,by simp⟩)

end
end HexMesh.Cone.Collar

namespace HexMesh.Cone.Shell.Original
open Set Collar
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

lemma finish {n : ℕ} (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (v : Realizes n (outside p o)) :
    ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  obtain ⟨t,eq⟩ := v.proof
  let b := enclose (embedded e) (regular r) eq
  have mesh := mesh_of_trace (b.trace 0) k.isClosed c (interior_subset h)
  refine ⟨t.v,mesh,?_,(embedded e).no_boundary_points mesh b.full⟩
  intro i
  obtain ⟨j,s,g⟩ := b.full (order.symm i)
  exact ⟨j,s,g.trans (by rw [same_surface,order.apply_symm_apply])⟩

theorem mantle_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) :
    ∃ t : Fin 736 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) :=
  finish e k c h r (mantle (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r)))
end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.mantle_intact
