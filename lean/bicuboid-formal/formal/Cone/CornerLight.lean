import Cone.HingeRay
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


lemma sum_upper (a : Vista p o Ω) (i : Index) (u : ¬Flat p i) (v : ¬Flat p (i+3))
    (j : Index) (s : Support Ω o (p (ai j)) (p (ai (j+1))) (p (wi (j+1))) (p (wi j)) m) :
    0 < m (hom (p (ui i)) + hom (p (ai i))) := by
  rw [map_add]
  by_cases x : i = j
  · subst j
    exact add_pos_of_pos_of_nonneg (shine a i u s).1 (s.nonneg _ (a.pic.points _))
  by_cases y : i=j+1
  · have z : i+3=j := by rw [y];exact (by decide : ∀ j : Index, j+1+3=j) j
    rw [z] at v
    rw [y]
    exact add_pos_of_pos_of_nonneg (shine a j v s).2 (s.nonneg _ (a.pic.points _))
  exact add_pos_of_nonneg_of_pos (s.nonneg _ (a.pic.points _)) (bright_wall a.pic a.up j s i x y)

lemma sum_light (a : Vista p o Ω) (x : ¬Flat p 0) (y : ¬Flat p 1)
    (i : Face) (s : Support Ω o (p (face i).a) (p (face i).b) (p (face i).c) (p (face i).d) m) :
    0 < m (hom (p 10) + hom (p 2)) := by
  have g (j : Index) := sum_upper (m:=m) a 1 y x j
  have k (j : Index) := sum_upper (m:=m) a.swap 3 (fun t => y ((flat_swap p 1).mp t))
    (fun t => x ((flat_swap p 0).mp t)) j
  fin_cases i
  · obtain ⟨_,r,w⟩ := a.up
    have t : 0 < m (hom (p 7)) := by
      apply open_of_volume (a.pic.good.2.1 0) s (a.pic.points _)
      exact nzJ (by intro g; exact a.pic.good.2.1 0 ((nearer r (a.pic.good.2.1 0) w).symm.trans g))
    rw [map_add]
    exact add_pos_of_pos_of_nonneg (far_side a.swap.pic a.down s t 3) (s.nonneg _ (a.pic.points _))
  · exact g 0 s
  · exact g 2 ⟨s.pos,s.c0,s.b0,s.a0,s.d0,s.nonneg⟩
  · exact g 3 ⟨s.pos,s.b0,s.c0,s.d0,s.a0,s.nonneg⟩
  · exact g 1 ⟨s.pos,s.d0,s.c0,s.b0,s.a0,s.nonneg⟩
  · rw [add_comm]
    exact k 3 ⟨s.pos,s.d0,s.c0,s.b0,s.a0,s.nonneg⟩
  · obtain ⟨_,r,w⟩ := a.down
    have t : 0 < m (hom (p 5)) := by
      apply open_of_volume (a.pic.good.2.1 6) s (a.pic.points _)
      exact nzJ (by intro g; exact a.pic.good.2.1 6 ((nearer r (a.pic.good.2.1 6) w).symm.trans g))
    rw [map_add]
    exact add_pos_of_nonneg_of_pos (s.nonneg _ (a.pic.points _)) (far_side a.pic a.up s t 1)
  · rw [add_comm]
    exact k 0 s
  · rw [add_comm]
    exact k 2 ⟨s.pos,s.a0,s.d0,s.c0,s.b0,s.nonneg⟩
  · rw [add_comm]
    exact k 1 ⟨s.pos,s.d0,s.a0,s.b0,s.c0,s.nonneg⟩
end
end HexMesh.Cone.Collar.Window
