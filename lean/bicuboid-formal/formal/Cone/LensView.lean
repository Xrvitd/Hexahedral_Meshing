import Cone.LensCap
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


lemma Lens.up (h : Lens p q o n l L) (k : Picture p o Ω) (i : Index)
    (s : Support Ω o (p (ai i)) (p (ai (i+1))) (p (wi (i+1))) (p (wi i)) m) :
    Support (range q) o (q (ai i)) (q (ai (i+1))) (q (wi (i+1))) (q (wi i)) (carried n L m) :=
  ⟨carried_apex h.orig h.center s.pos,h.remains i s.a0 s.d0,h.remains (i+1) s.b0 s.c0,
    thrown (h.orig.pos h.center) (h.land _ (wi_ge _)) s.c0,
    thrown (h.orig.pos h.center) (h.land _ (wi_ge _)) s.d0,
    h.carry (fun j => s.nonneg _ (k.points j)) (onEdge (i:=i) s.d0 s.c0)⟩

lemma ui_ge (i : Index) : (4 : Shell.Id) ≤ ui i := by fin_cases i <;> decide

lemma Lens.down (h : Lens p q o n l L) (k : Picture p o Ω) (i : Index)
    (s : Support Ω o (p (wi i)) (p (wi (i+1))) (p (ui (i+1))) (p (ui i)) m) :
    Support (range q) o (q (wi i)) (q (wi (i+1))) (q (ui (i+1))) (q (ui i)) (carried n L m) :=
  ⟨carried_apex h.orig h.center s.pos,
    thrown (h.orig.pos h.center) (h.land _ (wi_ge _)) s.a0,
    thrown (h.orig.pos h.center) (h.land _ (wi_ge _)) s.b0,
    thrown (h.orig.pos h.center) (h.land _ (ui_ge _)) s.c0,
    thrown (h.orig.pos h.center) (h.land _ (ui_ge _)) s.d0,
    h.carry (fun j => s.nonneg _ (k.points j)) (onEdge (i:=i) s.a0 s.b0)⟩

lemma low_s (k : Picture p o Ω) (i : Index) :
    ∃ m, Support Ω o (p (wi i)) (p (wi (i+1))) (p (ui (i+1))) (p (ui i)) m := by
  fin_cases i
  · exact (k.tile 8).rot.support
  · exact (k.tile 5).support
  · exact (k.tile 7).flip.rot.support
  · exact (k.tile 9).flip.rot.rot.support

structure Vista (p : Positions) (o : Space) (Ω : Set Space) : Prop where
  pic : Picture p o Ω
  up : TopOpen p o Ω
  down : BottomOpen p o Ω

lemma Vista.swap (a : Vista p o Ω) : Vista (swapEnds p) o Ω :=
  ⟨a.pic.swapEnds_eq.1,a.down,a.up⟩

lemma Lens.view (h : Lens p q o n l L) (a : Vista p o Ω) : Vista q o (range q) := by
  obtain ⟨_,s,y⟩ := a.down
  obtain ⟨b,v⟩ := h.bottom a.pic a.up s y
  refine ⟨⟨h.good,fun j => mem_range_self j,?_⟩,h.top,_,b,v⟩
  choose f l using fun i => (upper_wall a.pic i).2
  choose g m using low_s a.pic
  have u (i) := h.up a.pic i (l i)
  have d (i) := h.down a.pic i (m i)
  intro i
  fin_cases i
  · obtain ⟨_,c,_⟩ := h.top
    exact ⟨_,c⟩
  · exact ⟨_,u 0⟩
  · have t := u 2
    exact ⟨_,t.pos,t.c0,t.b0,t.a0,t.d0,t.nonneg⟩
  · have t := u 3
    exact ⟨_,t.pos,t.d0,t.a0,t.b0,t.c0,t.nonneg⟩
  · have t := u 1
    exact ⟨_,t.pos,t.d0,t.c0,t.b0,t.a0,t.nonneg⟩
  · exact ⟨_,d 1⟩
  · exact ⟨_,b⟩
  · have t := d 2
    exact ⟨_,t.pos,t.d0,t.c0,t.b0,t.a0,t.nonneg⟩
  · have t := d 0
    exact ⟨_,t.pos,t.d0,t.a0,t.b0,t.c0,t.nonneg⟩
  · have t := d 3
    exact ⟨_,t.pos,t.c0,t.b0,t.a0,t.d0,t.nonneg⟩
end
end HexMesh.Cone.Collar.Window
