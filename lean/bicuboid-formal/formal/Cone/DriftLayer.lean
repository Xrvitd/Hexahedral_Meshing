import Cone.DriftMotion
namespace HexMesh.Cone.Collar.Redraw
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep
set_option maxHeartbeats 2300000
set_option maxRecDepth 3800
variable {p : Positions} {o : Space} {Ω : Set Space}
namespace Chart.Safe
variable {f : Chart p o} {d : f.Motion} {e : ℝ} (s : Safe d e)
include s

lemma upper :
    Rise (f.a 0) (f.a 1) (f.a 2) (f.a 3)
      (f.cap e 0) (f.cap e 1) (f.cap e 2) (f.cap e 3) (f.apex e) := by
  refine ascend f.qa s.top (s.top_edge 0) (s.top_edge 1) (s.top_edge 2) (s.top_edge 3)
    (f.la _) (f.la _) (f.la _) (f.hcap _ _) (f.hcap _ _) (f.hcap _ _) ?_
    (f.center_pos s.pos s.lim).1 (f.h_a _ _) ?_
  · rw [f.lcap]; linarith [f.pl]
  · rw [f.hcenter];exact f.width_pos s.pos

lemma lower :
    Rise (f.u 0) (f.u 1) (f.u 2) (f.u 3)
      (f.panel d.z e 0) (f.panel d.z e 1) (f.panel d.z e 2) (f.panel d.z e 3) (f.apex e) := by
  refine ascend f.qu s.bottom (s.inner_edge 0) (s.inner_edge 1) (s.inner_edge 2) (s.inner_edge 3)
    (f.mu _) (f.mu _) (f.mu _) (f.lpa _ _ _) (f.lpa _ _ _) (f.lpa _ _ _) ?_
    (f.center_pos s.pos s.lim).2 (f.l_u s.lim _) ?_
  · rw [f.mpan];exact sub_pos.mpr s.lim
  · rw [f.lcenter];exact f.width_pos s.pos

lemma side (i : Index) :
    Rise (f.a i) (f.a (i+1)) (f.w (i+1)) (f.w i)
      (f.cap e i) (f.cap e (i+1)) (f.rim e (i+1)) (f.rim e i) (f.apex e) := by
  refine ascend (f.top i) (new_side i) (s.top_edge i) (upright _ _ _ s.pos)
    (s.waist_edge i).rot.flip (upright _ _ _ s.pos).rot.flip (f.na _) (f.nb _) (f.nw _)
    ?_ ?_ (f.e_first e i) (s.light.depth i) (s.light.seen i) (f.e_a e i) (s.light.center i)
  · rw [f.e_ca,f.e_first]
  · rw [f.e_ca,f.e_second]

lemma sector_step (i : Index) :
    Rise (f.w i) (f.w (i+1)) (f.u (i+1)) (f.u i)
      (f.rim e i) (f.rim e (i+1)) (f.panel d.z e (i+1)) (f.panel d.z e i) (f.apex e) := by
  refine ascend (f.base i) (s.sector i) (s.waist_edge i) (s.spoke (i+1))
    (s.inner_edge i).rot.flip (s.spoke i).rot.flip (f.mw _) (f.mw _) (f.mu _)
    (f.lri _ _) (f.lri _ _) (f.lpa _ _ _) ?_ (f.center_pos s.pos s.lim).2
    (f.l_w s.lim _) ?_
  · rw [f.mrim];exact sub_pos.mpr s.lim
  · rw [f.lcenter];exact f.width_pos s.pos

theorem layer : Layer p (f.represent d.z e) (dropH (f.apex e)) := by
  let x := f.represent d.z e
  let o' := dropH (f.apex e)
  have cap (i : Index) : Step (p (ai i)) (p (ai (i+1))) (p (wi (i+1))) (p (wi i))
      (x (ai i)) (x (ai (i+1))) (x (wi (i+1))) (x (wi i)) o' :=
    convertStep (s.side i) (f.ra i) (f.ra _) (f.rw' _) (f.rw' _)
      (s.ca i) (s.ca _) (s.ri _) (s.ri _) s.center
  have low (i : Index) : Step (p (ui i)) (p (ui (i+1))) (p (wi (i+1))) (p (wi i))
      (x (ui i)) (x (ui (i+1))) (x (wi (i+1))) (x (wi i)) o' :=
    convertStep (s.sector_step i).flip.rot (f.ru i) (f.ru _) (f.rw' _) (f.rw' _)
      (s.pa i) (s.pa _) (s.ri _) (s.ri _) s.center
  apply two_sides
  · exact ⟨convertStep s.upper (f.ra 0) (f.ra 1) (f.ra 2) (f.ra 3)
      (s.ca 0) (s.ca 1) (s.ca 2) (s.ca 3) s.center,cap 0,cap 1,cap 2,cap 3⟩
  · exact ⟨convertStep s.lower.rot.rot (f.ru 2) (f.ru 3) (f.ru 0) (f.ru 1)
      (s.pa 2) (s.pa 3) (s.pa 0) (s.pa 1) s.center,low 2,low 3,low 0,low 1⟩

#print axioms layer
end Chart.Safe
end
end HexMesh.Cone.Collar.Redraw
