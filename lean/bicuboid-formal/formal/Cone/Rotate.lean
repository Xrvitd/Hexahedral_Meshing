import Cone.Charting
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell
set_option maxHeartbeats 2800000
set_option maxRecDepth 2500
variable {p : Positions} {o : Space} {Ω : Set Space}

def quarter (p : Positions) : Positions := ![p 3,p 0,p 1,p 2,p 7,p 4,p 5,p 6,p 11,p 8,p 9,p 10]
lemma Picture.quarter_eq (h : Picture p o Ω) : Picture (quarter p) o Ω ∧ outside (quarter p) o = outside p o := by
  let f : Face → Face := ![0,4,3,1,2,7,6,9,5,8]
  refine Picture.move (j:=f) (h.good.2.1 0) ?_ ?_ ?_
  · intro i; fin_cases i
    · exact h.points 3
    · exact h.points 0
    · exact h.points 1
    · exact h.points 2
    · exact h.points 7
    · exact h.points 4
    · exact h.points 5
    · exact h.points 6
    · exact h.points 11
    · exact h.points 8
    · exact h.points 9
    · exact h.points 10
  · intro x; rw [ring_sum,ring_sum]; change (x 0 + x 4) + (x 3 + x 1) + (x 2 + x 7) + (x 6 + x 9) + (x 5 + x 8) = _; ring
  intro i; fin_cases i
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 0).rot
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 4).rot.rot.rot.flip
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 3).rot.rot.rot.flip
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 1).rot.rot.rot
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 2).rot.rot.rot
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 7).rot.rot.rot.flip
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 6).rot
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 9).rot.rot.rot
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 5).rot.rot.rot
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 8).rot.rot.rot.flip

def swapEnds (p : Positions) : Positions := ![p 10,p 11,p 8,p 9,p 6,p 7,p 4,p 5,p 2,p 3,p 0,p 1]
lemma Picture.swapEnds_eq (h : Picture p o Ω) : Picture (swapEnds p) o Ω ∧ outside (swapEnds p) o = outside p o := by
  let f : Face → Face := ![6,7,8,5,9,3,0,1,2,4]
  refine Picture.move (j:=f) (neg_ne_zero.mpr (h.good.2.1 0)) ?_ ?_ ?_
  · intro i; fin_cases i
    · exact h.points 10
    · exact h.points 11
    · exact h.points 8
    · exact h.points 9
    · exact h.points 6
    · exact h.points 7
    · exact h.points 4
    · exact h.points 5
    · exact h.points 2
    · exact h.points 3
    · exact h.points 0
    · exact h.points 1
  · intro x; rw [ring_sum,ring_sum]; change (x 6 + x 7) + (x 8 + x 5) + (x 9 + x 3) + (x 0 + x 1) + (x 2 + x 4) = _; ring
  intro i; fin_cases i
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 6)
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 7)
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 8).rot.rot
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 5).flip
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 9).rot.rot.flip
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 3).flip
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 0)
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 1)
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 2).rot.rot
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 4).rot.rot.flip

end
end HexMesh.Cone.Collar
