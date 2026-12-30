import Cone.Bars
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


def HasBars (p : Positions) (V : H) := ∀ i, Strut (p (ui i)) (p (wi i)) V

lemma bar_test (r : HasBars p X) : TestSide p X := by
  intro f k e
  have z (i : Index) (w : f (hom (p (wi i))) = 0) : 0 ≤ f X := by
    obtain ⟨a,b,ha,_,q⟩ := r i
    rw [←q,map_sub,map_smul,map_smul,w,smul_zero,sub_zero,smul_eq_mul]
    exact mul_nonneg ha.le (k _)
  rcases e.1 with e|e
  · exact z 3 e
  · exact z 1 e

lemma bar_level (v : Vista p o Ω) (r : HasBars p X)
    (s : Support Ω o (p 3) (p 2) (p 1) (p 0) m)
    (y : 0 < m (hom (p 7))) : 0 < m X := by
  obtain ⟨f,w,t,k⟩ := separator v.swap.pic v.down 2
  obtain ⟨a,b,ha,_,eq⟩ := r 0
  have e : f (hom (p (ui 0))) < 0 := t
  have u : f (hom (p (wi 0))) = 0 := w
  apply through v.swap.pic s y 2 y (fun j => (k j).le) w _ (bar_test r).swap
  rw [←eq,map_sub,map_smul,map_smul,u,smul_zero,sub_zero,smul_eq_mul]
  exact mul_neg_of_pos_of_neg ha e

lemma bar_hits (r : HasBars p X) (i : Index) (z : m (hom (p (wi i)))=0) :
    ∃ c : ℝ, 0 < c ∧ m X = c*m (hom (p (ui i))) := by
  obtain ⟨a,b,ha,_,q⟩ := r i
  exact ⟨a,ha,by rw [←q,map_sub,map_smul,map_smul,z,smul_zero,sub_zero,smul_eq_mul]⟩

lemma bar_plane (r : HasBars p X) (v : Vista p o Ω) (i : Index)
    (s : Support Ω o (p (ai i)) (p (ai (i+1))) (p (wi (i+1))) (p (wi i)) m)
    (z : Flat p i) : m X = 0 := by
  obtain ⟨_,_,e⟩ := bar_hits r i s.d0
  rw [e,(flat_iff v.pic i s).mp z,mul_zero]

lemma bar_pos (r : HasBars p X) (v : Vista p o Ω) (i : Index)
    (s : Support Ω o (p (ai i)) (p (ai (i+1))) (p (wi (i+1))) (p (wi i)) m)
    (z : ¬Flat p i) : 0 < m X := by
  obtain ⟨_,h,e⟩ := bar_hits r i s.d0
  rw [e]
  exact mul_pos h (shine v i z s).1
end
end HexMesh.Cone.Collar.Window
