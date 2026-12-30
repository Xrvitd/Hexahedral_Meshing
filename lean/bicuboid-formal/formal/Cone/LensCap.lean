import Cone.Lens
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


lemma far_positive (h : Picture p o Ω)
    (s : Support Ω o (p 9) (p 8) (p 11) (p 10) m)
    (y : 0 < m (hom (p 5))) (i : Index) : 0 < m (hom (p (wi i))) := by
  have e : swapEnds p (wi (i+2)) = p (wi i) := by fin_cases i <;> rfl
  rw [←e]
  exact outer_positive h.swapEnds_eq.1 s y _

lemma far_side (h : Picture p o Ω) (op : TopOpen p o Ω)
    (s : Support Ω o (p 9) (p 8) (p 11) (p 10) m)
    (y : 0 < m (hom (p 5))) (i : Index) : 0 < m (hom (p (ai i))) := by
  obtain ⟨f,z,t,w⟩ := separator h op i
  exact through h s y i (far_positive h s y i) (fun j => (w j).le) z t (fun _ k _ => k _)

lemma split_id (j : Shell.Id) : 4 ≤ j ∨ ∃ i : Index, j = ai i :=
  (by decide : ∀ j : Shell.Id, 4 ≤ j ∨ ∃ i : Index, j = ai i) j

lemma Lens.bottom (h : Lens p q o n l L) (a : Picture p o Ω) (op : TopOpen p o Ω)
    (s : Support Ω o (p 9) (p 8) (p 11) (p 10) m)
    (y : 0 < m (hom (p 5))) :
    Support (range q) o (q 9) (q 8) (q 11) (q 10) (carried n L m) ∧
      0 < carried n L m (hom (q 5)) := by
  have hn := h.orig.pos h.center
  refine ⟨⟨carried_apex h.orig h.center s.pos,thrown hn (h.land 9 (by decide)) s.a0,
    thrown hn (h.land 8 (by decide)) s.b0,thrown hn (h.land 11 (by decide)) s.c0,
    thrown hn (h.land 10 (by decide)) s.d0,?_⟩,lit hn (h.land 5 (by decide)) y⟩
  rintro _ ⟨j,rfl⟩
  rcases split_id j with k|⟨i,rfl⟩
  · exact fall_nn (h.land j k) (by rw [carried_push hn];exact s.nonneg _ (a.points j))
  obtain ⟨r,t,pr,_,rep,_⟩ := h.shift i
  obtain ⟨f,z,b,w⟩ := separator a op i
  apply le_of_lt
  apply lit hn rep
  apply through a s y i (far_positive a s y i) (fun j => (w j).le) z _ (h.test i rep)
  rw [map_sub,map_smul,map_smul,z,smul_zero,sub_zero,smul_eq_mul]
  exact mul_neg_of_pos_of_neg pr b

lemma Lens.top (h : Lens p q o n l L) : TopOpen q o (range q) := by
  have hn := h.orig.pos h.center
  have cap (i : Index) : carried n L (l+n) (hom (q (ai i))) = 0 := by
    obtain ⟨_,_,_,_,rep,z⟩ := h.shift i
    exact thrown hn rep z
  have above (j) (k : 4 ≤ j) : 0 < carried n L (l+n) (hom (q j)) :=
    lit hn (h.land j k) (add_pos_of_nonneg_of_pos (h.nn j) (h.pos j k))
  refine ⟨_,⟨carried_apex h.orig h.center (show 0 < (l+n) _ from add_pos h.high h.center),
    cap 0,cap 1,cap 2,cap 3,?_⟩,above 7 (by decide)⟩
  rintro _ ⟨j,rfl⟩
  rcases split_id j with k|⟨i,rfl⟩
  · exact (above j k).le
  exact (cap i).ge

lemma Lens.carry (h : Lens p q o n l L) (k : ∀ j, 0 ≤ m (hom (p j))) (e : AtEdge p m) :
    ∀ v ∈ range q, 0 ≤ carried n L m (hom v) := by
  rintro _ ⟨j,rfl⟩
  rcases split_id j with a|⟨i,rfl⟩
  · exact fall_nn (h.land j a) (by rw [carried_push (h.orig.pos h.center)];exact k j)
  exact h.light k e i

lemma Lens.scale (h : Lens p q o n l L) (i : Index) (y : m (hom (p (wi i))) = 0) :
    ∃ c : ℝ, 0 < c ∧ carried n L m (hom (q (ai i))) = c * m (hom (p (ai i))) := by
  obtain ⟨r,t,pr,_,rep,_⟩ := h.shift i
  have e := transfer (h.orig.pos h.center) m rep
  conv at e => lhs;rw [map_sub,map_smul,map_smul,y,smul_zero,sub_zero,smul_eq_mul]
  refine ⟨_,mul_pos (inv_pos.mpr rep.1) pr,?_⟩
  rw [mul_assoc, e,inv_mul_cancel_left₀ rep.1.ne']

lemma Lens.remains (h : Lens p q o n l L) (i : Index)
    (t : m (hom (p (ai i)))=0) (y : m (hom (p (wi i)))=0) :
    carried n L m (hom (q (ai i)))=0 := by
  obtain ⟨c,_,e⟩ := h.scale i y
  rw [e,t,mul_zero]
end
end HexMesh.Cone.Collar.Window
