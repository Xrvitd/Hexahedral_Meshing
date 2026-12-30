import Cone.Guides
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


def Bright (p : Positions) (o : Space) (Ω : Set Space) (f : Face → FormH) :=
  ∀ i, Support Ω o (p (face i).a) (p (face i).b) (p (face i).c) (p (face i).d) (f i)

lemma pick_step (a : Vista p o Ω) (g : Guides p n l m) (can : CanAim p)
    {f : Face → FormH} (k : Bright p o Ω f) :
    ∃ S : H, (∀ i, 0 < f i S) ∧ 0 < n S ∧ 0 < m S ∧
      ∀ t : ℝ, 0 < t → ∀ x, Rep (hom (p 10) + t • S) x → OpenRay p x := by
  by_cases w : Flat p 1
  · obtain ⟨e,he,b,c⟩ := (small_pos.and ((small_linear g.ny (n (hom o))).and
      (small_linear g.my (m (hom o))))).exists
    refine ⟨hom (p 6) + e • hom o,?_,by simpa only [map_add,map_smul,smul_eq_mul] using b,
      by simpa only [map_add,map_smul,smul_eq_mul] using c,fun _ _ x _ => flat_move a w x⟩
    intro i
    rw [map_add,map_smul,smul_eq_mul]
    exact add_pos_of_nonneg_of_pos ((k i).nonneg _ (a.pic.points _)) (mul_pos he (k i).pos)
  have z := can.resolve_left w
  let S (e : ℝ) := (hom (p 10) + hom (p 2)) + e • (-hom (p 6))
  have all : ∀ᶠ e in tiny, ∀ i, 0 < f i (S e) := by
    apply eventually_all.mpr
    intro i
    simp only [S,map_add,map_smul,smul_eq_mul]
    simpa only [map_add] using small_linear (sum_light a z w i (k i)) (f i (-hom (p 6)))
  obtain ⟨e,he,pf,pn,pm⟩ := (small_pos.and (all.and ((small_linear g.nb (n (-hom (p 6)))).and
      (small_linear (g.mb z) (m (-hom (p 6))))))).exists
  refine ⟨S e,pf,?_,?_,?_⟩
  · simp only [S,map_add,map_smul,g.nj,zero_add,smul_eq_mul];exact pn
  · simp only [S,map_add,map_smul,g.mj,zero_add,smul_eq_mul];exact pm
  intro t ht x hx
  have c : Clear (hom (p 6)) (hom (p 5)) (hom (p 2)) (hom (p 10))
      (hom (p 10)+t • S e) := by
    refine ⟨t*e/(1+t),0,t/(1+t),1/(1+t),by positivity,le_rfl,by positivity,by positivity,?_⟩
    funext i
    simp only [S,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
    field_simp
    ring
  exact c.reframe (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _) hx
    (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _)

/-- A single apex works for both seams. Its second displacement
may be taken as small as needed to stay on the J side of KIW. -/
lemma double_aim (a : Vista p o Ω) (g : Guides p n l m) (can : CanAim p) :
    ∃ x, Admissible p x ∧ outside p x = outside p o ∧ OpenRay p x ∧
      0 < n (hom x) ∧ 0 < l (hom x) ∧ 0 < m (hom x) ∧
      ∀ i, ∃ f, Support Ω o (p (face i).a) (p (face i).b) (p (face i).c) (p (face i).d) f ∧
        0 < f (hom x) := by
  choose f k using a.pic.support
  obtain ⟨S,pf,pn,pm,ray⟩ := pick_step a g can k
  obtain ⟨t,ht,pl,pt⟩ := (small_pos.and ((small_linear g.lj (l S)).and
    (small_linear (show 0 < hom (p 10) 3 from zero_lt_one) (S 3)))).exists
  let Y := hom (p 10) + t • S
  have r : Rep Y (dropH Y) := ⟨pt,rfl⟩
  have lights (i : Face) : ∃ f, Support Ω o (p (face i).a) (p (face i).b) (p (face i).c)
      (p (face i).d) f ∧ 0 < f (hom (dropH Y)) := by
    refine ⟨_,k i,r.from_pos ?_⟩
    unfold Y
    rw [map_add,map_smul,smul_eq_mul]
    exact add_pos_of_nonneg_of_pos ((k i).nonneg _ (a.pic.points _)) (mul_pos ht (pf i))
  obtain ⟨ad,h⟩ := same_origin a.pic lights
  refine ⟨_,ad,h,ray _ ht _ r,r.from_pos ?_,r.from_pos ?_,r.from_pos ?_,lights⟩
  · simp only [Y,map_add,map_smul,g.nj,zero_add,smul_eq_mul];exact mul_pos ht pn
  · simp only [Y,map_add,map_smul,smul_eq_mul];exact pl
  · simp only [Y,map_add,map_smul,g.mj,zero_add,smul_eq_mul];exact mul_pos ht pm

end
end HexMesh.Cone.Collar.Window
