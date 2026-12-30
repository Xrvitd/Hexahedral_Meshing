import Cone.Drift
namespace HexMesh.Cone.Collar.Redraw
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep
set_option maxHeartbeats 2300000
set_option maxRecDepth 3800
variable {p : Positions} {o : Space} {Ω : Set Space}
namespace Chart
variable (f : Chart p o)

def width (e : ℝ) := f.m (hom o)+e*f.l (hom o)
lemma width_pos {e : ℝ} (pe : 0 < e) : 0 < f.width e := add_pos f.pm (mul_pos pe f.pl)
lemma hcap (e : ℝ) (i : Index) : f.high e (f.cap e i)=0 := by
  simp only [high,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,f.lcap,f.mcap];ring
lemma hri (e : ℝ) (i : Index) : f.high e (f.rim e i)=f.width e := by
  simp only [high,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,f.lrim,f.mrim,width];ring
lemma hpa (z : Index → ℝ) (e : ℝ) (i : Index) : f.high e (f.panel z e i)=f.width e := by
  simp only [high,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,f.lpan,f.mpan,width];ring
lemma lca (e : ℝ) (i : Index) : f.low e (f.cap e i)=f.width e := by
  simp only [low,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,f.lcap,f.mcap,width];ring
lemma lri (e : ℝ) (i : Index) : f.low e (f.rim e i)=0 := by
  simp only [low,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,f.lrim,f.mrim];ring
lemma lpa (z : Index → ℝ) (e : ℝ) (i : Index) : f.low e (f.panel z e i)=0 := by
  simp only [low,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,f.lpan,f.mpan];ring
lemma hcenter (e : ℝ) : f.high e (f.apex e)=f.width e := by
  simp only [apex,map_add,f.lrim,f.mrim,high,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,width];ring
lemma lcenter (e : ℝ) : f.low e (f.apex e)=f.width e := by
  simp only [apex,map_add,f.lrim,f.mrim,low,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,width];ring
lemma e_o (e : ℝ) (i : Index) : f.edge e i (hom o)=0 := by
  simp [edge];ring
lemma e_a (e : ℝ) (i : Index) : f.edge e i (f.a i)<0 := by
  simpa [edge,f.na,f.ma,f.la] using f.pn i
lemma h_a (e : ℝ) (i : Index) : f.high e (f.a i)<0 := by
  simp [high,f.la,f.ma];linarith [f.pl]
lemma l_w {e : ℝ} (pe : e < f.m (hom o)) (i : Index) : f.low e (f.w i)<0 := by
  simp [low,f.lw,f.mw,pe]
lemma l_u {e : ℝ} (pe : e < f.m (hom o)) (i : Index) : f.low e (f.u i)<0 := by
  simp [low,f.lu,f.mu,pe]

lemma e_ri (e : ℝ) (i j : Index) :
    f.edge e i (f.rim e j)= f.width e*(f.n i (f.w j)-e*f.n i (f.a j)) := by
  rw [rim,draft,map_add,f.e_o,add_zero]
  simp [edge,f.lw,f.mw,f.ma,f.la,width]
lemma e_ca (e : ℝ) (i j : Index) :
    f.edge e i (f.cap e j)= f.edge e i (f.rim e j) := by
  rw [f.cap_eq,map_add,f.e_o,add_zero]
lemma e_pa (z : Index → ℝ) (e : ℝ) (i j : Index) :
    f.edge e i (f.panel z e j)=
      f.width e*(f.n i (f.u j)-e*f.n i (adjusted f.a f.w f.u z j)) := by
  rw [panel,draft,map_add,f.e_o,add_zero]
  simp [edge,adjusted,f.lu,f.mu,f.lw,f.mw,f.ma,f.la,width,mul_add]
lemma e_first (e : ℝ) (i : Index) : f.edge e i (f.rim e i)=0 := by simp [f.e_ri,f.na,f.nw]
lemma e_second (e : ℝ) (i : Index) : f.edge e i (f.rim e (i+1))=0 := by simp [f.e_ri,f.nb,f.nx]

structure SideLight (z : Index → ℝ) (e : ℝ) : Prop where
  base : ∀ i j, 0 ≤ f.edge e i (f.rim e j)
  inner : ∀ i j, 0 < f.edge e i (f.panel z e j)
  center : ∀ i, 0 < f.edge e i (f.apex e)
  depth : ∀ i, 0 < f.n i (f.cap e i)
  seen : ∀ i, 0 < f.n i (f.apex e)

theorem light (z : Index → ℝ) : ∀ᶠ e in tiny, f.SideLight z e := by
  have v : ∀ᶠ e in tiny, ∀ i j, j ≠ i → j ≠ i+1 → 0 < f.edge e i (f.rim e j) := by
    apply eventually_all.mpr
    intro i; apply eventually_all.mpr
    intro j
    by_cases b : j=i ∨ j=i+1
    · exact Eventually.of_forall (fun _ h g => False.elim (b.elim h g))
    have a := f.outer i j (not_or.mp b).1 (not_or.mp b).2
    filter_upwards [small_pos,Equator.small_linear a (-f.n i (f.a j))] with e pe he
    intro _ _
    rw [f.e_ri,sub_eq_add_neg,←mul_neg]
    exact mul_pos (f.width_pos pe) he
  have u : ∀ᶠ e in tiny, ∀ i j, 0 < f.edge e i (f.panel z e j) := by
    apply eventually_all.mpr
    intro i; apply eventually_all.mpr
    intro j
    filter_upwards [small_pos,Equator.small_linear (f.small i j) (-f.n i (adjusted f.a f.w f.u z j))] with e pe he
    rw [f.e_pa,sub_eq_add_neg,←mul_neg]
    exact mul_pos (f.width_pos pe) he
  filter_upwards [v,u,small_pos] with e hv hu pe
  have b (i j) : 0 ≤ f.edge e i (f.rim e j) := by
    by_cases y : j=i
    · subst j; rw [f.e_first]
    by_cases x : j=i+1
    · subst j; rw [f.e_second]
    exact (hv _ _ y x).le
  refine ⟨b,hu,?_,?_,?_⟩
  · intro i
    rw [apex,map_add,map_add,f.e_o,add_zero]
    rcases ((by decide : ∀ i : Index, (0≠i ∧ 0≠i+1) ∨ (2≠i ∧ 2≠i+1)) i) with r|r
    · exact add_pos_of_pos_of_nonneg (hv _ _ r.1 r.2) (b i 2)
    · exact add_pos_of_nonneg_of_pos (b i 0) (hv _ _ r.1 r.2)
  · intro i
    simpa [cap,draft,f.na,f.nw] using mul_pos (by norm_num : (0:ℝ)<2) (f.pn i)
  · intro i
    have p (j : Index) : 0 < f.n i (f.rim e j) := by
      have a := b i j
      rw [f.e_ri] at a
      have y := nonneg_of_mul_nonneg_right a (f.width_pos pe)
      simpa only [rim,draft,map_add,map_sub,map_smul,smul_eq_mul] using add_pos_of_nonneg_of_pos y (f.pn i)
    rw [apex,map_add,map_add]
    exact add_pos (add_pos (p 0) (p 2)) (f.pn i)
end Chart
end
end HexMesh.Cone.Collar.Redraw
