import Cone.Shell

namespace HexMesh.Cone
noncomputable section
open Set

def simplexAxes (a b d o : Space) : Axes := ⟨hom a,hom b,hom d,hom o⟩
def orient (a b d o : Space) := vol (hom a) (hom b) (hom d) (hom o)

lemma orient_nz {a b d o : Space} (h : AffineIndependent ℝ (![a,b,d,o] : Fin 4 → Space)) :
    orient a b d o ≠ 0 := by
  let B := independentBase h
  let L := B.map4 .unit zero_lt_one zero_lt_one
  have t := vol_linear L.toLinearMap (hom a0) (hom b0) (hom d0) (hom o0)
  have z : vol (hom a0) (hom b0) (hom d0) (hom o0) = 1 := by
    norm_num [vol_hom,diffPt,det3,a0,b0,d0,o0]
  simp only [LinearEquiv.coe_coe,L,Base.atA,Base.atB,Base.atD,Base.atO,
    Scale.unit,one_smul,z,mul_one] at t
  exact fun e => chart_ne L (t.symm.trans e)

lemma expand_hom (a b d o : Space) {x : H} {A B D O : ℝ}
    (eq : x = A • hom a + B • hom b + D • hom d + O • hom o)
    (ha : 0 < A) (hb : 0 < B) (hd : 0 < D) (ho : 0 < O)
    {S : Set Space} (ia : a ∈ S) (ib : b ∈ S) (id : d ∈ S) (io : o ∈ S) :
    0 < x 3 ∧ dropH x ∈ convexHull ℝ S := by
  have ew : x 3 = A+B+D+O := by
    rw [eq]
    change A*1+B*1+D*1+O*1 = _
    ring
  have pos : 0 < x 3 := ew.symm ▸ add_pos (add_pos (add_pos ha hb) hd) ho
  refine ⟨pos,?_⟩
  have es : A/x 3+B/x 3+D/x 3+O/x 3=1 := by
    rw [←add_div,←add_div,←add_div,←ew]
    exact div_self pos.ne'
  have v := hull_four ia ib id io (div_pos ha pos).le (div_pos hb pos).le
    (div_pos hd pos).le (div_pos ho pos).le es
  have eq' : dropH x = (A/x 3) • a + (B/x 3) • b + (D/x 3) • d + (O/x 3) • o := by
    funext i
    rw [eq]
    fin_cases i <;>
      simp [dropH,hom,Fin.castSucc,div_eq_mul_inv] <;> ring
  rwa [eq']

lemma apex_flat {a b o : Space} (d : Space) {x : Space} (hx : x ∈ tent o (convexHull ℝ ({a,b} : Set Space))) :
    orient a b x o = 0 := by
  have n : (convexHull ℝ ({a,b} : Set Space)).Nonempty :=
    ⟨a,subset_convexHull ℝ _ (by simp)⟩
  obtain ⟨y,hy,t,_,rfl⟩ := (mem_tent (convex_convexHull _ _) n).mp hx
  rw [convexHull_pair] at hy
  obtain ⟨u,v,_,_,hs,rfl⟩ := hy
  have e : hom (mix o (u • a+v • b) t) = (t*u) • hom a + (t*v) • hom b +
      (0:ℝ) • hom d + (1-t) • hom o := by
    rw [mix,hom_blend _ _ _ _ (by ring),hom_blend _ _ _ _ hs,smul_add,smul_smul,smul_smul]
    simp [add_comm]
  rw [orient,e]
  exact (Axes.vol_expand (p:=simplexAxes a b d o) _ _ 0 _).trans (zero_mul _)

lemma divide_edge {a b d e o : Space} {F G Ω : Set Space}
    (view : View Ω o) (hf : F ⊆ frontier Ω) (hg : G ⊆ frontier Ω)
    (cf : Convex ℝ F) (cg : Convex ℝ G)
    (af : a ∈ F) (bf : b ∈ F) (df : d ∈ F) (ag : a ∈ G) (bg : b ∈ G) (eg : e ∈ G)
    (meet : F ∩ G ⊆ convexHull ℝ ({a,b} : Set Space))
    (dn : orient a b d o ≠ 0) (en : orient a b e o ≠ 0) :
    sgn (orient a b e o) = - sgn (orient a b d o) := by
  let p := simplexAxes a b d o
  obtain ⟨A,B,D,O,rel⟩ := Axes.expand (p:=p) dn (hom e)
  change hom e = A • hom a + B • hom b + D • hom d + O • hom o at rel
  have eq : orient a b e o = D * orient a b d o := by
    rw [orient,rel]
    exact Axes.vol_expand (p:=p) _ _ _ _
  have nd := left_ne_zero_of_mul (eq ▸ en : D * orient a b d o ≠ 0)
  rcases nd.lt_or_gt with neg|pos
  · rw [eq,sgn_mul,sgn_neg neg,neg_one_mul]
  let r := 1+|A|+|B|+|O|
  have hr : 0 < r := by unfold r; positivity
  let z := r • hom a + r • hom b + (1:ℝ) • hom e + r • hom o
  have h1 : z = (r+A) • hom a + (r+B) • hom b + D • hom d + (r+O) • hom o := by
    unfold z
    rw [one_smul,rel,add_smul r A,add_smul r B,add_smul r O]; abel
  have h2 := expand_hom a b d o h1 (by unfold r; linarith [neg_le_abs A,abs_nonneg B,abs_nonneg O])
    (by unfold r; linarith [neg_le_abs B,abs_nonneg A,abs_nonneg O]) pos
    (by unfold r; linarith [neg_le_abs O,abs_nonneg A,abs_nonneg B])
    (mem_insert_of_mem o af) (mem_insert_of_mem o bf) (mem_insert_of_mem o df) (mem_insert o F)
  have h3 := expand_hom a b e o (x:=z) rfl hr hr zero_lt_one hr
    (mem_insert_of_mem o ag) (mem_insert_of_mem o bg) (mem_insert_of_mem o eg) (mem_insert o G)
  have hm : dropH z ∈ tent o (convexHull ℝ ({a,b} : Set Space)) := by
    rcases view.intersection hf hg cf cg ⟨a,af⟩ ⟨a,ag⟩ h2.2 h3.2 with h|h
    · rw [h]; exact subset_convexHull ℝ _ (mem_insert _ _)
    obtain ⟨y,hy,t,⟨ht,ht'⟩,hh⟩ := h
    exact (mem_tent (convex_convexHull _ _) ⟨y,meet hy⟩).mpr ⟨y,meet hy,t,⟨ht.le,ht'⟩,hh⟩
  have h0 := apex_flat (d:=d) hm
  have az : vol (hom a) (hom b) z (hom o) = D * orient a b d o := by
    rw [h1]; exact Axes.vol_expand (p:=p) _ _ _ _
  have hz := vol_scale (hom a) (hom b) z (hom o) 1 1 (z 3)⁻¹ 1
  simp only [one_smul,one_mul,mul_one,←hom_drop h2.1,az] at hz
  exact ((mul_ne_zero (inv_pos.mpr h2.1).ne' (mul_ne_zero pos.ne' dn)) (hz.symm.trans h0)).elim
end
end HexMesh.Cone
