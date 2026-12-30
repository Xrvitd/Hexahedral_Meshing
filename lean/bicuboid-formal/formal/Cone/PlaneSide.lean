import Cone.Canopy

/-! A supporting plane at a boundary quad, proved directly by mixing
homogeneous representatives. Adjacent coplanar original panels are allowed. -/
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell

def Rep (v : H) (x : Space) := 0 < v 3 ∧ dropH v = x
def Up (Ω : Set Space) (v : H) := 0 < v 3 ∧ dropH v ∈ Ω
variable {X Y : H} {Ω : Set Space} {u : ℝ} {a b c d o : Space}

lemma Rep.unit (a : Space) : Rep (hom a) a := ⟨zero_lt_one,drop_hom a⟩
lemma Rep.copy (h : Rep X a) (hu : 0 < u) : Rep (u • X) a :=
  ⟨mul_pos hu h.1,(drop_scale X hu).trans h.2⟩
lemma Rep.eq (h : Rep X a) : X = X 3 • hom a := by
  rw [←h.2,hom_drop h.1,smul_smul,mul_inv_cancel₀ h.1.ne',one_smul]

lemma Up.mk (ha : a ∈ Ω) : Up Ω (hom a) := ⟨zero_lt_one,by rw [drop_hom]; exact ha⟩
lemma Up.scale (h : Up Ω X) (hu : 0 < u) : Up Ω (u • X) :=
  ⟨mul_pos hu h.1,by rw [drop_scale X hu]; exact h.2⟩
lemma drop_sum (hx : 0 < X 3) (hy : 0 < Y 3) :
    dropH (X+Y) = (X 3/(X 3+Y 3)) • dropH X + (Y 3/(X 3+Y 3)) • dropH Y := by
  funext i
  simp only [dropH,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
lemma Up.add (h : Up Ω X) (c : Convex ℝ Ω) (k : Up Ω Y) : Up Ω (X+Y) := by
  have t := add_pos h.1 k.1
  refine ⟨t,?_⟩
  rw [drop_sum h.1 k.1]
  exact c h.2 k.2 (div_pos h.1 t).le (div_pos k.1 t).le (by rw [←add_div,div_self t.ne'])
lemma Up.inner (h : Up (interior Ω) X) (c : Convex ℝ Ω) (k : Up Ω Y) :
    Up (interior Ω) (X+Y) := by
  have t := add_pos h.1 k.1
  refine ⟨t,?_⟩
  rw [drop_sum h.1 k.1]
  exact c.combo_interior_self_mem_interior h.2 k.2 (div_pos h.1 t)
    (div_pos k.1 t).le (by rw [←add_div,div_self t.ne'])

abbrev FormH := H →ₗ[ℝ] ℝ
structure Support (Ω : Set Space) (o a b c d : Space) (l : FormH) : Prop where
  pos : 0 < l (hom o)
  a0 : l (hom a) = 0
  b0 : l (hom b) = 0
  c0 : l (hom c) = 0
  d0 : l (hom d) = 0
  nonneg : ∀ y ∈ Ω, 0 ≤ l (hom y)

lemma supports {S : Set Space} (k : IsCompact Ω) (cv : Convex ℝ Ω) (ho : o ∈ interior Ω)
    (hs : S ⊆ frontier Ω) (cs : Convex ℝ S) (ia : a ∈ S) (ib : b ∈ S) (id : d ∈ S)
    (q : D a b c d) (nz : J a b d o ≠ 0) :
    ∃ l, Support Ω o a b c d l := by
  let p := simplexAxes a b d o
  let l := (orient a b d o)⁻¹ • plane (hom a) (hom b) (hom d)
  have eo : l (hom o) = 1 := inv_mul_cancel₀ (nzJ nz)
  have ea : l (hom a) = 0 := by simp [l]
  have eb : l (hom b) = 0 := by simp [l]
  have ec : l (hom c) = 0 := mul_eq_zero_of_right _ (Diag.flat q)
  have ed : l (hom d) = 0 := by simp [l]
  refine ⟨l,⟨eo.symm ▸ zero_lt_one,ea,eb,ec,ed,?_⟩⟩
  intro y hy
  obtain ⟨r,s,t,w,eq⟩ := Axes.expand (p:=p) (nzJ nz) (hom y)
  change hom y = r • hom a + s • hom b + t • hom d + w • hom o at eq
  rw [eq,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,ea,eb,ed,eo]
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add]
  by_contra! hw
  let m := 1+|r|+|s|+|t|
  have mp : 0 < m := by unfold m; positivity
  have ra : 0 < m-r := by unfold m; linarith [le_abs_self r,abs_nonneg s,abs_nonneg t]
  have sb : 0 < m-s := by unfold m; linarith [le_abs_self s,abs_nonneg r,abs_nonneg t]
  have td : 0 < m-t := by unfold m; linarith [le_abs_self t,abs_nonneg r,abs_nonneg s]
  have bd := ((Up.mk ia).scale mp |>.add cs ((Up.mk ib).scale mp)).add cs ((Up.mk id).scale mp)
  have hle : S ⊆ Ω := hs.trans k.isClosed.frontier_subset
  have inner := ((Up.mk ho).scale (neg_pos.mpr hw)).inner cv
    (((Up.mk hy |>.add cv ((Up.mk (hle ia)).scale ra)).add cv
       ((Up.mk (hle ib)).scale sb)).add cv ((Up.mk (hle id)).scale td))
  have same : (-w) • hom o +
      (hom y + (m-r) • hom a + (m-s) • hom b + (m-t) • hom d) =
      m • hom a + m • hom b + m • hom d := by
    rw [eq,neg_smul,sub_smul,sub_smul,sub_smul]; abel
  rw [same] at inner
  exact (hs bd.2).2 inner.2

end
end HexMesh.Cone.Collar
