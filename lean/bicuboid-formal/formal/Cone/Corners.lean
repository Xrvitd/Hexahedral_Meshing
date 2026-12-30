import Cone.MeshChange

/-! Reference halfspaces and convex hulls agree exactly. -/
namespace HexMesh.Cone
noncomputable section
open Set

def a0 : Space := ![0,0,0]
def b0 : Space := ![1,0,0]
def c0 : Space := ![1,1,0]
def d0 : Space := ![0,1,0]
def o0 : Space := ![0,0,1]

@[simp] lemma third (x y z : ℝ) : (![x,y,z] : Space) 2 = z := rfl

lemma hull_four {S : Set Space} {a b c d : Space}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    {p q r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : p+q+r+s = 1) :
    p • a + q • b + r • c + s • d ∈ convexHull ℝ S := by
  let w : Fin 4 → ℝ := ![p,q,r,s]
  let v : Fin 4 → Space := ![a,b,c,d]
  have h1 : ∑ i : Fin 4, w i = 1 := by rw [Fin.sum_univ_four]; exact he
  have h2 (i : Fin 4) (_ : i ∈ (Finset.univ : Finset (Fin 4))) : 0 ≤ w i := by
    fin_cases i <;> first | exact hp | exact hq | exact hr | exact hs
  have h3 (i : Fin 4) (_ : i ∈ (Finset.univ : Finset (Fin 4))) :
      v i ∈ convexHull ℝ S := by
    apply subset_convexHull
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
  have aux := (convex_convexHull ℝ S).sum_mem h2 h1 h3
  rw [Fin.sum_univ_four] at aux
  exact aux

lemma square_hull : squareCone = convexHull ℝ ({a0,b0,c0,d0,o0} : Set Space) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hy,hz,hu,hv⟩
    let S : Set Space := {a0,b0,c0,d0,o0}
    rcases le_total (x 0) (x 1) with e|e
    · have h := hull_four (S:=S) (a:=a0) (b:=d0) (c:=c0) (d:=o0)
        (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
        (sub_nonneg.mpr hv) (sub_nonneg.mpr e) hx hz (by ring)
      convert h using 1
      funext i
      fin_cases i <;> simp [a0,d0,c0,o0]
    · have h := hull_four (S:=S) (a:=a0) (b:=b0) (c:=c0) (d:=o0)
        (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
        (sub_nonneg.mpr hu) (sub_nonneg.mpr e) hy hz (by ring)
      convert h using 1
      funext i
      fin_cases i <;> simp [a0,b0,c0,o0]
  · have h : Convex ℝ squareCone := by
      rintro u ⟨a,b,c,d,e⟩ v ⟨f,g,j,k,l⟩ x y hx hy h
      simp only [squareCone,mem_setOf_eq, Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact ⟨add_nonneg (mul_nonneg hx a) (mul_nonneg hy f),
        add_nonneg (mul_nonneg hx b) (mul_nonneg hy g),
        add_nonneg (mul_nonneg hx c) (mul_nonneg hy j),
        by linarith only [mul_le_mul_of_nonneg_left d hx,mul_le_mul_of_nonneg_left k hy,h],
        by linarith only [mul_le_mul_of_nonneg_left e hx,mul_le_mul_of_nonneg_left l hy,h]⟩
    apply convexHull_min _ h
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> norm_num [squareCone,a0,b0,c0,d0,o0]


end
end HexMesh.Cone
