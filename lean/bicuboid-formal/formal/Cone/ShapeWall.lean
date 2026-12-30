import Cone.ShapeThickness
import Cone.QualityBound

namespace HexMesh.Cone.Trilinear.Shape
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600

/- An intact surface quad of large extent cannot be meshed with
uniformly well-conditioned cells in an arbitrarily thin domain. -/
def bit (i : Bool) : ℝ := if i then 1 else 0
lemma bit_mem (i : Bool) : bit i ∈ Set.Icc (0:ℝ) 1 := by cases i <;> simp [bit]
lemma at_bit (v : Corner → Space) (i j k : Bool) :
    gradient v (bit i) (bit j) (bit k) = atCorner v i j k := by
  have t (x : Bool) (a : Bool → Space) : blend (bit x) a = a x := by
    cases x <;> simp [blend,bit]
  simp only [gradient,t,atCorner]
def controlled (v : Corner → Space) (K : ℝ) :=
  ∀ i j k, (atCorner v i j k).condition ≤ K
def slab (Ω : Set Space) (z h : ℝ) :=
  ∀ x ∈ Ω, z ≤ x 2 ∧ x 2 ≤ z+h

lemma span (v : Corner → Space) {z h K : ℝ} (hh : 0 < h)
    (g : RegularQ1 v) (q : controlled v K) (t : ∀ d, z ≤ v d 2 ∧ v d 2 ≤ z+h)
    (s : Side) {a b : Corner} (ha : OnSide a s) (hb : OnSide b s) :
    v a 0 - v b 0 ≤ 6*K*(Real.sqrt 3*h) := by
  let M := 3*K*(Real.sqrt 3*h)
  have thin (i j : Corner) : |v i 2 - v j 2| ≤ h :=
    abs_le.mpr ⟨by linarith only [t i,t j],by linarith only [t i,t j]⟩
  have lim (i j k : Bool) : (atCorner v i j k).fro ≤ M := by
    apply Cols.aspect _ hh (thin _ _) (thin _ _) (thin _ _) _ (q i j k)
    rw [←at_bit,volume_gradient]
    exact nonzero v _ _ _ g (bit_mem _) (bit_mem _) (bit_mem _)
  have m : 0 ≤ M := le_trans (Cols.fro_nn _) (lim false false false)
  have changeBit {f : Bool → ℝ} (h : |f true - f false| ≤ M) (i j : Bool) :
      f i - f j ≤ M := by
    have e := abs_le.mp h
    cases i <;> cases j <;> linarith only [m,e]
  have dx' (i u j k : Bool) : v (i,j,k) 0 - v (u,j,k) 0 ≤ M :=
    changeBit (f := fun b => v (b,j,k) 0)
      ((atCorner v i j k).components.1.trans (lim i j k)) i u
  have dy' (i j w k : Bool) : v (i,j,k) 0 - v (i,w,k) 0 ≤ M :=
    changeBit (f := fun b => v (i,b,k) 0)
      ((atCorner v i j k).components.2.1.trans (lim i j k)) j w
  have dz' (i j k r : Bool) : v (i,j,k) 0 - v (i,j,r) 0 ≤ M :=
    changeBit (f := fun b => v (i,j,b) 0)
      ((atCorner v i j k).components.2.2.trans (lim i j k)) k r
  rcases a with ⟨i,j,k⟩
  rcases b with ⟨u,w,r⟩
  rcases s with ⟨l,c⟩
  have e := ha.trans hb.symm
  rw [show 6*K*(Real.sqrt 3*h)=2*M by unfold M;ring]
  fin_cases l
  · change i=u at e
    subst u
    linarith only [dy' i j w k,dz' i w k r]
  · change j=w at e
    subst w
    linarith only [dx' i u j k,dz' u j k r]
  · change k=r at e
    subst r
    linarith only [dx' i u j k,dy' u j w k]

lemma spanHull {A : Set Space} {B : ℝ}
    (e : ∀ x ∈ A, ∀ y ∈ A, x 0 - y 0 ≤ B)
    {x y : Space} (hx : x ∈ convexHull ℝ A) (hy : y ∈ convexHull ℝ A) :
    x 0 - y 0 ≤ B := by
  have q (p : Space) (hp : p ∈ A) : p 0 - y 0 ≤ B := by
    have r : 0 ≤ val (⟨1,0,0,B-p 0⟩ : Form) y := by
      apply nonneg_hull _ hy
      intro b hb
      simp [val]
      linarith only [e p hp b hb]
    simp [val] at r
    linarith only [r]
  have r : 0 ≤ val (⟨-1,0,0,B+y 0⟩ : Form) x := by
    apply nonneg_hull _ hx
    intro p hp
    simp [val]
    linarith only [q p hp]
  simp [val] at r
  linarith only [r]

theorem wall_limit {I : Type} {v : I → Corner → Space} {Ω F : Set Space} {z h K : ℝ}
    (m : Mesh v Ω) (g : ∀ i, RegularQ1 (v i)) (q : ∀ i, controlled (v i) K)
    (w : ∃ i s, wallQuad (v i) s = F) (hh : 0 < h) (sl : slab Ω z h)
    {x y : Space} (hx : x ∈ F) (hy : y ∈ F) :
    x 0 - y 0 ≤ 6*K*(Real.sqrt 3*h) := by
  obtain ⟨i,s,rfl⟩ := w
  have t (d : Corner) : z ≤ v i d 2 ∧ v i d 2 ≤ z+h := by
    apply sl
    rw [m.cover]
    exact Set.mem_iUnion.mpr ⟨i,subset_convexHull ℝ _ (Set.mem_range_self d)⟩
  refine spanHull ?_ hx hy
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  exact span (v i) hh (g i) (q i) t s ha hb

theorem forced_bad_corner {I : Type} {v : I → Corner → Space} {Ω F : Set Space} {z h K : ℝ}
    (m : Mesh v Ω) (g : ∀ i, RegularQ1 (v i))
    (w : ∃ i s, wallQuad (v i) s = F) (hh : 0 < h) (sl : slab Ω z h)
    {x y : Space} (hx : x ∈ F) (hy : y ∈ F)
    (long : 6*K*(Real.sqrt 3*h) < x 0 - y 0) :
    ∃ i a b c, K < (atCorner (v i) a b c).condition := by
  by_contra! no
  exact (not_lt.mpr (wall_limit m g no w hh sl hx hy)) long

end
end HexMesh.Cone.Trilinear.Shape

