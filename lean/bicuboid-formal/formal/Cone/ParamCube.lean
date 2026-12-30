import Cone.WallSteps

/-! The trilinear image is the entire convex hexahedron. At a point
minimizing the distance to a prescribed target, each signed coordinate
increment in the Cramer decomposition is feasible. Its projection on
the residual is nonpositive, hence the squared residual is zero. -/
namespace HexMesh.Cone.Trilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

open Set
variable {v : Corner → Space} {f : Walls}

def cube : Set (ℝ × ℝ × ℝ) := unitBox ×ˢ unitBox ×ˢ unitBox

lemma cube_compact : IsCompact cube := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

lemma pt_mem {x y z : ℝ} (hx : x ∈ unitBox) (hy : y ∈ unitBox) (hz : z ∈ unitBox) :
    point v x y z ∈ body v := by
  have seg {a : Bool → Space} {r : ℝ} (h : r ∈ unitBox) (ha : ∀ i, a i ∈ body v) :
      blend r a ∈ body v := (convex_convexHull ℝ (range v)) (ha false) (ha true)
        (sub_nonneg.mpr h.2) h.1 (by ring)
  apply seg hx
  intro i
  apply seg hy
  intro j
  apply seg hz
  intro k
  exact subset_convexHull ℝ _ (mem_range_self (i,j,k))

abbrev Domain := ℝ × ℝ × ℝ
lemma cont_blend {t : Domain → ℝ} {g : Domain → Bool → Space}
    (ht : Continuous t) (hg : ∀ i, Continuous fun a => g a i) :
    Continuous fun a => blend (t a) (g a) :=
  ((continuous_const.sub ht).smul (hg false)).add (ht.smul (hg true))

lemma continuous_point (v : Corner → Space) :
    Continuous fun a : Domain => point v a.1 a.2.1 a.2.2 := by
  apply cont_blend continuous_fst
  intro i
  apply cont_blend continuous_snd.fst
  intro j
  apply cont_blend continuous_snd.snd
  exact fun _ => continuous_const

lemma continuous_sqd : Continuous sqd := by unfold sqd;fun_prop

lemma nearest (v : Corner → Space) (P : Space) :
    ∃ x ∈ unitBox, ∃ y ∈ unitBox, ∃ z ∈ unitBox, ∀ X ∈ unitBox, ∀ Y ∈ unitBox,
      ∀ Z ∈ unitBox, sqd (P - point v x y z) ≤ sqd (P - point v X Y Z) := by
  let d : ℝ × ℝ × ℝ → ℝ := fun a => sqd (P - point v a.1 a.2.1 a.2.2)
  have hd : Continuous d := continuous_sqd.comp (continuous_const.sub (continuous_point v))
  have n : unitBox.Nonempty := nonempty_Icc.mpr zero_le_one
  obtain ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,opt⟩ :=
    cube_compact.exists_isMinOn (n.prod (n.prod n)) hd.continuousOn
  exact ⟨x,hx,y,hy,z,hz,fun X hX Y hY Z hZ => opt (show (X,Y,Z) ∈ cube from ⟨hX,hY,hZ⟩)⟩

theorem onto (h : Frame f v) {P : Space} (hP : P ∈ body v) :
    ∃ x ∈ unitBox, ∃ y ∈ unitBox, ∃ z ∈ unitBox, point v x y z = P := by
  obtain ⟨x,hx,y,hy,z,hz,m⟩ := nearest v P
  let a := blend y (fun r => blend z (dx v r))
  let b := blend x (fun r => blend z (dy v r))
  let c := blend x (fun r => blend y (dz v r))
  have hJ : triple a b c ≠ 0 := nonzero v x y z (signed h) hx hy hz
  obtain ⟨i,j,k,r⟩ := cramer hJ (P-point v x y z)
  have hi : feasible x i :=
    motion (F:=point v) hy hz r (xstep v x y z) (ystep v x y z) (zstep v x y z)
      (fun d => ⟨_,h.half hP (0,d),face₀ h d⟩)
  have hj : feasible y j := by
    have eq : P - point v x y z = j • b + k • c + i • a := by rw [r];abel
    exact motion (F:=fun x y z => point v z x y) hz hx eq
      (ystep v x y z) (zstep v x y z) (xstep v x y z)
      (fun d => ⟨_,h.half hP (1,d),face₁ h d⟩)
  have hk : feasible z k := by
    have eq : P - point v x y z = k • c + i • a + j • b := by rw [r];abel
    exact motion (F:=fun x y z => point v y z x) hx hy eq
      (zstep v x y z) (xstep v x y z) (ystep v x y z)
      (fun d => ⟨_,h.half hP (2,d),face₂ h d⟩)
  refine ⟨x,hx,y,hy,z,hz,(sub_eq_zero.mp (optimal_zero r ?_ ?_ ?_)).symm⟩
  · apply optimal_axis hx hi
    intro t ht
    unfold a
    rw [← xstep,sub_sub_sub_cancel_right]
    exact m _ ht _ hy _ hz
  · apply optimal_axis hy hj
    intro t ht
    unfold b
    rw [← ystep,sub_sub_sub_cancel_right]
    exact m _ hx _ ht _ hz
  apply optimal_axis hz hk
  intro t ht
  unfold c
  rw [← zstep,sub_sub_sub_cancel_right]
  exact m _ hx _ hy _ ht

end
end HexMesh.Cone.Trilinear

#print axioms HexMesh.Cone.Trilinear.onto
