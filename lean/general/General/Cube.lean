import General.Star

/-!
The hypotheses can be met: the unit cube.

Its six faces with eight vertices are a `Surface`, and the centre sees every face from the same
side. `Surface.Star.realizes` then gives `385 · 3 = 1155` cells. The solid cube `Icc 0 1` also
satisfies the hypotheses on the solid: its boundary is the union of the six faces, distinct faces
meet in a common face of both, and no face lies in another. So `Surface.Star.mesh` and
`Surface.Star.meshView` apply. This file is a check of the hypotheses of these theorems on one
input. It is not used by any other module.
-/
namespace HexMesh.Cone.General.Cube
open Set
noncomputable section

/-- The vertex `x + 2y + 4z` has the coordinates `(x,y,z)`. -/
def corner : Fin 6 → Fin 4 → Fin 8 :=
  ![![0,2,6,4],![1,5,7,3],![0,4,5,1],![2,3,7,6],![0,1,3,2],![4,6,7,5]]
def red : Fin 8 → Bool := ![true,false,false,true,false,true,true,false]

def surface : Surface (Fin 8) (Fin 6) where
  corner := corner
  red := red
  alternate := by decide +kernel
  once := by decide +kernel
  twice := by decide +kernel
  connected := Surface.connected_of_bool (by decide +kernel)

def P : Fin 8 → Space :=
  ![![0,0,0],![1,0,0],![0,1,0],![1,1,0],![0,0,1],![1,0,1],![0,1,1],![1,1,1]]
def o : Space := ![1/2,1/2,1/2]

private lemma middle (a b c d : Space)
    (h : (1/2:ℝ) • a + (1/2:ℝ) • c = (1/2:ℝ) • b + (1/2:ℝ) • d) : Crossed a b c d :=
  ⟨_,⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩,
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,h.symm⟩⟩

theorem star : surface.Star P o where
  crossed := by
    intro f
    fin_cases f
    · change Crossed (![0,0,0] : Space) ![0,1,0] ![0,1,1] ![0,0,1]
      exact middle _ _ _ _ (by ext i; fin_cases i <;> norm_num)
    · change Crossed (![1,0,0] : Space) ![1,0,1] ![1,1,1] ![1,1,0]
      exact middle _ _ _ _ (by ext i; fin_cases i <;> norm_num)
    · change Crossed (![0,0,0] : Space) ![0,0,1] ![1,0,1] ![1,0,0]
      exact middle _ _ _ _ (by ext i; fin_cases i <;> norm_num)
    · change Crossed (![0,1,0] : Space) ![1,1,0] ![1,1,1] ![0,1,1]
      exact middle _ _ _ _ (by ext i; fin_cases i <;> norm_num)
    · change Crossed (![0,0,0] : Space) ![1,0,0] ![1,1,0] ![0,1,0]
      exact middle _ _ _ _ (by ext i; fin_cases i <;> norm_num)
    · change Crossed (![0,0,1] : Space) ![0,1,1] ![1,1,1] ![1,0,1]
      exact middle _ _ _ _ (by ext i; fin_cases i <;> norm_num)
  seen := by
    intro f
    fin_cases f
    · change 0 < orient (![0,0,0] : Space) ![0,1,0] ![0,0,1] o
      rw [orient,vol_hom]
      norm_num [diffPt,det3,o]
    · change 0 < orient (![1,0,0] : Space) ![1,0,1] ![1,1,0] o
      rw [orient,vol_hom]
      norm_num [diffPt,det3,o]
    · change 0 < orient (![0,0,0] : Space) ![0,0,1] ![1,0,0] o
      rw [orient,vol_hom]
      norm_num [diffPt,det3,o]
    · change 0 < orient (![0,1,0] : Space) ![1,1,0] ![0,1,1] o
      rw [orient,vol_hom]
      norm_num [diffPt,det3,o]
    · change 0 < orient (![0,0,0] : Space) ![1,0,0] ![0,1,0] o
      rw [orient,vol_hom]
      norm_num [diffPt,det3,o]
    · change 0 < orient (![0,0,1] : Space) ![0,1,1] ![1,0,1] o
      rw [orient,vol_hom]
      norm_num [diffPt,det3,o]

/-- The cube with its six faces: 1155 cells realize the oriented faces. -/
theorem realizes : Realizes (385*3) (fun e => ∑ f : Fin 6, e.quad (P (corner f 0))
    (P (corner f 1)) (P (corner f 2)) (P (corner f 3))) :=
  star.realizes (n := 3) (by simp)

/-! The solid cube. Face `f` lies in the plane `x (ax f) = va f`. -/

def ax : Fin 6 → Fin 3 := ![0,0,1,1,2,2]
def va : Fin 6 → ℝ := ![0,1,0,1,0,1]
/-- The part of the cube in the plane `x i = v`. -/
def side (i : Fin 3) (v : ℝ) : Set Space := {x | x ∈ Icc (0:Space) 1 ∧ x i = v}

private lemma va01 (f : Fin 6) : va f = 0 ∨ va f = 1 := by
  fin_cases f <;> simp [va]

private lemma same {f g : Fin 6} (h : ax f = ax g) (e : va f = va g) : f = g := by
  fin_cases f <;> fin_cases g <;> simp [ax,va] at h e ⊢

private lemma side_convex (i : Fin 3) (v : ℝ) : Convex ℝ (side i v) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_Icc (0:Space) 1 hx.1 hy.1 ha hb hab,?_⟩
  change a * x i + b * y i = v
  rw [hx.2,hy.2,← add_mul,hab,one_mul]

/-- A square is the convex hull of its corners. `js` and `jt` are the two directions in it. -/
private lemma square (a b c d : Space) (i : Fin 3) (v : ℝ) (js jt : Fin 3)
    (ha : a ∈ side i v) (hb : b ∈ side i v) (hc : c ∈ side i v) (hd : d ∈ side i v)
    (e : ∀ x ∈ side i v, x = (1 - x jt) • ((1 - x js) • a + x js • b) +
      x jt • ((1 - x js) • d + x js • c)) :
    convexHull ℝ ({a,b,c,d} : Set Space) = side i v := by
  apply Subset.antisymm
  · apply convexHull_min _ (side_convex i v)
    rintro x (rfl|rfl|rfl|rfl) <;> assumption
  · intro x hx
    have s0 : 0 ≤ x js := hx.1.1 js
    have s1 : x js ≤ 1 := hx.1.2 js
    have t0 : 0 ≤ x jt := hx.1.1 jt
    have t1 : x jt ≤ 1 := hx.1.2 jt
    have cv := convex_convexHull ℝ ({a,b,c,d} : Set Space)
    have ma : a ∈ convexHull ℝ ({a,b,c,d} : Set Space) := subset_convexHull ℝ _ (by simp)
    have mb : b ∈ convexHull ℝ ({a,b,c,d} : Set Space) := subset_convexHull ℝ _ (by simp)
    have mc : c ∈ convexHull ℝ ({a,b,c,d} : Set Space) := subset_convexHull ℝ _ (by simp)
    have md : d ∈ convexHull ℝ ({a,b,c,d} : Set Space) := subset_convexHull ℝ _ (by simp)
    rw [e x hx]
    exact cv (cv ma mb (sub_nonneg.mpr s1) s0 (by ring)) (cv md mc (sub_nonneg.mpr s1) s0 (by ring))
      (sub_nonneg.mpr t1) t0 (by ring)

private lemma on_side {x : Space} {i : Fin 3} {v : ℝ} (h0 : ∀ m, 0 ≤ x m) (h1 : ∀ m, x m ≤ 1)
    (e : x i = v) : x ∈ side i v := ⟨⟨h0,h1⟩,e⟩

theorem face_eq (f : Fin 6) : surface.face P f = side (ax f) (va f) := by
  fin_cases f
  · change convexHull ℝ {(![0,0,0] : Space),![0,1,0],![0,1,1],![0,0,1]} = side 0 0
    refine square _ _ _ _ 0 0 1 2 ?_ ?_ ?_ ?_ ?_
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · intro x hx
      have e : x 0 = 0 := hx.2
      ext m
      fin_cases m <;> simp [e]
      ring
  · change convexHull ℝ {(![1,0,0] : Space),![1,0,1],![1,1,1],![1,1,0]} = side 0 1
    refine square _ _ _ _ 0 1 2 1 ?_ ?_ ?_ ?_ ?_
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · intro x hx
      have e : x 0 = 1 := hx.2
      ext m
      fin_cases m <;> simp [e]
      ring
  · change convexHull ℝ {(![0,0,0] : Space),![0,0,1],![1,0,1],![1,0,0]} = side 1 0
    refine square _ _ _ _ 1 0 2 0 ?_ ?_ ?_ ?_ ?_
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · intro x hx
      have e : x 1 = 0 := hx.2
      ext m
      fin_cases m <;> simp [e]
      ring
  · change convexHull ℝ {(![0,1,0] : Space),![1,1,0],![1,1,1],![0,1,1]} = side 1 1
    refine square _ _ _ _ 1 1 0 2 ?_ ?_ ?_ ?_ ?_
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · intro x hx
      have e : x 1 = 1 := hx.2
      ext m
      fin_cases m <;> simp [e]
      ring
  · change convexHull ℝ {(![0,0,0] : Space),![1,0,0],![1,1,0],![0,1,0]} = side 2 0
    refine square _ _ _ _ 2 0 0 1 ?_ ?_ ?_ ?_ ?_
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · intro x hx
      have e : x 2 = 0 := hx.2
      ext m
      fin_cases m <;> simp [e]
      ring
  · change convexHull ℝ {(![0,0,1] : Space),![0,1,1],![1,1,1],![1,0,1]} = side 2 1
    refine square _ _ _ _ 2 1 1 0 ?_ ?_ ?_ ?_ ?_
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · exact on_side (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by simp)
    · intro x hx
      have e : x 2 = 1 := hx.2
      ext m
      fin_cases m <;> simp [e]
      ring

private lemma inner : interior (Icc (0:Space) 1) = {x | ∀ i, 0 < x i ∧ x i < 1} := by
  rw [← Set.pi_univ_Icc,interior_pi_set Set.finite_univ]
  ext x
  simp [interior_Icc]

/-- The boundary of the cube is the union of the six faces. -/
theorem skin : frontier (Icc (0:Space) 1) = ⋃ f, surface.face P f := by
  rw [isClosed_Icc.frontier_eq,inner]
  ext x
  simp only [mem_diff,mem_setOf_eq,mem_iUnion,face_eq,side]
  constructor
  · rintro ⟨hx,hn⟩
    have lo : ∀ i, 0 ≤ x i := fun i => hx.1 i
    have hi : ∀ i, x i ≤ 1 := fun i => hx.2 i
    obtain ⟨i,h⟩ : ∃ i, x i = 0 ∨ x i = 1 := by
      by_contra h
      push_neg at h
      exact hn fun i => ⟨lt_of_le_of_ne (lo i) (Ne.symm (h i).1),lt_of_le_of_ne (hi i) (h i).2⟩
    fin_cases i
    · rcases h with e|e
      · exact ⟨0,hx,e⟩
      · exact ⟨1,hx,e⟩
    · rcases h with e|e
      · exact ⟨2,hx,e⟩
      · exact ⟨3,hx,e⟩
    · rcases h with e|e
      · exact ⟨4,hx,e⟩
      · exact ⟨5,hx,e⟩
  · rintro ⟨f,hx,e⟩
    refine ⟨hx,fun h => ?_⟩
    rcases va01 f with v|v
    · exact (h (ax f)).1.ne' (e.trans v)
    · exact (h (ax f)).2.ne (e.trans v)

/-- Two faces of the cube meet in a common face of both. -/
theorem extreme (f g : Fin 6) (_ : f ≠ g) :
    IsExtreme ℝ (surface.face P f) (surface.face P f ∩ surface.face P g) := by
  rw [face_eq,face_eq]
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy p hp seg
  refine ⟨hx,hx.1,?_⟩
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := seg
  have e : a * x (ax g) + b * y (ax g) = va g := hp.2.2
  have x0 : 0 ≤ x (ax g) := hx.1.1 (ax g)
  have x1 : x (ax g) ≤ 1 := hx.1.2 (ax g)
  have y0 : 0 ≤ y (ax g) := hy.1.1 (ax g)
  have y1 : y (ax g) ≤ 1 := hy.1.2 (ax g)
  rcases va01 g with v|v
  · rw [v] at e ⊢
    nlinarith [mul_nonneg hb.le y0,mul_nonneg ha.le x0]
  · rw [v] at e ⊢
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr y1),mul_nonneg ha.le (sub_nonneg.mpr x1)]

/-- No face of the cube lies in another. -/
theorem proper (f g : Fin 6) (ne : f ≠ g) : ∃ x ∈ surface.face P f, x ∉ surface.face P g := by
  simp only [face_eq]
  refine ⟨fun i => if i = ax f then va f else 1/2,⟨⟨fun i => ?_,fun i => ?_⟩,if_pos rfl⟩,
    fun h => ?_⟩
  · change (0:ℝ) ≤ if i = ax f then va f else 1/2
    split
    · rcases va01 f with v|v <;> rw [v]
      norm_num
    · norm_num
  · change (if i = ax f then va f else 1/2) ≤ (1:ℝ)
    split
    · rcases va01 f with v|v <;> rw [v]
      norm_num
    · norm_num
  · have e : (if ax g = ax f then va f else 1/2) = va g := h.2
    by_cases c : ax g = ax f
    · rw [if_pos c] at e
      exact ne (same c.symm e)
    · rw [if_neg c] at e
      rcases va01 g with v|v <;> rw [v] at e <;> norm_num at e

theorem centre : o ∈ interior (Icc (0:Space) 1) := by
  rw [inner]
  intro i
  fin_cases i <;> norm_num [o]

/-- **The cube as a convex solid.** All hypotheses of `Surface.Star.mesh` hold: 1155 cells form a
face-to-face mesh of the cube in which every face of the cube is one cell face. -/
theorem mesh : ∃ t : Fin (385*3) → Corner → Space, Mesh t (Icc (0:Space) 1) ∧
    (∀ f, ∃ j w, wallQuad (t j) w = surface.face P f) ∧
    (∀ j c, t j c ∈ frontier (Icc (0:Space) 1) → ∃ f k, t j c = P (surface.corner f k)) ∧
    (∀ j, Trilinear.RegularQ1 (t j) ∧ Trilinear.HomeomorphicQ1 (t j)) :=
  star.mesh (n := 3) (by simp) 0 isCompact_Icc (convex_Icc 0 1) (interior_subset centre)
    skin extreme proper

/-- **The cube as a star-shaped solid.** All hypotheses of `Surface.Star.meshView` hold. -/
theorem meshView : ∃ t : Fin (385*3) → Corner → Space, Mesh t (Icc (0:Space) 1) ∧
    (∀ f, ∃ j w, wallQuad (t j) w = surface.face P f) ∧
    (∀ j c, t j c ∈ frontier (Icc (0:Space) 1) → ∃ f k, t j c = P (surface.corner f k)) ∧
    (∀ j, Trilinear.RegularQ1 (t j) ∧ Trilinear.HomeomorphicQ1 (t j)) :=
  star.meshView (n := 3) (by simp) 0 (View.of_convex isCompact_Icc (convex_Icc 0 1) centre)
    skin extreme proper
end
end HexMesh.Cone.General.Cube

#print axioms HexMesh.Cone.General.Cube.star
#print axioms HexMesh.Cone.General.Cube.realizes
#print axioms HexMesh.Cone.General.Cube.mesh
#print axioms HexMesh.Cone.General.Cube.meshView
