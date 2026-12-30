import Cone.ShapeWeights

namespace HexMesh.Cone.Trilinear.Shape
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600

def atCorner (v : Corner → Space) (i j k : Bool) : Cols :=
  ⟨dx v j k,dy v i k,dz v i j⟩

def entry (p : Cols) (a b c : Space) := p.pairing (Cols.mk a b c).co

lemma affA (p : Cols) (x : ℝ) (a : Bool → Space) (b c : Space) :
    entry p (blend x a) b c = lin x (fun i => entry p (a i) b c) := by
  simp [entry,Cols.pairing,Cols.co,dot,cross,blend,lin];ring
lemma affB (p : Cols) (x : ℝ) (b : Bool → Space) (a c : Space) :
    entry p a (blend x b) c = lin x (fun i => entry p a (b i) c) := by
  simp [entry,Cols.pairing,Cols.co,dot,cross,blend,lin];ring
lemma affC (p : Cols) (x : ℝ) (c : Bool → Space) (a b : Space) :
    entry p a b (blend x c) = lin x (fun i => entry p a b (c i)) := by
  simp [entry,Cols.pairing,Cols.co,dot,cross,blend,lin];ring

def collect2 (i : Axis) (f : Bool → Bool → Cols) : Cols :=
  ![f false false,(f false true).plus (f true false),f true true] i

lemma pick_pair (p : Cols) (i : Axis) (f : Bool → Bool → Cols) :
    pick i (fun a b => p.pairing (f a b)) = p.pairing (collect2 i f) := by
  fin_cases i <;> simp [pick,collect2,Cols.pair_plus]

def cofCoeff (v : Corner → Space) (i j k : Axis) :=
  collect2 k (fun c f => collect2 j (fun a e => collect2 i (fun b d =>
    (Cols.mk (dx v e f) (dy v b c) (dz v d a)).co)))

lemma dual_co (v : Corner → Space) (p : Cols) (x y z : ℝ) :
    p.pairing (gradient v x y z).co =
      eval x y z (fun i j k => p.pairing (cofCoeff v i j k)) := by
  let t : Tensor := fun b d a e c f => entry p (dx v e f) (dy v b c) (dz v d a)
  have h : p.pairing (gradient v x y z).co = evaluate t x y z := by
    change entry p (blend y (fun e => blend z (dx v e)))
      (blend x (fun b => blend z (dy v b))) (blend x (fun d => blend y (dz v d))) = _
    simp_rw [affB,affC,affA,inter z x,inter z y]
    rfl
  rw [h,poly]
  unfold coeffs coefficient t entry cofCoeff
  simp_rw [pick_pair]

lemma dot_blend (p : Space) (x : ℝ) (f : Bool → Space) :
    dot p (blend x f)=lin x (fun i => dot p (f i)) := by
  simp [dot,lin,blend];ring

lemma dual_J (v : Corner → Space) (p : Cols) (x y z : ℝ) :
    p.pairing (gradient v x y z) =
      cornerEval x y z (fun i j k => p.pairing (atCorner v i j k)) := by
  have aux (f g h : Heights) :
      interp y z f + interp x z g + interp x y h =
        cornerEval x y z (fun i j k => f j k + g i k + h i j) := by
    simp only [interp,cornerEval,lin];ring
  simp only [Cols.pairing,gradient,atCorner,dot_blend]
  exact aux (fun i j => dot p.a (dx v i j)) (fun i j => dot p.b (dy v i j))
    (fun i j => dot p.c (dz v i j))

theorem columns {v : Corner → Space} {x y z : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {a : Cub} {b : Sqr} (ha : ∀ i j k, (atCorner v i j k).fro ≤ a i j k)
    (hb : ∀ i j k, (cofCoeff v i j k).fro ≤ b i j k) :
    (gradient v x y z).fro ≤ cornerEval x y z a ∧ (gradient v x y z).co.fro ≤ eval x y z b := by
  constructor
  · apply boundSelf _ (corner_nn hx hy hz (fun i j k => (Cols.fro_nn _).trans (ha i j k)))
    rw [dual_J]
    exact high_cub hx hy hz (fun i j k => (Cols.schwarz _ _).trans
      (mul_le_mul_of_nonneg_left (ha i j k) (Cols.fro_nn _)))
  · apply boundSelf _ (eval_nn hx hy hz (fun i j k => (Cols.fro_nn _).trans (hb i j k)))
    rw [dual_co]
    exact high_sqr hx hy hz (fun i j k => (Cols.schwarz _ _).trans
      (mul_le_mul_of_nonneg_left (hb i j k) (Cols.fro_nn _)))

end
end HexMesh.Cone.Trilinear.Shape

