import Cone.ShapeWall

/-!
A fixed quadrilateral at a Q1 corner gives a lower bound on the normalized
Frobenius condition. The two tangent edge vectors are prescribed and
the third column can be arbitrary. The proof uses only cofactor identities.
-/
namespace HexMesh.Cone.Trilinear.Shape.Cols
noncomputable section
set_option maxHeartbeats 3200000

lemma area_le (a b : Space) : euclid (cross a b) ≤ euclid a * euclid b := by
  have h : euclid (cross a b)^2 + dot a b ^ 2 = (euclid a * euclid b)^2 := by
    rw [mul_pow,euclid_sq,euclid_sq,euclid_sq]
    simp [cross,dot]
    ring
  have t : euclid (cross a b)^2 ≤ (euclid a * euclid b)^2 := by
    linarith only [h,sq_nonneg (dot a b)]
  simpa only [abs_of_nonneg (euclid_nn _),abs_of_nonneg
    (mul_nonneg (euclid_nn a) (euclid_nn b))] using sq_le_sq.mp t

lemma scaled_norm (t : ℝ) (a : Space) : euclid (t • a)=|t| * euclid a := by
  have h : euclid (t • a)^2=(|t| * euclid a)^2 := by
    rw [mul_pow,sq_abs,euclid_sq,euclid_sq]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  exact (sq_eq_sq₀ (euclid_nn _) (mul_nonneg (abs_nonneg _) (euclid_nn _))).mp h

lemma face_numerator (p : Cols) :
    (euclid p.a ^ 2 + euclid p.b ^ 2 + euclid p.co.c) * |p.volume| ≤
      p.fro * p.co.fro * euclid p.co.c := by
  have ca : cross p.co.b p.co.c = p.volume • p.a := by
    funext i
    fin_cases i <;> simp [co,cross,volume,triple] <;> ring
  have cb : cross p.co.c p.co.a = p.volume • p.b := by
    funext i
    fin_cases i <;> simp [co,cross,volume,triple] <;> ring
  have ha := area_le p.co.b p.co.c
  have hb := area_le p.co.c p.co.a
  rw [ca,scaled_norm] at ha
  rw [cb,scaled_norm] at hb
  have hc := abs_dot p.co.c p.c
  rw [p.dual.2.2.2.2.2.2.2.2] at hc
  let q : Space := ![euclid p.co.b, euclid p.co.a, euclid p.co.c]
  have eq : euclid q = p.co.fro := by
    simp [q,fro,sizes,euclid,add_comm]
  have h := inner_le p.sizes q
  rw [eq] at h
  change euclid p.a * euclid p.co.b + euclid p.b * euclid p.co.a +
      euclid p.c * euclid p.co.c ≤ p.fro * p.co.fro at h
  linarith only [mul_le_mul_of_nonneg_left ha (euclid_nn p.a),
    mul_le_mul_of_nonneg_left hb (euclid_nn p.b),
    mul_le_mul_of_nonneg_left hc (euclid_nn p.co.c),
    mul_le_mul_of_nonneg_right h (euclid_nn p.co.c)]

/-- A shape constraint that depends only on the two fixed face tangents. -/
theorem face_floor (p : Cols) (nz : p.volume ≠ 0) :
    (1 + (euclid p.a ^ 2 + euclid p.b ^ 2) / euclid (cross p.a p.b)) / 3 ≤
      p.condition := by
  have hv := abs_pos.mpr nz
  have hc := abs_dot p.co.c p.c
  rw [p.dual.2.2.2.2.2.2.2.2] at hc
  have hn : 0 < euclid p.co.c :=
    pos_of_mul_pos_left (hv.trans_le hc) (euclid_nn _)
  change (1 + (euclid p.a ^ 2 + euclid p.b ^ 2) / euclid p.co.c) / 3 ≤
    p.fro*p.co.fro / (3*|p.volume|)
  field_simp
  linarith only [p.face_numerator]

end
end HexMesh.Cone.Trilinear.Shape.Cols

#print axioms HexMesh.Cone.Trilinear.Shape.Cols.face_floor

namespace HexMesh.Cone.Trilinear.Shape.Cols
noncomputable section
set_option maxHeartbeats 3200000

def floorValue (a b : Space) : ℝ :=
  (1+(euclid a ^ 2+euclid b ^ 2)/euclid (cross a b))/3

def cycleCols (p : Cols) : Cols := ⟨p.b,p.c,p.a⟩

lemma cycle_volume (p : Cols) : p.cycleCols.volume=p.volume := by
  simp [cycleCols,volume,triple]
  ring

lemma cycle_condition (p : Cols) : p.cycleCols.condition=p.condition := by
  have h (q : Cols) : q.cycleCols.fro=q.fro := by
    apply (sq_eq_sq₀ (fro_nn _) (fro_nn _)).mp
    rw [fro_sq,fro_sq]
    simp only [pairing,cycleCols]
    ring
  have c : p.cycleCols.co = p.co.cycleCols := rfl
  rw [condition,condition,cycle_volume,h,c,h]

lemma all_faces (p : Cols) (nz : p.volume ≠ 0) :
    floorValue p.a p.b ≤ p.condition ∧
    floorValue p.b p.c ≤ p.condition ∧
    floorValue p.c p.a ≤ p.condition := by
  have h := p.cycleCols.face_floor (by rw [cycle_volume]; exact nz)
  have q := p.cycleCols.cycleCols.face_floor (by rw [cycle_volume,cycle_volume]; exact nz)
  rw [cycle_condition] at h
  rw [cycle_condition,cycle_condition] at q
  exact ⟨p.face_floor nz,h,q⟩

lemma adjNorm (a b : Space) : euclid (cross a b) = euclid (cross b a) := by
  have h : cross a b = -(cross b a) := by
    funext i
    fin_cases i <;> simp [cross] <;> ring
  rw [h]
  simp [euclid]

lemma swap_floor (a b : Space) : floorValue a b = floorValue b a := by
  simp only [floorValue,adjNorm a b,add_comm (euclid a ^ 2)]

lemma flip_floor (a b : Space) : floorValue (-a) b = floorValue a b := by
  have h : cross (-a) b = -(cross a b) := by
    funext i
    fin_cases i <;> simp [cross] <;> ring
  simp [floorValue,h,euclid]

def signedEdge (x a : Space) : Prop := x=a ∨ x= -a

lemma equal_floor {a b x y : Space} (hx : signedEdge x a) (hy : signedEdge y b) :
    floorValue x y = floorValue a b := by
  have h (m n k : Space) (t : signedEdge m n) : floorValue m k = floorValue n k := by
    rcases t with rfl | rfl
    · rfl
    · exact flip_floor n k
  rw [h x a y hx,swap_floor,h y b a hy,swap_floor]

/-- The columns may occur in either face order and with either orientation. -/
def hasFace (p : Cols) (a b : Space) : Prop :=
  let oriented (x y : Space) := signedEdge x a ∧ signedEdge y b ∨
    signedEdge x b ∧ signedEdge y a
  oriented p.a p.b ∨ oriented p.b p.c ∨ oriented p.c p.a

theorem bound_at_face (p : Cols) {a b : Space} (nz : p.volume ≠ 0) (h : p.hasFace a b) :
    floorValue a b ≤ p.condition := by
  have f (x y : Space) (ht : signedEdge x a ∧ signedEdge y b ∨
      signedEdge x b ∧ signedEdge y a) (u : floorValue x y ≤ p.condition) :
      floorValue a b ≤ p.condition := by
    rcases ht with ⟨r,s⟩ | ⟨r,s⟩
    · rwa [equal_floor r s] at u
    · rwa [equal_floor r s,swap_floor] at u
  obtain ⟨h1,h2,h3⟩ := p.all_faces nz
  rcases h with h|h|h
  · exact f _ _ h h1
  · exact f _ _ h h2
  · exact f _ _ h h3

/- Rows 2,6,7 of S08/boundary.json in the companion extension. -/
def row2 : Space := ![-382210/2929223,22940/2929223,-39230/2929223]
def row6 : Space := ![-25/267,-10/801,-5/801]
def row7 : Space := ![115,10,5]

lemma s08_floor :
    1599 < floorValue (row2-row6) (row7-row6) := by
  let a := row2-row6
  let b := row7-row6
  have third (r s t : ℝ) (z : Fin 0 → ℝ) :
      Matrix.vecCons r (Matrix.vecCons s (Matrix.vecCons t z)) 2 = t := rfl
  have e : euclid a ^ 2 + euclid b ^ 2 = 73614213199483789948750/5505159461747910129 := by
    rw [euclid_sq,euclid_sq]
    norm_num [a,b,row2,row6,row7,third]
  have g : euclid (cross a b) ^ 2 = 1583543828087000000/203894794879552227 := by
    rw [euclid_sq]
    norm_num [a,b,row2,row6,row7,cross,third]
  have hh : 0 < euclid (cross a b) :=
    lt_of_le_of_ne (euclid_nn _) (by intro h; rw [←h] at g; norm_num at g)
  have hh' : euclid (cross a b) < 2787/1000 := by
    nlinarith only [g]
  change 1599 < (1+(euclid a ^ 2+euclid b ^ 2)/euclid (cross a b))/3
  rw [e]
  have h : 4796 < (73614213199483789948750/5505159461747910129)/euclid (cross a b) := by
    apply (lt_div_iff₀ hh).mpr
    linarith only [hh']
  linarith only [h]

theorem s08_corner (p : Cols) (nz : p.volume ≠ 0)
    (h : p.hasFace (row2-row6) (row7-row6)) : 1599 < p.condition :=
  s08_floor.trans_le (p.bound_at_face nz h)

end
end HexMesh.Cone.Trilinear.Shape.Cols

#print axioms HexMesh.Cone.Trilinear.Shape.Cols.bound_at_face
#print axioms HexMesh.Cone.Trilinear.Shape.Cols.s08_corner

namespace HexMesh.Cone.Trilinear.Shape.Cols
noncomputable section
set_option maxHeartbeats 3200000

lemma self_dot (x : Space) : dot x x = euclid x ^ 2 := by
  rw [euclid_sq]
  simp [dot,sq]

lemma area_square (x y : Space) :
    euclid (cross x y)^2 = euclid x ^ 2 * euclid y ^ 2 - dot x y ^ 2 := by
  rw [euclid_sq,euclid_sq,euclid_sq]
  simp [cross,dot]
  ring

/-- The best completion is attained by a normal vector of squared length
equal to the parallelogram area. No neighboring cells are constrained here. -/
theorem normal_corner (p : Cols) (nz : p.volume ≠ 0)
    (ha : dot p.a p.c = 0) (hb : dot p.b p.c = 0)
    (hc : euclid p.c ^ 2 = euclid p.co.c) :
    p.condition = floorValue p.a p.b := by
  have hv := abs_pos.mpr nz
  have hl := abs_dot p.co.c p.c
  rw [p.dual.2.2.2.2.2.2.2.2] at hl
  have hn : 0 < euclid p.co.c :=
    pos_of_mul_pos_left (hv.trans_le hl) (euclid_nn _)
  have co_a : euclid p.co.a ^ 2 = euclid p.b ^ 2 * euclid p.co.c := by
    change euclid (cross p.b p.c) ^ 2 = _
    rw [area_square,hb,hc]
    ring
  have co_b : euclid p.co.b ^ 2 = euclid p.a ^ 2 * euclid p.co.c := by
    change euclid (cross p.c p.a) ^ 2 = _
    rw [adjNorm,area_square,ha,hc]
    ring
  have co_ortho : dot p.co.c p.co.c * dot p.c p.c - dot p.co.c p.c ^ 2 =
      (dot p.a p.c)^2 * dot p.b p.b + (dot p.b p.c)^2 * dot p.a p.a -
      2 * dot p.a p.c * dot p.b p.c * dot p.a p.b := by
    simp [dot,co,cross]
    ring
  rw [ha,hb,p.dual.2.2.2.2.2.2.2.2,self_dot,self_dot,hc] at co_ortho
  have det : p.volume ^ 2 = euclid p.co.c ^ 3 := by linarith only [co_ortho]
  have f : p.fro ^ 2 = euclid p.a ^ 2 + euclid p.b ^ 2 + euclid p.co.c := by
    rw [fro_sq,pairing,self_dot,self_dot,self_dot,hc]
  have g : p.co.fro ^ 2 = (euclid p.a ^ 2 + euclid p.b ^ 2 + euclid p.co.c) *
      euclid p.co.c := by
    rw [fro_sq,pairing,self_dot,self_dot,self_dot,co_a,co_b]
    ring
  change p.fro*p.co.fro/(3*|p.volume|) =
    (1+(euclid p.a ^ 2 + euclid p.b ^ 2) / euclid p.co.c) / 3
  apply (sq_eq_sq₀ (div_nonneg (mul_nonneg p.fro_nn p.co.fro_nn) (by positivity))
    (by positivity)).mp
  rw [div_pow,mul_pow,f,g,mul_pow,sq_abs,det]
  field_simp
  ring

theorem optimal_completion (a b : Space) (h : 0 < euclid (cross a b)) :
    ∃ c : Space, 0 < (Cols.mk a b c).volume ∧
      (Cols.mk a b c).condition = floorValue a b := by
  let w := cross a b
  let t := Real.sqrt (euclid w)
  let c := t⁻¹ • w
  let p : Cols := ⟨a,b,c⟩
  have hw : 0 < euclid w := h
  have ht : 0 < t := Real.sqrt_pos.mpr hw
  have ht2 : t^2 = euclid w := Real.sq_sqrt hw.le
  have v : 0 < p.volume := by
    rw [←p.dual.2.2.2.2.2.2.2.2]
    change 0 < dot w (t⁻¹ • w)
    have e : dot w (t⁻¹ • w) = t⁻¹ * dot w w := by
      simp [dot]
      ring
    rw [e,self_dot]
    positivity
  refine ⟨c,v,p.normal_corner v.ne' ?_ ?_ ?_⟩
  · simp [p,c,dot,w,cross]
    ring
  · simp [p,c,dot,w,cross]
    ring
  · change euclid (t⁻¹ • w) ^ 2 = euclid w
    rw [scaled_norm,mul_pow,sq_abs,inv_pow,ht2]
    field_simp

end
end HexMesh.Cone.Trilinear.Shape.Cols

#print axioms HexMesh.Cone.Trilinear.Shape.Cols.normal_corner
#print axioms HexMesh.Cone.Trilinear.Shape.Cols.optimal_completion
