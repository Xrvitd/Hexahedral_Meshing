import Cone.Circulation
namespace HexMesh.Cone.Collar.Redraw
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep
set_option maxHeartbeats 2300000
set_option maxRecDepth 3800

def adjusted (a w u : Chain) (z : Index → ℝ) : Chain :=
  fun i => a i + z i • (u i - w i)

lemma adjust_edge {a b w v u y : H} {r t z h k : ℝ}
    (e : w + h • y = r • v + k • u) (eq : 1+h=r+k)
    (d : ScaleEdge w v a b t) :
    ScaleEdge u y (a+z • (u-w)) (b+shift r t z • (y-v)) (t+(z-t)*(r-h)) := by
  have q : r • (y-v) - (u-w) = (r-h) • (y-u) := by
    funext j
    have v0 := congrFun e j
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at v0 ⊢
    linear_combination v0 - (u j)*eq
  unfold ScaleEdge at d ⊢
  funext j
  have d0 := congrFun d j
  have q0 := congrFun q j
  simp only [shift,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at d0 q0 ⊢
  linear_combination d0 + (z-t)*q0

theorem corrected {a w u : Chain} {l : FormH} {r t : Index → ℝ}
    (lw : ∀ i, l (w i) = 1) (lu : ∀ i, l (u i) = 1)
    (e : Coeff w u r) (c : Coherent w a t) (s : Solvable r t) :
    ∃ z y, Coherent u (adjusted a w u z) y := by
  obtain ⟨z,cl⟩ := (closes_iff _ _).mpr s
  have one (i : Index) : ∃ x, ScaleEdge (u i) (u (i+1)) (adjusted a w u z i)
      (adjusted a w u z (i+1)) x := by
    obtain ⟨h,k,_,_,v⟩ := e i
    have q := congrArg l v
    simp only [map_add,map_smul,smul_eq_mul,lu,lw,mul_one] at q
    simp only [adjusted,cl i]
    exact ⟨_,adjust_edge v q (c i)⟩
  choose y hy using one
  exact ⟨z,y,hy⟩

lemma adjusted_parallel (a w u : Chain) (z : Index → ℝ) (i : Index) :
    ScaleEdge (w i) (u i) (a i) (adjusted a w u z i) (z i) := by
  simp [adjusted,ScaleEdge]

lemma diagonal_pair {a b x y : H} {s : ℝ}
    (p : 0 < s) (e : ScaleEdge a b x y s) : Diag a b y x := by
  refine ⟨s,s,1,1,p,p,zero_lt_one,zero_lt_one,?_⟩
  unfold ScaleEdge at e
  rw [smul_sub] at e
  rw [one_smul,one_smul,add_comm (s • a),sub_eq_sub_iff_add_eq_add.mp e]

def draft (w a : Chain) (L : H) (e : ℝ) : Chain := fun i => w i - e • a i + L

lemma advance {a b x y : H} {s : ℝ} (q : ScaleEdge a b x y s) (L : H) (e : ℝ) :
    ScaleEdge a b (a-e • x+L) (b-e • y+L) (1-e*s) := by
  unfold ScaleEdge at q ⊢
  rw [sub_smul,one_smul,mul_smul,←q,smul_sub]; abel

lemma transfer {a b x y : H} {s : ℝ} (q : ScaleEdge a b x y s)
    (ps : 0 < s) (L : H) (e : ℝ) :
    ScaleEdge x y (a-e • x+L) (b-e • y+L) (s⁻¹-e) := by
  unfold ScaleEdge at q ⊢
  rw [sub_smul,q,inv_smul_smul₀ ps.ne',←q,smul_sub]; abel

lemma upright (w a L : H) {e : ℝ} (pe : 0 < e) :
    Diag a w (w-e • a+L) (w-e • a+(2:ℝ) • L) := by
  refine ⟨e,1,2,1,pe,by norm_num,by norm_num,by norm_num,?_⟩
  rw [two_smul,one_smul,one_smul,two_smul]; abel

#print axioms corrected
end
end HexMesh.Cone.Collar.Redraw
