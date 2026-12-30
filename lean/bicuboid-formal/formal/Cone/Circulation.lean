import Cone.Shared
namespace HexMesh.Cone.Collar.Redraw
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep
set_option maxHeartbeats 2300000
set_option maxRecDepth 3800

abbrev Index := Fin 4
abbrev Chain := Index → H

/-- One pair of parallel edges in the chart where the two end planes are parallel. -/
def ScaleEdge (a b x y : H) (s : ℝ) := y - x = s • (b-a)
def Coherent (w a : Chain) (s : Index → ℝ) :=
  ∀ i, ScaleEdge (w i) (w (i+1)) (a i) (a (i+1)) (s i)

lemma scale_pos {a b x y : H} (q : Diag a b y x) {l m : FormH}
    (la : l a = 1) (lb : l b = 1) (lx : l x = 0) (ly : l y = 0)
    (ma : m a = 0) (mb : m b = 0) (mx : m x = 1) (my : m y = 1) :
    ∃ r : ℝ, 0 < r ∧ ScaleEdge a b x y r := by
  obtain ⟨i,j,k,h,pi,pj,pk,ph,u⟩ := q
  have e := congrArg l u
  have f := congrArg m u
  simp only [map_add,map_smul,smul_eq_mul,la,lb,lx,ly,ma,mb,mx,my,mul_zero,
    mul_one,add_zero,zero_add] at e f
  subst j; subst h
  refine ⟨i/k,div_pos pi pk,?_⟩
  have v : k • (y-x) = i • (b-a) := by
    rw [smul_sub,smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (k • y)];exact u)
  unfold ScaleEdge
  rw [div_eq_inv_mul,←smul_smul,←v,inv_smul_smul₀ pk.ne']

/-- The ratio on the outer edge is enough to transport an offset to the other end. -/
def Coeff (w u : Chain) (r : Index → ℝ) :=
  ∀ i, ∃ h k : ℝ, 0 < h ∧ 0 < k ∧
   w i + h • u (i+1) = r i • w (i+1) + k • u i

lemma coeffs {w u : Chain} (q : ∀ i : Index, Diag (w i) (w (i+1)) (u (i+1)) (u i)) :
    ∃ r, (∀ i, 0 < r i) ∧ Coeff w u r := by
  have aux (i : Index) : ∃ r : ℝ, 0 < r ∧ ∃ h k : ℝ, 0 < h ∧ 0 < k ∧
      w i + h • u (i+1) = r • w (i+1) + k • u i := by
    obtain ⟨a,b,c,d,A,B,C,D,g⟩ := q i
    refine ⟨a⁻¹*b,mul_pos (inv_pos.mpr A) B,a⁻¹*c,a⁻¹*d,
      mul_pos (inv_pos.mpr A) C,mul_pos (inv_pos.mpr A) D,?_⟩
    have h := congrArg (fun v : H => a⁻¹ • v) g
    simpa only [smul_add,smul_smul,inv_mul_cancel₀ A.ne',one_smul] using h
  choose r hr z using aux
  exact ⟨r,hr,z⟩

def shift (r t z : ℝ) := t+r*(z-t)
def Closes (r t z : Index → ℝ) :=
  ∀ i, z (i+1) = shift (r i) (t i) (z i)

def circuit (r t : Index → ℝ) (x : ℝ) :=
  shift (r 3) (t 3) (shift (r 2) (t 2) (shift (r 1) (t 1) (shift (r 0) (t 0) x)))
def factor (r : Index → ℝ) := r 0*r 1*r 2*r 3
def Solvable (r t : Index → ℝ) := factor r ≠ 1 ∨ circuit r t 0 = 0

lemma fixed (r t : Index → ℝ) (x : ℝ) :
    circuit r t x = factor r*x + circuit r t 0 := by
  simp only [circuit,factor,shift]; ring

theorem closes_iff (r t : Index → ℝ) : (∃ z, Closes r t z) ↔ Solvable r t := by
  constructor
  · rintro ⟨z,h⟩
    have k : circuit r t (z 0) = z 0 := by
      unfold circuit
      rw [←h 0,show (0+1:Index)=1 by decide,←h 1,show (1+1:Index)=2 by decide,←h 2,
        show (2+1:Index)=3 by decide,←h 3]
      rfl
    rw [fixed] at k
    by_cases e : factor r = 1
    · exact .inr (by rw [e,one_mul] at k;linarith)
    · exact .inl e
  · intro h
    obtain ⟨x,hx⟩ : ∃ x, circuit r t x = x := by
      rcases h with h|h
      · refine ⟨circuit r t 0/(1-factor r),?_⟩
        rw [fixed]
        field_simp [sub_ne_zero.mpr (Ne.symm h)]
        ring
      · exact ⟨0,h⟩
    let a := shift (r 0) (t 0) x
    let b := shift (r 1) (t 1) a
    let c := shift (r 2) (t 2) b
    refine ⟨![x,a,b,c],?_⟩
    intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact hx.symm
end
end HexMesh.Cone.Collar.Redraw
