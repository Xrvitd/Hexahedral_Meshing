import Cone.CrownBound
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}

/-- Nonnegative on the cone spanned by a convex quadrilateral.
    The side tests are homogeneous, so this covers points at infinity too. -/
lemma cone_quad (f : Roof) (lv : Level f m) {r s t u : FormH}
    (plane : m X = 0)
    (r0 : r f.A = 0) (r1 : r f.B = 0) (r3 : 0 < r f.D)
    (s1 : s f.B = 0) (s2 : s f.C = 0) (s0 : 0 < s f.A)
    (t2 : t f.C = 0) (t3 : t f.D = 0) (t0 : 0 < t f.A)
    (u3 : u f.D = 0) (u0 : u f.A = 0) (u1 : 0 < u f.B)
    (rx : 0 ≤ r X) (sx : 0 ≤ s X) (tx : 0 ≤ t X) (ux : 0 ≤ u X)
    (a : 0 ≤ l f.A) (b : 0 ≤ l f.B) (c : 0 ≤ l f.C) (d : 0 ≤ l f.D) :
    0 ≤ l X := by
  obtain ⟨i,j,k,w,eq⟩ := expand4 f.nz X
  have z : w=0 := by
    simpa only [eq,map_add,map_smul,smul_eq_mul,lv.a0,lv.b0,lv.d0,lv.x1,mul_zero,
      zero_add,mul_one] using plane
  have sd : s f.D=s f.A := by simpa [s1,s2] using (congrArg s f.top).symm
  have tb : t f.B=t f.A := by simpa [t2,t3] using (congrArg t f.top).symm
  rw [z,zero_smul,add_zero] at eq
  simp only [eq,map_add,map_smul,smul_eq_mul,r0,r1,s1,sd,t3,tb,u3,u0,mul_zero,
    add_zero,zero_add,←add_mul] at rx sx tx ux
  have pk := nonneg_of_mul_nonneg_left rx r3
  have pj := nonneg_of_mul_nonneg_left ux u1
  rcases le_total 0 i with v|v
  · rw [eq,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    exact add_nonneg (add_nonneg (mul_nonneg v a) (mul_nonneg pj b)) (mul_nonneg pk d)
  have y := nonneg_of_mul_nonneg_left sx s0
  have z' := nonneg_of_mul_nonneg_left tx t0
  have e : l f.A + l f.C = l f.B + l f.D := by simpa only [map_add] using congrArg l f.top
  simp only [eq,map_add,map_smul,smul_eq_mul]
  nlinarith only [mul_nonneg (neg_nonneg.mpr v) c,mul_nonneg y d,mul_nonneg z' b,
    congrArg (fun x : ℝ => i*x) e]

def AtEdge (p : Positions) (f : FormH) : Prop :=
  (f (hom (p 4))=0 ∨ f (hom (p 6))=0) ∧
  (f (hom (p 5))=0 ∨ f (hom (p 7))=0)
def TestSide (p : Positions) (V : H) : Prop :=
  ∀ f : FormH, (∀ i, 0 ≤ f (hom (p i))) → AtEdge p f → 0 ≤ f V

lemma TestSide.swap (h : TestSide p X) : TestSide (swapEnds p) X := by
  intro f u a
  apply h
  · intro i;fin_cases i
    · exact u 10
    · exact u 11
    · exact u 8
    · exact u 9
    · exact u 6
    · exact u 7
    · exact u 4
    · exact u 5
    · exact u 2
    · exact u 3
    · exact u 0
    · exact u 1
  · exact ⟨a.1.symm,a.2.symm⟩

lemma onEdge {i : Index} (a : n (hom (p (wi i)))=0)
    (b : n (hom (p (wi (i+1))))=0) : AtEdge p n := by
  fin_cases i
  · exact ⟨.inr b,.inr a⟩
  · exact ⟨.inr a,.inl b⟩
  · exact ⟨.inl b,.inl a⟩
  · exact ⟨.inl a,.inr b⟩
end
end HexMesh.Cone.Collar.Window
