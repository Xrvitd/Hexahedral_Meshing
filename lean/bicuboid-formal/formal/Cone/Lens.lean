import Cone.ConeEdge
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


def Ray (n l : FormH) (L : H) (a w e : Space) : Prop :=
  ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ Rep (push n L (r • hom a - s • hom w)) e ∧
    (l+n) (r • hom a - s • hom w) = 0

structure Lens (p q : Positions) (o : Space) (n l : FormH) (L : H) : Prop where
  good : Admissible q o
  orig : Rep L o
  center : 0 < n (hom o)
  high : 0 < l (hom o)
  nn : ∀ i, 0 ≤ l (hom (p i))
  pos : ∀ i : Shell.Id, 4 ≤ i → 0 < n (hom (p i))
  land : ∀ i : Shell.Id, 4 ≤ i → Rep (push n L (hom (p i))) (q i)
  shift : ∀ i : Index, Ray n l L (p (ai i)) (p (wi i)) (q (ai i))

lemma ray_nn {a b c d : Space} (q : D a b c d) (hb : 0 ≤ m (hom b))
    (hc : m (hom c) = 0) (hd : 0 ≤ m (hom d)) : 0 ≤ m (hom a) := by
  obtain ⟨α,β,γ,δ,A,B,_,D',eq⟩ := q
  have t := congrArg m eq
  simp only [map_add,map_smul,smul_eq_mul,hc,mul_zero,add_zero] at t
  exact nonneg_of_mul_nonneg_right (t.symm ▸ add_nonneg (mul_nonneg B.le hb) (mul_nonneg D'.le hd)) A

lemma transfer (hn : 0 < n L) (m : FormH) (h : Rep (push n L X) x) :
    m X = push n L X 3 * carried n L m (hom x) := by
  calc
    _ = carried n L m (push n L X) := (carried_push hn m X).symm
    _ = _ := by conv => lhs; rw [h.eq,map_smul,smul_eq_mul]

lemma thrown (hn : 0 < n L) (h : Rep (push n L X) x) (z : m X = 0) :
    carried n L m (hom x) = 0 := by
  rw [transfer hn m h] at z
  exact (mul_eq_zero.mp z).resolve_left h.1.ne'

lemma lit (hn : 0 < n L) (h : Rep (push n L X) x) (z : 0 < m X) :
    0 < carried n L m (hom x) := h.from_pos (by rw [carried_push hn];exact z)

lemma neighbor (e : AtEdge p m) (i : Index) :
    m (hom (p (wi (i+1))))=0 ∨ m (hom (p (wi (i+3))))=0 := by
  fin_cases i
  · exact e.1.symm
  · exact e.2
  · exact e.1
  · exact e.2.symm

lemma wi_ge (i : Index) : (4 : Shell.Id) ≤ wi i := by fin_cases i <;> decide

lemma qwall (ad : Admissible q o) (i : Index) :
    D (q (ai i)) (q (ai (i+1))) (q (wi (i+1))) (q (wi i)) := by
  fin_cases i
  · exact (panels ad).1.xy
  · exact (panels ad).1.yz
  · exact (panels ad).1.zw
  · exact (panels ad).1.wx

variable (h : Lens p q o n l L)

lemma Lens.light (s : ∀ i, 0 ≤ m (hom (p i))) (e : AtEdge p m) (i : Index)
    (h : Lens p q o n l L) : 0 ≤ carried n L m (hom (q (ai i))) := by
  have hn := h.orig.pos h.center
  have far (j : Index) : 0 ≤ carried n L m (hom (q (wi j))) :=
    fall_nn (h.land _ (wi_ge j)) (by rw [carried_push hn];exact s _)
  have near (j : Index) (z : m (hom (p (wi j)))=0) : 0 ≤ carried n L m (hom (q (ai j))) := by
    obtain ⟨r,t,a,_,rep,_⟩ := h.shift j
    apply fall_nn rep
    rw [carried_push hn,map_sub,map_smul,map_smul,z,smul_zero,sub_zero,smul_eq_mul]
    exact mul_nonneg a.le (s _)
  rcases neighbor e i with z|z
  · exact ray_nn (qwall h.good i) (near _ z) (thrown hn (h.land _ (wi_ge _)) z) (far _)
  · have v := (qwall h.good (i+3)).rot.flip
    rw [show i+3+1=i from (by decide : ∀ i : Index, i+3+1=i) i] at v
    exact ray_nn v (near _ z) (thrown hn (h.land _ (wi_ge _)) z) (far _)

lemma Lens.test (h : Lens p q o n l L) (i : Index) (r : Rep (push n L X) (q (ai i))) :
    TestSide p X := by
  intro f s e
  rw [transfer (h.orig.pos h.center) f r]
  exact mul_nonneg r.1.le (h.light s e i)
end
end HexMesh.Cone.Collar.Window
