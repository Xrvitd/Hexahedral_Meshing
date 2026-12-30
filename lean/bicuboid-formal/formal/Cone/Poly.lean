import Geometry
import Mathlib.Data.Nat.Factorization.Basic

/-! Integer polynomials for an eight-parameter certificate. No evaluator is trusted:
    the check is by kernel reduction over lists of integer monomials. -/
namespace HexMesh.Cone
/-- The exponent of the j-th variable is the multiplicity of prime j
in (code+1). Multiplication of the codes plus one adds these exponents. -/
structure Term where
  code : ℕ
  k : ℤ
  deriving Inhabited, DecidableEq

abbrev P := List Term

def K (d : ℤ) : P := [⟨0,d⟩]

/-- A single step of merge on ascending keys. The arithmetic semantics
below do not depend on the input lists being sorted. -/
def put (a : Term) (more : P → P) : P → P
  | [] => a :: more []
  | b::q => if a.code < b.code then a :: more (b::q)
    else if a.code == b.code then ⟨a.code,a.k+b.k⟩ :: more q
    else b :: put a more q

def combine : P → P → P
  | [] => id
  | a::p => put a (combine p)

def atom (t u : Term) : Term := ⟨(t.code+1)*(u.code+1)-1,t.k*u.k⟩

def distribute (t : Term) : P → P
  | [] => []
  | u::r => atom t u :: distribute t r

def times : P → P → P
  | [], _ => []
  | t::r,q => combine (distribute t q) (times r q)

def neg (p : P) := p.map (fun t => {t with k := -t.k})
def minus (p q : P) := combine p (neg q)
def zero (p : P) := p.all (fun t => t.k == 0)
def weak (p : P) := p.all (fun t => decide (0 ≤ t.k))
def pos (p : P) := weak p && !zero p

noncomputable section
structure Scale where
  val : ℝ
  pos : 0 < val

def Scale.unit : Scale := ⟨1,zero_lt_one⟩
def Scale.prod (s t : Scale) : Scale := ⟨s.val*t.val,mul_pos s.pos t.pos⟩
def Scale.ratio (s t : Scale) : Scale := ⟨s.val/t.val,div_pos s.pos t.pos⟩

structure Args where
  k : Scale
  s : Scale
  y : Scale
  n : Scale
  m : Scale
  j : Scale
  z : Scale
  t : Scale

def unitArgs : Args := ⟨.unit,.unit,.unit,.unit,.unit,.unit,.unit,.unit⟩

namespace Args
variable (u : Args)
def factor (c : ℕ) : ℝ :=
  let f := (c+1).factorization
  u.k.val^(f 2) * u.s.val^(f 3) * u.y.val^(f 5) * u.n.val^(f 7) *
  u.m.val^(f 11) * u.j.val^(f 13) * u.z.val^(f 17) * u.t.val^(f 19)

@[simp] lemma factor_zero : u.factor 0 = 1 := by simp [factor]
lemma factor_pos (c : ℕ) : 0 < u.factor c := by
  unfold factor
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (pow_pos u.k.pos _) (pow_pos u.s.pos _)) (pow_pos u.y.pos _)) (pow_pos u.n.pos _))
    (pow_pos u.m.pos _)) (pow_pos u.j.pos _)) (pow_pos u.z.pos _)) (pow_pos u.t.pos _)
lemma factor_product (a b : ℕ) :
    u.factor ((a+1)*(b+1)-1) = u.factor a * u.factor b := by
  have h : 1 ≤ (a+1)*(b+1) := Nat.succ_le_of_lt (by positivity)
  simp only [factor,Nat.sub_add_cancel h,Nat.factorization_mul (Nat.succ_ne_zero a) (Nat.succ_ne_zero b),
    Finsupp.add_apply,pow_add]
  ac_rfl

def mon (t : Term) : ℝ := u.factor t.code * t.k
def eval : P → ℝ
  | [] => 0
  | t::r => u.mon t + eval r
@[simp] lemma evalK (d : ℤ) : u.eval (K d) = d := by simp [eval,mon,K]
lemma eval_put (t : Term) (p : P) (more : P → P)
    (h : ∀ q, u.eval (more q) = u.eval p + u.eval q) (q : P) :
    u.eval (put t more q) = u.mon t + u.eval p + u.eval q := by
  induction q with
  | nil => simp [put,eval,h]
  | cons v r ih =>
    rw [put]
    split
    · simp [eval,h,add_assoc]
    split
    · rename_i he
      have e := eq_of_beq he
      simp [eval,mon,h,e]
      ring
    · simp [eval,ih]; ring

@[simp] lemma eval_combine (p q : P) :
    u.eval (combine p q) = u.eval p + u.eval q := by
  induction p generalizing q with
  | nil => simp [eval,combine]
  | cons v r ih =>
    rw [combine,eval]
    exact u.eval_put v r (combine r) ih q
@[simp] lemma eval_atom (t v : Term) :
    u.mon (atom t v) = u.mon t * u.mon v := by
  simp [mon,atom,factor_product]
  ring
@[simp] lemma eval_distribute (t : Term) (p : P) :
    u.eval (distribute t p) = u.mon t * u.eval p := by
  induction p with
  | nil => simp [eval,distribute]
  | cons v r ih => simp [eval,distribute,ih,mul_add]
@[simp] lemma eval_times (p q : P) :
    u.eval (times p q) = u.eval p * u.eval q := by
  induction p with
  | nil => simp [eval,times]
  | cons v r ih => simp [times,eval,ih,add_mul]
@[simp] lemma eval_neg (p : P) : u.eval (neg p) = - u.eval p := by
  induction p with
  | nil => simp [eval,neg]
  | cons v r ih => simp [eval,neg,mon] at ih ⊢; rw [ih]; ring
@[simp] lemma eval_minus (p q : P) :
    u.eval (minus p q) = u.eval p - u.eval q := by simp [minus,sub_eq_add_neg]

lemma nonneg {p : P} (h : weak p = true) : 0 ≤ u.eval p := by
  induction p with
  | nil => simp [eval]
  | cons t r ih =>
    simp only [weak,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have ha := u.factor_pos t.code
    have ht := h.1
    rw [eval]
    refine add_nonneg ?_ (ih h.2)
    unfold mon
    positivity

lemma vanish {p : P} (h : zero p = true) : u.eval p = 0 := by
  induction p with
  | nil => simp [eval]
  | cons t r ih =>
    simp only [zero,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [eval,mon,h.1,ih h.2]

lemma positive {p : P} (h : pos p = true) : 0 < u.eval p := by
  induction p with
  | nil => simp [pos,zero] at h
  | cons t r ih =>
    simp only [pos,weak,zero,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have ha := u.factor_pos t.code
    rw [eval]
    by_cases ht : t.k = 0
    · simp [ht] at h
      have ok : pos r = true := by
        simp [pos,weak,zero] at h ⊢
        exact h
      simpa [mon,ht] using (ih ok)
    · have hk : 0 < t.k := lt_of_le_of_ne h.1.1 (Ne.symm ht)
      refine add_pos_of_pos_of_nonneg ?_ (u.nonneg h.1.2)
      unfold mon
      positivity

@[simp] lemma one_code (i : ℕ) : u.eval [⟨i,1⟩] = u.factor i := by simp [eval,mon]
@[simp] lemma factor_2 : u.factor 1 = u.k.val := by
  have h : (2 : ℕ).Prime := by decide +kernel
  norm_num [factor,h.factorization,Finsupp.single_apply]
@[simp] lemma factor_3 : u.factor 2 = u.s.val := by
  have h : (3 : ℕ).Prime := by decide +kernel
  norm_num [factor,h.factorization,Finsupp.single_apply]
@[simp] lemma factor_5 : u.factor 4 = u.y.val := by
  have h : (5 : ℕ).Prime := by decide +kernel
  norm_num [factor,h.factorization,Finsupp.single_apply]
@[simp] lemma factor_7 : u.factor 6 = u.n.val := by
  have h : (7 : ℕ).Prime := by decide +kernel
  norm_num [factor,h.factorization,Finsupp.single_apply]
@[simp] lemma factor_11 : u.factor 10 = u.m.val := by
  have h : (11 : ℕ).Prime := by decide +kernel
  norm_num [factor,h.factorization,Finsupp.single_apply]
@[simp] lemma factor_13 : u.factor 12 = u.j.val := by
  have h : (13 : ℕ).Prime := by decide +kernel
  norm_num [factor,h.factorization,Finsupp.single_apply]
@[simp] lemma factor_17 : u.factor 16 = u.z.val := by
  have h : (17 : ℕ).Prime := by decide +kernel
  norm_num [factor,h.factorization,Finsupp.single_apply]
@[simp] lemma factor_19 : u.factor 18 = u.t.val := by
  have h : (19 : ℕ).Prime := by decide +kernel
  norm_num [factor,h.factorization,Finsupp.single_apply]
end Args
end
end HexMesh.Cone
