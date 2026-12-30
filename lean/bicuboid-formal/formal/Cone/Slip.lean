import Cone.Fragment

namespace HexMesh.Cone
open Proj
noncomputable section

/-- One port, in a specified cyclic order, with an orientation coefficient. -/
structure Leaf (X : Type) where
  sign : ℤ
  a : X
  b : X
  c : X
  d : X

def Leaf.read {X : Type} (l : Leaf X) (loc : X → H) (e : Test) :=
  l.sign * e.quad (dropH (loc l.a)) (dropH (loc l.b)) (dropH (loc l.c)) (dropH (loc l.d))

def emit {X : Type} (loc : X → H) (e : Test) (s : List (Leaf X)) :=
  (s.map (fun l => l.read loc e)).sum

def imageRow (u : Args) (L : Chart) (r : R) := L (u.vec r)
structure Start (n : ℕ) where
  i : Fin n
  a : Corner
  rev : Bool

def across (c : Corner) (i : Axis) := changeBit (changeBit c (after i)) (before i)
def nextBit (c : Corner) (i : Axis) (r : Bool) := changeBit c (if r then before i else after i)
def nextSign (c : Corner) (r : Bool) := if r then -parity c else parity c

lemma set_side (c : Corner) (s : Side) (h : OnSide c s) (r : Bool) :
    {q | OnSide q s} =
    ({c,nextBit c s.1 r,across c s.1,nextBit c s.1 (!r)} : Set Corner) := by
  have g : ∀ c : Corner, ∀ s : Side, OnSide c s → ∀ r : Bool, ∀ q : Corner,
      OnSide q s ↔ q = c ∨ q = nextBit c s.1 r ∨ q = across c s.1 ∨ q = nextBit c s.1 (!r) := by
    decide +kernel
  ext q
  exact g c s h r q

lemma ordered_wall {v : Corner → Space} {f : Walls} (h : Supports f v)
    (e : Test) (c : Corner) (s : Side) (hs : OnSide c s) (r : Bool) :
    e.wall v f s = sgn (jac f c) * (nextSign c r *
      e.quad (v c) (v (nextBit c s.1 r)) (v (across c s.1)) (v (nextBit c s.1 (!r)))) := by
  have equality : sector v s = convexHull ℝ ({v c,v (nextBit c s.1 r), v (across c s.1),
      v (nextBit c s.1 (!r))} : Set Space) := by
    unfold sector part
    rw [set_side c s hs r]
    simp only [Set.image_insert_eq,Set.image_singleton]
  have inv : sgn (vol (hom (v c)) (hom (v (nextBit c s.1 r)))
      (hom (v (nextBit c s.1 (!r)))) (hom e.eye)) =
      nextSign c r * sgn (jac f c) * sgn (val (inward f s) e.eye) := by
    have t := h.signAt c s.1 e.eye
    rw [show orth f c s.1 = inward f s from congrArg (inward f) (Prod.ext rfl hs)] at t
    cases r
    · exact t
    · have sym (a b d x : H) : vol a b d x = -vol a d b x := by
        simp only [vol,four,det3]; ring
      simp only [nextBit,nextSign,↓reduceIte,Bool.not_true,Bool.false_eq_true]
      rw [sym,sgn_minus,t]; ring
  have sq : nextSign c r * nextSign c r = 1 := by
    cases r <;> simp [nextSign,parity_sq]
  rw [Test.wall,equality,Test.quad,inv]
  calc
    _ = (nextSign c r * nextSign c r) * (sgn (jac f c) * sgn (jac f c)) *
        (e.w (convexHull ℝ ({v c,v (nextBit c s.1 r),v (across c s.1),v (nextBit c s.1 (!r))} : Set Space))
          * sgn (val (inward f s) e.eye)) := by rw [sq,sgn_sq (h.jac_ne c),one_mul,one_mul]
    _ = _ := by ring

namespace Table
variable (d : Table)
def follows (z : Start d.b) (l : Leaf R) : Prop :=
  let q := d.skin z.i
  let s := q.2.1
  let w := d.v q.1
  OnSide z.a s ∧ nextSign z.a z.rev = l.sign ∧
    agree (w z.a) l.a ∧ agree (w (nextBit z.a s.1 z.rev)) l.b ∧
    agree (w (across z.a s.1)) l.c ∧ agree (w (nextBit z.a s.1 (!z.rev))) l.d

instance (z : Start d.b) (l : Leaf R) : Decidable (d.follows z l) := by
  unfold follows; dsimp only; infer_instance

def ports (k : List (Start d.b)) (b : List (Leaf R)) :=
  (k.map Start.i).Perm (List.ofFn (fun i : Fin d.b => i)) ∧ List.Forall₂ d.follows k b

instance (k : List (Start d.b)) (b : List (Leaf R)) : Decidable (d.ports k b) := by
  unfold ports; infer_instance

variable {d} {u : Args} {L : Chart}
lemma read_one (h : d.Valid) (p : d.Safe u L) (e : Test)
    {z : Start d.b} {l : Leaf R} (w : d.follows z l) :
    d.flow u L e (entry h z.i) = chirality L * l.read (imageRow u L) e := by
  let i := (entry h z.i).1
  let s := (entry h z.i).2
  have loc (c : Corner) (r : R) (eq : agree (d.v i.val c) r) :
      d.mapV u L i c = dropH (imageRow u L r) := by
    change act L (u.point (d.v i.val c)) = _
    rw [agree_eq u _ _ eq,act_vec u L _ eq.2.1]
    rfl
  obtain ⟨hs,he,ha,hb,hc,hd⟩ := w
  change e.wall (d.mapV u L i) (d.mapF u L i) s = _
  rw [ordered_wall (d.physical h p i).walls e z.a s hs z.rev,d.sign h p,he,
    loc z.a l.a ha,loc (nextBit z.a s.1 z.rev) l.b hb,loc (across z.a s.1) l.c hc,
    loc (nextBit z.a s.1 (!z.rev)) l.d hd]
  rfl

theorem read_ports (h : d.Valid) (p : d.Safe u L) (e : Test)
    {k : List (Start d.b)} {b : List (Leaf R)} (w : d.ports k b) :
    current (d.mapV u L) (d.mapF u L) e = chirality L * emit (imageRow u L) e b := by
  have sum := (w.1.map (fun j => d.flow u L e (entry h j))).sum_eq
  rw [List.map_ofFn,List.sum_ofFn,List.map_map] at sum
  rw [d.rim_current h p e]
  refine sum.symm.trans ?_
  have link := w.2
  clear w sum
  induction link with
  | nil => simp [emit]
  | cons rel _ ih =>
    simp only [List.map_cons,List.sum_cons,Function.comp_apply,emit] at ih ⊢
    rw [read_one h p e rel,ih,mul_add]
end Table
end
end HexMesh.Cone
