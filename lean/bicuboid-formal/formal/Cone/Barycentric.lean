import Cone.PyramidShape

/-! A geometric interface consists of actual convex quadrilaterals given by
    polynomial barycentric triples on its three physical corners. -/
namespace HexMesh.Cone
noncomputable section
open Set Proj

def Args.vec (u : Args) (a : R) : H := ![u.eval a.x,u.eval a.y,u.eval a.z,u.eval a.w]

structure Weight where
  a : P
  b : P
  c : P
  deriving DecidableEq, Inhabited

structure Triangle (T : Type) where
  a : T
  b : T
  c : T

structure Weighted where
  point : Space
  mass : Scale

def Weighted.lift (w : Weighted) := w.mass.val • hom w.point

abbrev Triple := Triangle Weighted
abbrev Model := Triangle R
abbrev Code := List Weight
abbrev Recipe := List Code

namespace Triangle
def pt (t : Triple) (u : Args) (w : Weight) := dropH
    ((u.eval w.a) • t.a.lift + (u.eval w.b) • t.b.lift + (u.eval w.c) • t.c.lift)

def tile (t : Triple) (u : Args) (q : Code) : Set Space := convexHull ℝ (t.pt u '' {w | w ∈ q})
def patch (t : Triple) (u : Args) (r : Recipe) := t.tile u '' {q | q ∈ r}
def face (t : Triple) := convexHull ℝ ({t.a.point,t.b.point,t.c.point} : Set Space)

def realizes (r : Model) (u : Args) (L : Chart) (t : Triple) : Prop :=
  ∃ d : Scale, L (u.vec r.a) = d.val • t.a.lift ∧
    L (u.vec r.b) = d.val • t.b.lift ∧ L (u.vec r.c) = d.val • t.c.lift

def joint (a b c : P) (w : Weight) : P :=
  combine (combine (times w.a a) (times w.b b)) (times w.c c)

def row (r : Model) (w : Weight) : R :=
  ⟨joint r.a.x r.b.x r.c.x w,joint r.a.y r.b.y r.c.y w,
   joint r.a.z r.b.z r.c.z w,joint r.a.w r.b.w r.c.w w⟩
end Triangle

def agreePair (a b p q : P) := zero (minus (times a q) (times b p))
def agree (v w : R) : Prop :=
  pos v.w = true ∧ pos w.w = true ∧ agreePair v.x w.x v.w w.w = true ∧
  agreePair v.y w.y v.w w.w = true ∧ agreePair v.z w.z v.w w.w = true
instance (v w : R) : Decidable (agree v w) := by unfold agree; infer_instance

lemma agree_eq (u : Args) (v w : R) (h : agree v w) : u.point v = u.point w := by
  have eq (a b : P) (e : agreePair a b v.w w.w = true) :
      u.eval a / u.eval v.w = u.eval b / u.eval w.w := by
    rw [div_eq_div_iff (u.positive h.1).ne' (u.positive h.2.1).ne']
    have z := u.vanish e
    simp only [Args.eval_minus,Args.eval_times] at z
    exact sub_eq_zero.mp z
  simp only [Args.point,eq _ _ h.2.2.1,eq _ _ h.2.2.2.1,eq _ _ h.2.2.2.2]

lemma act_vec (u : Args) (L : Chart) (v : R) (hp : pos v.w = true) :
    act L (u.point v) = dropH (L (u.vec v)) := by
  have h : 0 < u.vec v 3 := u.positive hp
  have eq : u.point v = dropH (u.vec v) := by
    funext i
    fin_cases i <;> rfl
  rw [eq,act,hom_drop h,map_smul,drop_scale _ (inv_pos.mpr h)]

namespace Triangle
lemma vec_row (u : Args) (r : Model) (w : Weight) :
    u.vec (r.row w) = (u.eval w.a) • u.vec r.a + (u.eval w.b) • u.vec r.b + (u.eval w.c) • u.vec r.c := by
  funext i
  fin_cases i <;> simp [Args.vec,row,joint]

lemma realize_pt {r : Model} {u : Args} {L : Chart} {t : Triple} (h : r.realizes u L t)
    {v : R} {w : Weight} (e : agree v (r.row w)) : act L (u.point v) = t.pt u w := by
  obtain ⟨d,a,b,c⟩ := h
  rw [agree_eq u _ _ e,act_vec u L _ e.2.1,vec_row,map_add,map_add,
    map_smul,map_smul,map_smul,a,b,c]
  unfold pt
  rw [smul_comm _ d.val,smul_comm (u.eval w.b) d.val,smul_comm (u.eval w.c) d.val,
      ← smul_add,← smul_add,drop_scale _ d.pos]
end Triangle
end
end HexMesh.Cone
