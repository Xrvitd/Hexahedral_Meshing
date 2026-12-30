import Cone.Real
namespace HexMesh.Cone

structure Guide where
  n : ℕ
  m : ℕ
  i : ℕ
  sample : R
  witness : ℕ → Side ⊕ R

namespace Table
variable (d : Table) (g : Guide)
def rules : Prop :=
  g.i < d.n ∧ g.m > 0 ∧ pos g.sample.w = true ∧
  (∀ k : Fin g.m, pos (dot (d.plane k.val) g.sample) = true) ∧
  (∀ j : Fin d.b, (d.skin j.val).2.2 < g.m)

def inside (j : ℕ) : Prop :=
  pos (d.pts j).w = true ∧ ∀ k : Fin g.m, weak (dot (d.plane k.val) (d.pts j)) = true

def special (j : ℕ) : Prop :=
  (∀ c, (d.box j).atCorner c < g.n) ∧
  if j = g.i then ∀ s, pos (dot (d.w j s) g.sample) = true
  else match g.witness j with
    | .inl s => pos (neg (dot (d.w j s) g.sample)) = true
    | .inr p => pos (neg (dot p g.sample)) = true ∧ ∀ c, weak (dot p (d.v j c)) = true

instance : Decidable (d.rules g) := by unfold rules; infer_instance
instance (j : ℕ) : Decidable (d.inside g j) := by unfold inside; infer_instance
instance (j : ℕ) : Decidable (d.special g j) := by
  unfold special
  refine @instDecidableAnd _ _ ?_ ?_
  · infer_instance
  · split
    · infer_instance
    · cases g.witness j <;> infer_instance

def alt (u : Bool) := if u then d.inside g else d.special g
instance (u : Bool) (j : ℕ) : Decidable (d.alt g u j) := by
  cases u
  · exact (inferInstance : Decidable (d.special g j))
  · exact (inferInstance : Decidable (d.inside g j))

def Slice (u : Bool) (a n : ℕ) := ∀ j : Fin n, d.alt g u (a+j.val)
instance (u : Bool) (a n : ℕ) : Decidable (d.Slice g u a n) := by unfold Slice; infer_instance

lemma paste {d : Table} {g : Guide} {u : Bool} {a n m : ℕ} (h : d.Slice g u a n) (k : d.Slice g u (a+n) m) :
    d.Slice g u a (n+m) := by
  intro j
  by_cases e : j.val < n
  · exact h ⟨j.val,e⟩
  · have r := k ⟨j.val-n,by omega⟩
    change d.alt g u (a+n+(j.val-n)) at r
    rwa [show a+n+(j.val-n)=a+j.val by omega] at r

def Placed : Prop :=
  d.rules g ∧ (∀ i : Fin g.n, d.inside g i.val) ∧ (∀ i : d.Id, d.special g i.val)

lemma make_placed (h : d.rules g) (p : d.Slice g true 0 g.n) (q : d.Slice g false 0 d.n) :
    d.Placed g := by
  refine ⟨h,fun i => ?_,fun i => ?_⟩
  · have v := p i
    rw [zero_add] at v
    exact v
  · have v := q i
    rw [zero_add] at v
    exact v
end Table
end HexMesh.Cone
