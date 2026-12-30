import Cone.RatioTest
import Cone.Convex

/-! Direct projection is optional at each compatible edge. Acyclicity of the two
weight graphs permits all combinations, with a single proof of assembly. -/
namespace HexMesh.Cone.Shell
namespace Adaptive
open Ratios Set
noncomputable section

variable {p : Positions} {o : Space} {Ω : Set Space} {q : Face → Shape}
def leaf (q : Face → Shape) (r w : Id → Scale) (i : Face) : Sheet :=
  let f := face i
  ⟨q i,r f.a,r f.c,w f.b,w f.d⟩

def patch (p : Positions) (o : Space) (r w : Id → Scale) (e : Test) (a b : Id) :=
  e.tri ((r a).val • hom (p a)) ((w b).val • hom (p b)) (hom o)

def outer (p : Positions) (o : Space) (r w : Id → Scale) (i : Face) (e : Test) :=
  let f := face i
  sense p o i * (footprint p e i + patch p o r w e f.c f.b -
    patch p o r w e f.c f.d + patch p o r w e f.a f.d)

def Mode.size : Mode → ℕ
  | .direct => 58
  | _ => 167

lemma price (d t : Bool) : (select d t).size = fee d := by cases d <;> cases t <;> rfl

lemma pair (e : Embedded p Ω) (v : View Ω o) (reg : ∀ i, Regular p o i) (h : Ordered p o q)
    (r w : Id → Scale) (i j : Face) (a : (face i).a = (face j).a) (b : (face i).b = (face j).b)
    (t : winding j = -winding i) (m : Mode) (ok : m = .direct → Same p i j)
    (red : (eqn q true i j m).Holds r) (blue : (eqn q false i j m).Holds w) :
    Realizes m.size (fun z => outer p o r w i z + outer p o r w j z) := by
  have nz (k : Face) : orient (q k).A (q k).B (q k).D (q k).O ≠ 0 := by
    rw [h.a,h.b,h.d,h.apex]; exact orient_nz (reg k).full
  have ai : (q i).A = (q j).A := by rw [h.a,h.a,a]
  have bi : (q i).B = (q j).B := by rw [h.b,h.b,b]
  have oi : (q i).O = (q j).O := by rw [h.apex,h.apex]
  have spin : sgn (orient (q j).A (q j).B (q j).D (q j).O) =
      -sgn (orient (q i).A (q i).B (q i).D (q i).O) := by
    simp only [h.a,h.b,h.d,h.apex]
    change sense p o j = -sense p o i
    rw [coherent e v reg j,coherent e v reg i,t,neg_mul]
  have boundary (k : Face) (z : Test) :
      sgn (orient (leaf q r w k).A (leaf q r w k).B (leaf q r w k).D (leaf q r w k).O) *
      (leaf q r w k).boundary z = outer p o r w k z := by
    simp only [Sheet.boundary,leaf,h.a,h.b,h.c,h.d,h.apex,outer,sense,footprint,patch]
  cases m with
  | direct =>
    apply ((leaf q r w i).straight (leaf q r w j) (nz i) (nz j) ai bi oi
      (congrArg r a) (congrArg w b) ((exact_test h i j).mp (ok rfl)) red blue spin).pointwise
    intro z
    rw [boundary,boundary]
  | forward =>
    apply ((leaf q r w i).joint (leaf q r w j) (nz i) (nz j) ai bi oi
      (congrArg r a) (congrArg w b) red blue spin).pointwise
    intro z
    rw [boundary,boundary]
  | reverse =>
    apply ((leaf q r w j).joint (leaf q r w i) (nz j) (nz i) ai.symm bi.symm oi.symm
      (congrArg r a.symm) (congrArg w b.symm) red blue ((_root_.neg_neg _).symm.trans (congrArg Neg.neg spin.symm))).pointwise
    intro z
    rw [boundary,boundary,add_comm]

lemma chosen (e : Embedded p Ω) (v : View Ω o) (reg : ∀ i, Regular p o i) (h : Ordered p o q)
    (r w : Id → Scale) (i j : Face) (a : (face i).a = (face j).a) (b : (face i).b = (face j).b)
    (t : winding j = -winding i) (d f : Bool) (ok : d = true → Same p i j)
    (red : (eqn q true i j (select d f)).Holds r) (blue : (eqn q false i j (select d f)).Holds w) :
    Realizes (fee d) (fun z => outer p o r w i z + outer p o r w j z) := by
  rw [←price d f]
  refine pair e v reg h r w i j a b t _ ?_ red blue
  intro g
  apply ok
  cases d <;> cases f <;> simp_all only [select, Bool.false_eq_true, if_false, if_true,
    reduceCtorEq]

theorem assemble (e : Embedded p Ω) (v : View Ω o) (reg : ∀ i, Regular p o i)
    (m : Mask) (allowed : m.Allowed p) : Realizes m.size (outside p o) := by
  obtain ⟨q,h⟩ := ordering reg
  obtain ⟨r,r0,r1,r2,r3,r4⟩ := weights q m true
  obtain ⟨w,w0,w1,w2,w3,w4⟩ := weights q m false
  obtain ⟨a,b,c,d,f⟩ := allowed
  have a0 := chosen e v reg h r w 0 1 rfl rfl (by decide) _ _ a r0 w0
  have a1 := chosen e v reg h r w 2 3 rfl rfl (by decide) _ _ b r1 w1
  have a2 := chosen e v reg h r w 4 5 rfl rfl (by decide) _ _ c r2 w2
  have a3 := chosen e v reg h r w 6 7 rfl rfl (by decide) _ _ d r3 w3
  have a4 := chosen e v reg h r w 8 9 rfl rfl (by decide) _ _ f r4 w4
  apply ((((a0.add a1).add a2).add a3).add a4).pointwise
  intro z
  refine (ring_sum (fun i => outer p o r w i z)).symm.trans ?_
  unfold outer outside
  rw [show sense p o = fun i => winding i * sense p o 0 from funext (coherent e v reg)]
  exact telescope (footprint p z) (patch p o r w z) _

end
end Adaptive
end HexMesh.Cone.Shell

namespace HexMesh.Cone.Shell.Original
open Set Adaptive
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

/-- The very same input as convex_intact. Any subset of exact agreements may
be used. The empty subset recovers the uniform result. -/
theorem switched_intact
    (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (m : Mask) (a : m.Allowed p) :
    ∃ v : Fin m.size → Corner → Space, Mesh v Ω ∧
      (∀ i, ∃ j s, wallQuad (v j) s = surface p i) ∧
      (∀ i z, v i z ∈ frontier Ω → v i z ∈ range p) := by
  obtain ⟨t,eq⟩ := (assemble (embedded e) (View.of_convex k c h) (regular r) m a).proof
  let b := enclose (embedded e) (regular r) eq
  have mesh := mesh_of_trace (b.trace 0) k.isClosed c (interior_subset h)
  refine ⟨t.v,mesh,?_,(embedded e).no_boundary_points mesh b.full⟩
  intro i
  obtain ⟨j,s,g⟩ := b.full (order.symm i)
  exact ⟨j,s,g.trans (by rw [same_surface,order.apply_symm_apply])⟩

theorem adaptive_intact
    (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) :
    ∃ v : Fin (835 - 109 * (choice p).count) → Corner → Space, Mesh v Ω ∧
      (∀ i, ∃ j s, wallQuad (v j) s = surface p i) ∧
      (∀ i z, v i z ∈ frontier Ω → v i z ∈ range p) := by
  have t := cost (choice p)
  rw [show 835 - 109 * (choice p).count = (choice p).size by omega]
  exact switched_intact e k c h r (choice p) (accepted p)

theorem balanced_intact
    (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (d₀ : Same p 0 1) (d₁ : Same p 2 3) (d₂ : Same p 4 5)
    (d₃ : Same p 6 7) (d₄ : Same p 8 9) :
    ∃ v : Fin 290 → Corner → Space, Mesh v Ω ∧
      (∀ i, ∃ j s, wallQuad (v j) s = surface p i) ∧
      (∀ i z, v i z ∈ frontier Ω → v i z ∈ range p) :=
  switched_intact e k c h r ⟨true,true,true,true,true⟩
    ⟨fun _ => d₀,fun _ => d₁,fun _ => d₂,fun _ => d₃,fun _ => d₄⟩
end
end HexMesh.Cone.Shell.Original
