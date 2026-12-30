import Cone.Assignment

namespace HexMesh.Cone.Shell
open Set Relation
noncomputable section

variable {p : Positions} {o : Space} {Ω : Set Space} {q : Face → Shape}

structure Ordered (p : Positions) (o : Space) (q : Face → Shape) : Prop where
  a : ∀ i, (q i).A = p (face i).a
  b : ∀ i, (q i).B = p (face i).b
  c : ∀ i, (q i).C = p (face i).c
  d : ∀ i, (q i).D = p (face i).d
  apex : ∀ i, (q i).O = o

lemma ordering (hr : ∀ i, Regular p o i) : ∃ q, Ordered p o q := by
  choose w ha hb hc hd ho using fun i => inputShape (hr i).full (hr i).diagonal
  exact ⟨w,ha,hb,hc,hd,ho⟩

def sheet (q : Face → Shape) (i : Face) : Sheet :=
  let f := face i
  ⟨q i,red q f.a,red q f.c,blue q f.b,blue q f.d⟩
def sideTrace (p : Positions) (o : Space) (q : Face → Shape) (e : Test) (a b : Id) :=
  e.tri ((red q a).val • hom (p a)) ((blue q b).val • hom (p b)) (hom o)
def footprint (p : Positions) (e : Test) (i : Face) :=
  e.quad (p (face i).a) (p (face i).b) (p (face i).c) (p (face i).d)
def exposed (p : Positions) (o : Space) (q : Face → Shape) (i : Face) (e : Test) :=
  let f := face i
  sense p o i * (footprint p e i + sideTrace p o q e f.c f.b -
    sideTrace p o q e f.c f.d + sideTrace p o q e f.a f.d)

lemma pair (e : Embedded p Ω) (v : View Ω o) (r : ∀ i, Regular p o i) (h : Ordered p o q)
    (i j : Face) (a : (face i).a = (face j).a) (b : (face i).b = (face j).b)
    (w : winding j = -winding i) (t : Aligned q i j) :
    Realizes 167 (fun z => exposed p o q i z + exposed p o q j z) := by
  have nz (i : Face) : orient (q i).A (q i).B (q i).D (q i).O ≠ 0 := by
    rw [h.a,h.b,h.d,h.apex]; exact orient_nz (r i).full
  have ai : (q i).A = (q j).A := by rw [h.a,h.a,a]
  have bi : (q i).B = (q j).B := by rw [h.b,h.b,b]
  have oi : (q i).O = (q j).O := by rw [h.apex,h.apex]
  have spin : sgn (orient (q j).A (q j).B (q j).D (q j).O) =
      -sgn (orient (q i).A (q i).B (q i).D (q i).O) := by
    simp only [h.a,h.b,h.d,h.apex]
    change sense p o j = -sense p o i
    rw [coherent e v r j,coherent e v r i,w,neg_mul]
  apply ((sheet q i).joint (sheet q j) (nz i) (nz j) ai bi oi
    (congrArg (red q) a) (congrArg (blue q) b) t.1 t.2 spin).pointwise
  intro z
  simp only [Sheet.boundary,sheet,h.a,h.b,h.c,h.d,h.apex,exposed,sense,footprint,sideTrace]

lemma ring_sum (x : Face → ℤ) : ∑ i, x i =
    x 0+x 1+(x 2+x 3)+(x 4+x 5)+(x 6+x 7)+(x 8+x 9) := by
  rw [show ∑ i, x i = (List.ofFn x).sum from List.sum_ofFn.symm]
  change x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + (x 7 + (x 8 + (x 9 + 0))))))))) = _
  ring

lemma telescope (B : Face → ℤ) (S : Id → Id → ℤ) (s : ℤ) :
    (∑ i, (winding i * s) *
      (B i + S (face i).c (face i).b - S (face i).c (face i).d + S (face i).a (face i).d)) =
    ∑ i, (winding i * s) * B i := by
  rw [ring_sum,ring_sum]
  simp only [face,winding]
  ring

def outside (p : Positions) (o : Space) (e : Test) :=
  ∑ i, sense p o i * footprint p e i

theorem five_pairs (e : Embedded p Ω) (v : View Ω o) (r : ∀ i, Regular p o i) :
    Realizes 835 (outside p o) := by
  obtain ⟨q,h⟩ := ordering r
  obtain ⟨g0,g1,g2,g3,g4⟩ := tree_solvable q
  have a := pair e v r h 0 1 rfl rfl (by decide) g0
  have b := pair e v r h 2 3 rfl rfl (by decide) g1
  have c := pair e v r h 4 5 rfl rfl (by decide) g2
  have d := pair e v r h 6 7 rfl rfl (by decide) g3
  have f := pair e v r h 8 9 rfl rfl (by decide) g4
  apply ((((a.add b).add c).add d).add f).pointwise
  intro z
  refine (ring_sum (fun i => exposed p o q i z)).symm.trans ?_
  unfold exposed outside
  rw [show sense p o = fun i => winding i * sense p o 0 from funext (coherent e v r)]
  exact telescope (footprint p z) (sideTrace p o q z) _

def charge (p : Positions) (o x : Space) (i : Face) : ℤ :=
  sense p o i * sgn (orient (p (face i).a) (p (face i).b) (p (face i).d) x)

def enclose {n : ℕ} (e : Embedded p Ω) (r : ∀ i, Regular p o i)
    {a : Atlas (Fin n)} (eq : ∀ z, current a.v a.f z = outside p o z) :
    Envelope a Ω (surface p) where
  skin := e.skin
  closed i := ((face i).ids.toFinite.image p).isClosed_convexHull
  convex _ := convex_convexHull _ _
  extreme := e.extreme
  proper := e.proper
  filled := filled p
  charge := charge p o
  unit := by
    intro x i
    unfold charge sense
    rw [← sgn_mul]
    unfold sgn; split_ifs <;> decide
  seen i := ⟨o,mul_ne_zero (sense_ne (r i)) (sense_ne (r i))⟩
  balance z := by
    rw [eq,outside]
    apply Finset.sum_congr rfl
    intro i _
    rw [corners,footprint,Test.quad,charge,orient]
    ring

theorem visible_bicuboid (e : Embedded p Ω) (v : View Ω o) (c : Convex ℝ Ω)
    (r : ∀ i, Regular p o i) :
    ∃ w : Fin 835 → Corner → Space, Mesh w Ω ∧
      (∀ i, ∃ j s, wallQuad (w j) s = surface p i) := by
  obtain ⟨a,t⟩ := (five_pairs e v r).proof
  let b := enclose e r t
  exact ⟨a.v,mesh_of_trace (b.trace 0) v.compact.isClosed c (interior_subset v.center),b.full⟩
end
end HexMesh.Cone.Shell
