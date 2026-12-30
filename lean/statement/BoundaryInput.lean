import Bridge
import Cone.PlaneSide

/-!
The input to the theorem of Section 3. This file is independent of the mesh
generator. It imports the archived proof without changing any older file.

For each prescribed quad we ask only that the two open diagonals meet.
Non-collinearity follows from the intersections prescribed by the ten cycles.
-/
namespace HexMesh.Cone.Shell.Original.Boundary
open Set Collar
noncomputable section
set_option maxHeartbeats 1800000

variable {p : Positions} {Ω : Set Space} {o a b c d : Space}

/-- Two opposite sides lie in disjoint convex sets, with their endpoints. -/
def Apart (a b c d : Space) : Prop :=
  ∃ S T : Set Space, Convex ℝ S ∧ Convex ℝ T ∧ Disjoint S T ∧
    a ∈ S ∧ b ∈ S ∧ c ∈ T ∧ d ∈ T

private lemma combine_mem {X Y x : Space} {S : Set Space} (cv : Convex ℝ S)
    (hX : X ∈ S) (hY : Y ∈ S) {r u v : ℝ} (hr : 0 < r)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (e : r • hom x = u • hom X + v • hom Y) : x ∈ S := by
  have s : r*1 = u*1 + v*1 := congrFun e 3
  have total : u / r + v / r = 1 := by
    rw [←add_div,show u+v=r by linarith only [s],div_self hr.ne']
  have eq : hom x = hom ((u/r) • X + (v/r) • Y) := by
    rw [hom_blend X Y _ _ total,div_eq_inv_mul,div_eq_inv_mul,←smul_smul,←smul_smul,
        ←smul_add,←e,inv_smul_smul₀ hr.ne']
  have ex := congrArg dropH eq
  rw [drop_hom,drop_hom] at ex
  rw [ex]
  exact cv hX hY (div_nonneg hu hr.le) (div_nonneg hv hr.le) total

private lemma normalize {x : Space} {u v : ℝ}
    (e : hom x = u • hom b + v • hom d) : hom x = u • hom b + (1-u) • hom d := by
  have r : (1:ℝ) = u*1 + v*1 := congrFun e 3
  rwa [show 1-u=v by linarith only [r]]

private lemma reverseLine {x : Space} {s : ℝ}
    (f : hom x = s • hom b + (1-s) • hom d) :
    hom x = (1-s) • hom d + (1-(1-s)) • hom b := by
  rw [sub_sub_cancel,add_comm,f]

/-- In the affine coordinate with B at one and D at zero, A is on the
    B side of zero. Otherwise D belongs to the closed segment AB. -/
private lemma positivePosition (h : Apart a b c d) {s : ℝ}
    (f : hom a = s • hom b + (1-s) • hom d) : 0 < s := by
  obtain ⟨S,T,hS,_,dis,ha,hb,_,hd⟩ := h
  by_contra! hn
  apply Set.disjoint_left.mp dis _ hd
  exact combine_mem hS ha hb (show 0 < 1-s by linarith) zero_le_one
    (neg_nonneg.mpr hn) (by rw [one_smul,f,neg_smul]; abel)

/-- If C were at least as far along DB as A, A would belong to CD. -/
private lemma strictOrder (h : Apart a b c d) {s t : ℝ}
    (f : hom a = s • hom b + (1-s) • hom d)
    (g : hom c = t • hom b + (1-t) • hom d) : t < s := by
  have hs := positivePosition h f
  obtain ⟨S,T,_,hT,dis,ha,_,hc,hd⟩ := h
  by_contra! hn
  apply Set.disjoint_left.mp dis ha
  refine combine_mem hT hc hd (hs.trans_le hn) hs.le (sub_nonneg.mpr hn) ?_
  rw [f,g]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private lemma otherOnLine (meet : (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty)
    {s : ℝ} (f : hom a = s • hom b + (1-s) • hom d) :
    ∃ t : ℝ, hom c = t • hom b + (1-t) • hom d := by
  obtain ⟨x,⟨u,w,_,hw,huw,ex⟩,⟨r,t,_,_,hrt,ey⟩⟩ := meet
  have k : u • hom a + w • hom c = r • hom b + t • hom d := by
    rw [←hom_blend a c u w huw,←hom_blend b d r t hrt,ex,ey]
  refine ⟨(r-u*s)/w, normalize (v:=(t-u*(1-s))/w) ?_⟩
  rw [f] at k
  funext i
  have e := congrFun k i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
  field_simp
  linear_combination e

private lemma noLine (x : Apart a b c d) (y : Apart a d c b)
    (meet : (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty)
    (s : ℝ) (f : hom a = s • hom b + (1-s) • hom d) : False := by
  obtain ⟨t,g⟩ := otherOnLine meet f
  linarith only [strictOrder x f g,strictOrder y (reverseLine f) (reverseLine g)]

/-- Opposite sides stay apart. Together with the open diagonals this
    excludes every collapsed quadrilateral, even on a flat end. -/
theorem independentCorners (x : Apart a b c d) (y : Apart a d c b)
    (meet : (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty)
    (u v w : ℝ) (e : u • hom a + v • hom b + w • hom d = 0) :
    u=0 ∧ v=0 ∧ w=0 := by
  by_cases hu : u=0
  · subst u
    simp only [zero_smul,zero_add] at e
    have h : v*1+w*1=(0:ℝ) := congrFun e 3
    have r : w = -v := by linarith only [h]
    rw [r,neg_smul,←sub_eq_add_neg,←smul_sub] at e
    rcases smul_eq_zero.mp e with z|z
    · exact ⟨rfl,z,by linarith⟩
    have same := congrArg dropH (sub_eq_zero.mp z)
    rw [drop_hom,drop_hom] at same
    obtain ⟨S,T,_,_,dis,_,hb,_,hd⟩ := x
    exact False.elim (Set.disjoint_left.mp dis hb (same.symm ▸ hd))
  · exfalso
    refine noLine x y meet (-v/u) (normalize (v := -w/u) ?_)
    funext i
    have h := congrFun e i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at *
    field_simp
    linear_combination h


private lemma impossiblePositive {S : Set Space} (hs : S ⊆ frontier Ω) (cs : Convex ℝ S)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S)
    (k : IsCompact Ω) (cv : Convex ℝ Ω) (ho : o ∈ interior Ω)
    {u v w r : ℝ} (hr : 0 < r)
    (e : u • hom a + v • hom b + w • hom d + r • hom o = 0) : False := by
  let m := 1 + |u| + |v| + |w|
  have pm : 0 < m := by unfold m; positivity
  have pa : 0 < m-u := by unfold m; linarith [le_abs_self u,abs_nonneg v,abs_nonneg w]
  have pb : 0 < m-v := by unfold m; linarith [le_abs_self v,abs_nonneg u,abs_nonneg w]
  have pd : 0 < m-w := by unfold m; linarith [le_abs_self w,abs_nonneg u,abs_nonneg v]
  have side := ((Up.mk ha).scale pa |>.add cs ((Up.mk hb).scale pb)).add cs ((Up.mk hd).scale pd)
  have inside : S ⊆ Ω := hs.trans k.isClosed.frontier_subset
  have middle := ((Up.mk ho).scale hr).inner cv
    ((((Up.mk (inside ha)).scale pm).add cv ((Up.mk (inside hb)).scale pm)).add cv
        ((Up.mk (inside hd)).scale pm))
  have onlyO : r • hom o = -(u • hom a + v • hom b + w • hom d) := by
    rw [eq_neg_iff_add_eq_zero,add_comm,e]
  have same : r • hom o + (m • hom a + m • hom b + m • hom d) =
      (m-u) • hom a + (m-v) • hom b + (m-w) • hom d := by
    rw [onlyO,sub_smul,sub_smul,sub_smul]
    abel
  rw [same] at middle
  exact (hs side.2).2 middle.2

/-- The apex is arbitrary in the interior. A nonzero apex coefficient
    would put the same positive mixture in the interior and the boundary. -/
theorem fullFrame {S : Set Space} (hs : S ⊆ frontier Ω) (cs : Convex ℝ S)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S)
    (k : IsCompact Ω) (cv : Convex ℝ Ω) (ho : o ∈ interior Ω)
    (ab : Apart a b c d) (ad : Apart a d c b)
    (meet : (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty) :
    AffineIndependent ℝ (![a,b,d,o] : Fin 4 → Space) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv
  rw [Finset.univ.weightedVSub_eq_linear_combination hw,Fin.sum_univ_four] at hv
  change w 0 • a + w 1 • b + w 2 • d + w 3 • o = 0 at hv
  rw [Fin.sum_univ_four] at hw
  have e : w 0 • hom a + w 1 • hom b + w 2 • hom d + w 3 • hom o = 0 := by
    funext u
    fin_cases u
    · exact congrFun hv 0
    · exact congrFun hv 1
    · exact congrFun hv 2
    · simpa [hom] using hw
  have he : w 3 = 0 := by
    rcases lt_trichotomy (w 3) 0 with lt|eq|gt
    · have neg := congrArg Neg.neg e
      simp only [neg_zero,neg_add_rev] at neg
      exfalso
      apply impossiblePositive hs cs ha hb hd k cv ho (u:=-w 0) (v:=-w 1) (w:=-w 2)
        (neg_pos.mpr lt)
      rw [neg_smul,neg_smul,neg_smul,neg_smul,←neg]
      abel
    · exact eq
    · exact (impossiblePositive hs cs ha hb hd k cv ho gt e).elim
  rw [he,zero_smul,add_zero] at e
  obtain ⟨h0,h1,h2⟩ := independentCorners ab ad meet _ _ _ e
  intro i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact he

/- For each opposite pair there are two disjoint neighboring faces that
   contain the corresponding sides. The check uses just the index table. -/
private abbrev has (i : Face) (r : Id) : Prop :=
  r = (face i).a ∨ r = (face i).b ∨ r = (face i).c ∨ r = (face i).d

private abbrev across (a b c d : Id) : Prop :=
  ∃ j k : Face, has j a ∧ has j b ∧ has k c ∧ has k d ∧
    ∀ z : Id, ¬(has j z ∧ has k z)

set_option synthInstance.maxSize 1024 in
theorem sideTable :
    ∀ i : Face,
      across (face i).a (face i).b (face i).c (face i).d ∧
      across (face i).a (face i).d (face i).c (face i).b := by
  unfold across has
  decide +kernel

theorem diagonalTable :
    ∀ i j : Face, i ≠ j →
      (¬has j (face i).a ∨ ¬has j (face i).c) ∧
      (¬has j (face i).b ∨ ¬has j (face i).d) := by
  decide +kernel


/-- These are exactly the two set equalities in the boundary description. -/
def Covers (p : Positions) (Ω : Set Space) : Prop :=
  frontier Ω = ⋃ i, surface p i

def Contacts (p : Positions) : Prop :=
  ∀ i j : Face, i ≠ j → surface p i ∩ surface p j =
      convexHull ℝ (p '' ((face i).ids ∩ (face j).ids))

def Crosses (p : Positions) : Prop :=
  ∀ i, (openSegment ℝ (p (face i).a) (p (face i).c) ∩
    openSegment ℝ (p (face i).b) (p (face i).d)).Nonempty

private lemma vertex {i : Face} {z : Id} (h : has i z) :
    p z ∈ surface p i :=
  subset_convexHull ℝ _ ⟨z,h,rfl⟩

private lemma apartOfTable (contacts : Contacts p) {a b c d : Id}
    (w : across a b c d) : Apart (p a) (p b) (p c) (p d) := by
  obtain ⟨j,k,ja,jb,kc,kd,separate⟩ := w
  have ne : j ≠ k := by rintro rfl; exact separate a ⟨ja,ja⟩
  have void : (face j).ids ∩ (face k).ids = ∅ :=
    Set.eq_empty_of_forall_notMem (fun z h => separate z h)
  refine ⟨surface p j,surface p k,convex_convexHull _ _,convex_convexHull _ _,?_,
    vertex ja,vertex jb,vertex kc,vertex kd⟩
  rw [Set.disjoint_iff_inter_eq_empty,contacts j k ne,void,Set.image_empty,convexHull_empty]

/-- No test of the apex against planes is needed. -/
theorem regular (k : IsCompact Ω) (cv : Convex ℝ Ω) (ho : o ∈ interior Ω)
    (skin : Covers p Ω) (contacts : Contacts p) (quads : Crosses p) :
    ∀ i, Regular p o i := by
  intro i
  have h : surface p i ⊆ frontier Ω := by
    rw [skin]
    exact subset_iUnion _ i
  obtain ⟨ab,ad⟩ := sideTable i
  exact ⟨fullFrame h (convex_convexHull _ _)
      (vertex (Or.inl rfl)) (vertex (Or.inr (Or.inl rfl)))
      (vertex (Or.inr (Or.inr (Or.inr rfl)))) k cv ho
      (apartOfTable contacts ab) (apartOfTable contacts ad) (quads i),
    quads i⟩

/- A support on the four corners is enough to certify a whole contact.
   We use the zero set of an affine function, which also handles the
   empty contact. -/

private lemma splitZero {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s*a + t*b = 0) :
    s*a = 0 ∧ t*b = 0 := by
  have h1 := mul_nonneg hs ha
  have h2 := mul_nonneg ht hb
  constructor <;> linarith only [h1,h2,h]

private lemma faceFromCorners {V F : Set Space} (f : FormH)
    (cf : Convex ℝ F) (sub : F ⊆ convexHull ℝ V)
    (atV : ∀ x ∈ V, 0 ≤ f (hom x) ∧ (f (hom x) = 0 → x ∈ F))
    (atF : ∀ x ∈ F, f (hom x) = 0) :
    IsExtreme ℝ (convexHull ℝ V) F := by
  let W : Set Space := {z | 0 ≤ f (hom z) ∧ (f (hom z) = 0 → z ∈ F)}
  have cw : Convex ℝ W := by
    intro x hx y hy s t hs ht st
    change 0 ≤ f (hom (s • x + t • y)) ∧ (f (hom (s • x + t • y)) = 0 → _)
    rw [hom_blend _ _ _ _ st,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg hs hx.1) (mul_nonneg ht hy.1),?_⟩
    intro z
    obtain ⟨zx,zy⟩ := splitZero hx.1 hy.1 hs ht z
    rcases eq_or_lt_of_le hs with eq|hp
    · subst s
      have t1 : t = 1 := by linarith only [st]
      subst t
      simp only [one_mul] at zy
      simpa only [zero_smul,zero_add,one_smul] using hy.2 zy
    rcases eq_or_lt_of_le ht with eq|hq
    · subst t
      have s1 : s = 1 := by linarith only [st]
      subst s
      simp only [one_mul] at zx
      simpa only [zero_smul,add_zero,one_smul] using hx.2 zx
    exact cf (hx.2 ((mul_eq_zero.mp zx).resolve_left hp.ne'))
      (hy.2 ((mul_eq_zero.mp zy).resolve_left hq.ne')) hs ht st
  have incl : convexHull ℝ V ⊆ W := convexHull_min (fun x h => atV x h) cw
  refine ⟨sub,?_⟩
  rintro x hx y hy z hz ⟨s,t,hs,ht,st,rfl⟩
  have eq := atF _ hz
  rw [hom_blend _ _ _ _ st,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at eq
  have a := splitZero (incl hx).1 (incl hy).1 hs.le ht.le eq
  exact (incl hx).2 ((mul_eq_zero.mp a.1).resolve_left hs.ne')

private lemma zeroHull {V : Set Space} (f : FormH)
    (h : ∀ x ∈ V, f (hom x) = 0) : ∀ x ∈ convexHull ℝ V, f (hom x) = 0 := by
  have s : convexHull ℝ V ⊆ {x | f (hom x) = 0} := by
    apply convexHull_min (fun x hx => h x hx)
    intro x hx y hy a b _ _ hsum
    change f (hom x) = 0 at hx
    change f (hom y) = 0 at hy
    change f (hom (a • x + b • y)) = 0
    rw [hom_blend _ _ _ _ hsum,map_add,map_smul,map_smul,hx,hy,smul_zero,smul_zero,add_zero]
  exact fun _ hx => s hx


/- Map the quad to the reference square. Four corner values of an affine
   function extend to the square exactly when the diagonal sums agree. -/

private def squareValue (x y w : ℝ) : FormH where
  toFun v := x*(v 3 - v 0 - v 1) + y*v 0 + w*v 1
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private lemma assign (q : Shape) (x y z w : ℝ) (h : x+z=y+w) :
    ∃ f : FormH, f (hom q.A) = x ∧ q.b * f (hom q.B) = y ∧
      q.c * f (hom q.C) = z ∧ q.d * f (hom q.D) = w := by
  let m := q.toBase.map4 Scale.unit q.hb q.hd
  let f := (squareValue x y w).comp m.symm.toLinearMap
  have forward (v : H) : f (m v) = squareValue x y w v := by
    change squareValue x y w (m.symm (m v)) = _
    rw [LinearEquiv.symm_apply_apply]
  have ea : m (hom a0) = hom q.A := by
    simpa only [Scale.unit,one_smul] using q.toBase.atA Scale.unit q.hb q.hd
  have eb : m (hom b0) = q.b • hom q.B := by
    simpa only [Scale.unit,one_mul] using q.toBase.atB Scale.unit q.hb q.hd
  have ed : m (hom d0) = q.d • hom q.D := by
    simpa only [Scale.unit,one_mul] using q.toBase.atD Scale.unit q.hb q.hd
  have fa : f (hom q.A) = x := by
    rw [←ea,forward]
    change x * (1-0-0) + y*0 + w*0 = x
    ring
  have fb : q.b * f (hom q.B) = y := by
    rw [←smul_eq_mul,←map_smul,←eb,forward]
    change x * (1-1-0) + y*1 + w*0 = y
    ring
  have fd : q.d * f (hom q.D) = w := by
    rw [←smul_eq_mul,←map_smul,←ed,forward]
    change x * (1-0-1) + y*0 + w*1 = w
    ring
  have fc := congrArg f q.diagonal
  simp only [map_add,map_smul,smul_eq_mul,fa,fb,fd] at fc
  exact ⟨f,fa,fb,by linarith only [fc,h],fd⟩

private def missed (j : Face) (v : Id) : ℝ := if has j v then 0 else 1

private lemma positivePair {u v : Id} {j : Face} (h : ¬has j u ∨ ¬has j v) :
    0 < missed j u + missed j v := by
  unfold missed
  split <;> split <;> norm_num
  tauto

private lemma weightedSign {j : Face} {v : Id} {u k x : ℝ} (hu : 0 < u) (hk : 0 < k)
    (eq : k*x = missed j v * u) : 0 ≤ x ∧ (x=0 ↔ has j v) := by
  by_cases h : has j v
  · rw [missed,if_pos h,zero_mul] at eq
    have hx := (mul_eq_zero.mp eq).resolve_left hk.ne'
    exact ⟨hx.ge,iff_of_true hx h⟩
  · rw [missed,if_neg h,one_mul] at eq
    have hx := pos_of_mul_pos_right (eq.symm ▸ hu : 0 < k*x) hk.le
    exact ⟨hx.le,iff_of_false hx.ne' h⟩

/-- Assign zero at shared vertices and positive values elsewhere. For
    each diagonal, weight every missed endpoint by the number missed on
    the other diagonal. Both diagonal sums are then the same product. -/
private lemma separateCornerValues {i j : Face} (ne : i ≠ j) (g : Regular p o i) :
    ∃ f : FormH, ∀ v : Id, has i v → 0 ≤ f (hom (p v)) ∧
       (f (hom (p v)) = 0 ↔ has j v) := by
  obtain ⟨q,ea,eb,ec,ed,_⟩ := inputShape g.full g.diagonal
  let w := missed j
  let u := w (face i).a + w (face i).c
  let v := w (face i).b + w (face i).d
  have hu : 0 < u := positivePair (diagonalTable i j ne).1
  have hv : 0 < v := positivePair (diagonalTable i j ne).2
  obtain ⟨f,fa,fb,fc,fd⟩ := assign q (w (face i).a * v) (w (face i).b * u)
      (w (face i).c * v) (w (face i).d * u) (by unfold u v; ring)
  rw [ea] at fa
  rw [eb] at fb
  rw [ec] at fc
  rw [ed] at fd
  refine ⟨f,?_⟩
  rintro t (rfl|rfl|rfl|rfl)
  · exact weightedSign hv zero_lt_one ((one_mul _).trans fa)
  · exact weightedSign hu q.hb fb
  · exact weightedSign hv q.hc fc
  · exact weightedSign hu q.hd fd

theorem boundaryContact (contacts : Contacts p) {i j : Face} (ne : i ≠ j)
    (g : Regular p o i) :
    IsExtreme ℝ (surface p i) (surface p i ∩ surface p j) ∧
    ∃ x ∈ surface p i, x ∉ surface p j := by
  obtain ⟨f,hf⟩ := separateCornerValues ne g
  have atF : ∀ x ∈ surface p i ∩ surface p j, f (hom x) = 0 := by
    rw [contacts i j ne]
    apply zeroHull
    rintro _ ⟨v,⟨hi,hj⟩,rfl⟩
    exact (hf v hi).2.mpr hj
  constructor
  · refine faceFromCorners f ((convex_convexHull _ _).inter (convex_convexHull _ _))
      Set.inter_subset_left ?_ atF
    rintro _ ⟨v,hi,rfl⟩
    exact ⟨(hf v hi).1,fun eq => ⟨vertex hi,vertex ((hf v hi).2.mp eq)⟩⟩
  · have absent : ∃ v, has i v ∧ ¬has j v := by
      rcases (diagonalTable i j ne).1 with ha|hc
      · exact ⟨_,Or.inl rfl,ha⟩
      · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),hc⟩
    obtain ⟨v,hi,hj⟩ := absent
    refine ⟨p v,vertex hi,fun H => hj ((hf v hi).2.mp ?_)⟩
    exact atF _ ⟨vertex hi,H⟩


set_option synthInstance.maxSize 1024 in
private lemma differentLabels : ∀ u v : Id, u ≠ v → across u u v v := by
  unfold across has
  decide +kernel

/-- The two-face table already separates all twelve labels in space. -/
theorem distinctVertices (contacts : Contacts p) : Function.Injective p := by
  intro u v e
  by_contra ne
  obtain ⟨S,T,_,_,sep,h,_,k,_⟩ := apartOfTable contacts (differentLabels u v ne)
  exact Set.disjoint_left.mp sep h (e.symm ▸ k)

/-- All extra fields of the archived theorem follow from the prescribed
    intersection sets and the diagonal tests. -/
theorem hypotheses (k : IsCompact Ω) (cv : Convex ℝ Ω) (ho : o ∈ interior Ω)
    (skin : Covers p Ω) (contacts : Contacts p) (quads : Crosses p) :
    Embedded p Ω ∧ ∀ i, Regular p o i := by
  have r := regular k cv ho skin contacts quads
  exact ⟨⟨skin,contacts,fun i _ h => (boundaryContact contacts h (r i)).1,
    fun i _ h => (boundaryContact contacts h (r i)).2⟩,r⟩

/-- Section 3 with no apex in the problem statement and with no
    geometric assumptions hidden in the mesh implementation. -/
theorem paperBounds (k : IsCompact Ω) (cv : Convex ℝ Ω) (inside : (interior Ω).Nonempty)
    (skin : frontier Ω = ⋃ i, surface p i)
    (contacts : ∀ i j : Face, i ≠ j → surface p i ∩ surface p j =
      convexHull ℝ (p '' ((face i).ids ∩ (face j).ids)))
    (quads : ∀ i, (openSegment ℝ (p (face i).a) (p (face i).c) ∩
      openSegment ℝ (p (face i).b) (p (face i).d)).Nonempty) :
    SoundMesh p Ω 875 ∧ (∃ n ≤ 544, SoundMesh p Ω n) ∧ (∃ n ≤ 496, SoundMesh p Ω n) := by
  obtain ⟨o,ho⟩ := inside
  obtain ⟨e,r⟩ := hypotheses k cv ho skin contacts quads
  exact common_bounds e k cv ho r

/-- The conclusion of Theorem 3.1 without folding the output in SoundMesh. -/
theorem paper496 (k : IsCompact Ω) (cv : Convex ℝ Ω) (inside : (interior Ω).Nonempty)
    (skin : Covers p Ω) (contacts : Contacts p) (quads : Crosses p) :
    ∃ n ≤ 496, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, Trilinear.RegularQ1 (t i) ∧ Trilinear.HomeomorphicQ1 (t i)) :=
  (paperBounds k cv inside skin contacts quads).2.2

#print axioms independentCorners
#print axioms fullFrame
#print axioms sideTable
#print axioms diagonalTable
#print axioms regular
#print axioms boundaryContact
#print axioms distinctVertices
#print axioms hypotheses
#print axioms paperBounds
#print axioms paper496

end
end HexMesh.Cone.Shell.Original.Boundary

