import General.Paired
import General.Surface
import General.Quad

/-!
Every star-shaped surface of quadrilaterals with an even number of faces.

The input is an oriented closed surface of quadrilaterals with a two-colouring (`Surface`), the
positions of its vertices and a point `o`. The diagonals of every face meet, and `o` sees every
face from the same side (`Surface.Star`). No pairing of the faces is assumed: `Surface.mate`
provides it. Then `385 F/2` cells realize the oriented faces (`Surface.realizes`), and on a convex
solid they are a face-to-face mesh (`Surface.mesh`).
-/
namespace HexMesh.Cone.General
open Set
noncomputable section

/-- The three other sides of a face read from the corner `k`. They carry the triangles
`CBO`, `CDO` and `ADO`. -/
def off : Bool → Fin 3 → Fin 4
  | true => ![1,2,3]
  | false => ![3,2,1]
def unoff : Bool → Fin 4 → Fin 3
  | true => ![0,0,1,2]
  | false => ![0,2,1,0]

lemma off_ne : ∀ (b : Bool) (j : Fin 3), off b j ≠ 0 := by decide
lemma unoff_off : ∀ (b : Bool) (j : Fin 3), unoff b (off b j) = j := by decide
lemma off_unoff : ∀ (b : Bool) (x : Fin 4), x ≠ 0 → off b (unoff b x) = x := by decide

namespace Surface
variable {V F : Type} (q : Surface V F)

/-- The red end and the blue end of a side. -/
def rEnd (d : F × Fin 4) : V := if q.red (q.tail d) then q.tail d else q.head d
def bEnd (d : F × Fin 4) : V := if q.red (q.tail d) then q.head d else q.tail d

lemma rEnd_across (d : F × Fin 4) : q.rEnd (q.across d) = q.rEnd d := by
  unfold rEnd
  rw [q.across_tail,q.across_head,q.head_red]
  cases q.red (q.tail d) <;> rfl
lemma bEnd_across (d : F × Fin 4) : q.bEnd (q.across d) = q.bEnd d := by
  unfold bEnd
  rw [q.across_tail,q.across_head,q.head_red]
  cases q.red (q.tail d) <;> rfl

/-- The corners `A B C D` of a face read from the side `k`, in terms of its four sides. The
direction `b` is the colour of the corner `k`. -/
lemma read (f : F) (k : Fin 4) (b : Bool) (hb : q.red (q.corner f k) = b) :
    q.corner f (idx b k 0) = q.rEnd (f,k) ∧ q.corner f (idx b k 1) = q.bEnd (f,k) ∧
    ∀ j : Fin 3,
      (![q.corner f (idx b k 2),q.corner f (idx b k 2),q.corner f (idx b k 0)] : Fin 3 → V) j =
        q.rEnd (f,k + off b j) ∧
      (![q.corner f (idx b k 1),q.corner f (idx b k 3),q.corner f (idx b k 3)] : Fin 3 → V) j =
        q.bEnd (f,k + off b j) ∧
      (![sg b,-sg b,sg b] : Fin 3 → ℤ) j = (if q.red (q.tail (f,k + off b j)) then -1 else 1) := by
  have e2 : k+1+1 = k+2 := by rw [add_assoc]; rfl
  have e3 : k+2+1 = k+3 := by rw [add_assoc]; rfl
  have e4 : k+3+1 = k := by rw [add_assoc]; exact add_zero k
  have c1 : q.red (q.corner f (k+1)) = !b := by rw [q.alternate,hb]
  have c2 : q.red (q.corner f (k+2)) = b := by rw [← e2,q.alternate,c1,Bool.not_not]
  have c3 : q.red (q.corner f (k+3)) = !b := by rw [← e3,q.alternate,c2]
  cases b
  · refine ⟨?_,?_,?_⟩
    · simp [rEnd,tail,head,idx,hb]
    · simp [bEnd,tail,idx,hb]
    · intro j
      fin_cases j <;> simp [rEnd,bEnd,tail,head,off,idx,sg,c1,c2,c3,e2,e3,e4]
  · refine ⟨?_,?_,?_⟩
    · simp [rEnd,tail,idx,hb]
    · simp [bEnd,tail,head,idx,hb]
    · intro j
      fin_cases j <;> simp [rEnd,bEnd,tail,head,off,idx,sg,c1,c2,c3,e2,e3,e4]

/-- A face as a set of points. -/
def face (P : V → Space) (f : F) : Set Space :=
  convexHull ℝ {P (q.corner f 0),P (q.corner f 1),P (q.corner f 2),P (q.corner f 3)}

/-- The diagonals of every face meet, and the point `o` sees every face from the same side. -/
structure Star (P : V → Space) (o : Space) : Prop where
  crossed : ∀ f,
    Crossed (P (q.corner f 0)) (P (q.corner f 1)) (P (q.corner f 2)) (P (q.corner f 3))
  seen : ∀ f, 0 < orient (P (q.corner f 0)) (P (q.corner f 1)) (P (q.corner f 3)) o

variable {q} {P : V → Space} {o : Space} [Fintype F]

/-- The faces in pairs, each face read from the side it shares with its partner, red corner
first. This is the input of `Pairing`. Nothing is assumed about a pairing. -/
theorem Star.pairing (h : q.Star P o) {n : ℕ} (card : Fintype.card F = 2*n) :
    ∃ (s : Fin n × Bool → Shape) (φ : Fin n × Bool ≃ F) (_ : Pairing n s o),
      (∀ i, ({(s i).A,(s i).B,(s i).C,(s i).D} : Set Space) =
        {P (q.corner (φ i) 0),P (q.corner (φ i) 1),P (q.corner (φ i) 2),P (q.corner (φ i) 3)}) ∧
      (∀ i (e : Test), sign (s i) * e.quad (s i).A (s i).B (s i).C (s i).D =
        e.quad (P (q.corner (φ i) 0)) (P (q.corner (φ i) 1)) (P (q.corner (φ i) 2))
          (P (q.corner (φ i) 3))) := by
  classical
  obtain ⟨m,inv,hm⟩ := q.mate ⟨n,by rw [card,two_mul]⟩
  choose ne k0 hk0 using hm
  -- One face of every pair is called the first.
  let ord := Fintype.equivFin F
  let r : F → Bool := fun f => decide (ord f < ord (m f))
  have hr (f : F) : r (m f) = !r f := by
    have d : ord (m f) ≠ ord f := fun e => ne f (ord.injective e)
    change decide (ord (m f) < ord (m (m f))) = !decide (ord f < ord (m f))
    rw [inv f]
    rcases lt_or_gt_of_ne d with l|g
    · simp [l,not_lt.mpr l.le]
    · simp [g,not_lt.mpr g.le]
  -- The common side of a face and its partner, as a side of each of them.
  let md : F → Fin 4 := fun f => if r f then k0 f else (q.across (m f,k0 (m f))).2
  have hmd (f : F) : q.across (f,md f) = (m f,md (m f)) := by
    cases hrf : r f
    · have h1 : r (m f) = true := by rw [hr,hrf]; rfl
      have e1 : md f = (q.across (m f,k0 (m f))).2 := by simp [md,hrf]
      have e2 : md (m f) = k0 (m f) := by simp [md,h1]
      have e3 : (f,md f) = q.across (m f,k0 (m f)) := by
        rw [e1]
        exact Prod.ext ((hk0 (m f)).trans (inv f)).symm rfl
      rw [e3,q.across_across,e2]
    · have h1 : r (m f) = false := by rw [hr,hrf]; rfl
      have e1 : md f = k0 f := by simp [md,hrf]
      have e2 : md (m f) = (q.across (m (m f),k0 (m (m f)))).2 := by simp [md,h1]
      rw [e1,e2,inv f]
      exact Prod.ext (hk0 f) rfl
  -- The direction in which a face is read.
  let fw : F → Bool := fun f => q.red (q.corner f (md f))
  have hfw (f : F) : fw (m f) = !fw f := by
    have t := q.across_tail (f,md f)
    rw [hmd f] at t
    change q.red (q.tail (m f,md (m f))) = !q.red (q.tail (f,md f))
    rw [t,q.head_red]
  have lab (f : F) (b : Bool) (k : Fin 4) :
      Crossed (P (q.corner f (idx b k 0))) (P (q.corner f (idx b k 1)))
        (P (q.corner f (idx b k 2))) (P (q.corner f (idx b k 3))) ∧
      ({P (q.corner f (idx b k 0)),P (q.corner f (idx b k 1)),P (q.corner f (idx b k 2)),
        P (q.corner f (idx b k 3))} : Set Space) =
        {P (q.corner f 0),P (q.corner f 1),P (q.corner f 2),P (q.corner f 3)} ∧
      ∀ x, sgn (orient (P (q.corner f (idx b k 0))) (P (q.corner f (idx b k 1)))
        (P (q.corner f (idx b k 3))) x) =
        sg b * sgn (orient (P (q.corner f 0)) (P (q.corner f 1)) (P (q.corner f 3)) x) :=
    relabel (fun i => P (q.corner f i)) (h.crossed f) b k
  have nz (f : F) : orient (P (q.corner f (idx (fw f) (md f) 0)))
      (P (q.corner f (idx (fw f) (md f) 1))) (P (q.corner f (idx (fw f) (md f) 3))) o ≠ 0 := by
    intro e
    have t := (lab f (fw f) (md f)).2.2 o
    rw [e,sgn_zero,sgn_pos (h.seen f),mul_one] at t
    cases hf : fw f <;> rw [hf] at t <;> exact absurd t (by decide)
  choose s hA hB hC hD hO using fun f => (lab f (fw f) (md f)).1.shape (nz f)
  have hsign (f : F) : sign (s f) = sg (fw f) := by
    unfold sign
    rw [hA,hB,hD,hO,(lab f (fw f) (md f)).2.2 o,sgn_pos (h.seen f),mul_one]
  -- The common side has the same red end and the same blue end in both faces.
  have fA (f : F) : (s (m f)).A = (s f).A := by
    rw [hA,hA,(q.read (m f) (md (m f)) (fw (m f)) rfl).1,(q.read f (md f) (fw f) rfl).1,
      ← hmd f,q.rEnd_across]
  have fB (f : F) : (s (m f)).B = (s f).B := by
    rw [hB,hB,(q.read (m f) (md (m f)) (fw (m f)) rfl).2.1,(q.read f (md f) (fw f) rfl).2.1,
      ← hmd f,q.bEnd_across]
  -- The three other sides of every face, and the same sides in the neighbouring faces.
  let δ : F × Fin 3 → F × Fin 4 := fun t => (t.1,md t.1 + off (fw t.1) t.2)
  have δ_ne (t : F × Fin 3) : (q.across (δ t)).2 ≠ md (q.across (δ t)).1 := by
    intro e
    have e1 : q.across (δ t) = ((q.across (δ t)).1,md (q.across (δ t)).1) := Prod.ext rfl e
    have e2 : δ t = q.across ((q.across (δ t)).1,md (q.across (δ t)).1) := by
      rw [← e1,q.across_across]
    rw [hmd] at e2
    have f1 : t.1 = m (q.across (δ t)).1 := congrArg Prod.fst e2
    have f2 : md t.1 + off (fw t.1) t.2 = md (m (q.across (δ t)).1) := congrArg Prod.snd e2
    rw [← f1] at f2
    exact off_ne _ _ (add_left_cancel (f2.trans (add_zero _).symm))
  let flipF : F × Fin 3 → F × Fin 3 := fun t => ((q.across (δ t)).1,
    unoff (fw (q.across (δ t)).1) ((q.across (δ t)).2 - md (q.across (δ t)).1))
  have δ_flip (t : F × Fin 3) : δ (flipF t) = q.across (δ t) := by
    apply Prod.ext
    · rfl
    · change md (q.across (δ t)).1 + off (fw (q.across (δ t)).1)
        (unoff (fw (q.across (δ t)).1) ((q.across (δ t)).2 - md (q.across (δ t)).1)) =
        (q.across (δ t)).2
      rw [off_unoff _ _ (sub_ne_zero.mpr (δ_ne t)),add_sub_cancel]
  have δ_inj : Function.Injective δ := by
    rintro ⟨f,j⟩ ⟨f',j'⟩ e
    have e1 : f = f' := congrArg Prod.fst e
    subst e1
    have e2 : md f + off (fw f) j = md f + off (fw f) j' := congrArg Prod.snd e
    have e3 := congrArg (unoff (fw f)) (add_left_cancel e2)
    rw [unoff_off,unoff_off] at e3
    rw [e3]
  have flip_flip (t : F × Fin 3) : flipF (flipF t) = t :=
    δ_inj (by rw [δ_flip,δ_flip,q.across_across])
  have hred (f : F) (j : Fin 3) : redAt (s f) j = P (q.rEnd (δ (f,j))) := by
    have t := ((q.read f (md f) (fw f) rfl).2.2 j).1
    change redAt (s f) j = P (q.rEnd (f,md f + off (fw f) j))
    rw [← t]
    unfold redAt
    rw [hC,hA]
    fin_cases j <;> rfl
  have hblue (f : F) (j : Fin 3) : blueAt (s f) j = P (q.bEnd (δ (f,j))) := by
    have t := ((q.read f (md f) (fw f) rfl).2.2 j).2.1
    change blueAt (s f) j = P (q.bEnd (f,md f + off (fw f) j))
    rw [← t]
    unfold blueAt
    rw [hB,hD]
    fin_cases j <;> rfl
  have hside (f : F) (j : Fin 3) :
      sideSign (s f) j = if q.red (q.tail (δ (f,j))) then -1 else 1 := by
    have t := ((q.read f (md f) (fw f) rfl).2.2 j).2.2
    change sideSign (s f) j = if q.red (q.tail (f,md f + off (fw f) j)) then -1 else 1
    rw [← t]
    unfold sideSign
    rw [hsign]
  -- Number the pairs.
  let ψ : {f : F // r f = true} × Bool → F := fun x => if x.2 then x.1.val else m x.1.val
  have ψ_inj : Function.Injective ψ := by
    rintro ⟨x,b⟩ ⟨y,c⟩ e
    cases b <;> cases c
    · have e' : m x.val = m y.val := e
      rw [Subtype.ext (inv.injective e')]
    · have e' : m x.val = y.val := e
      have t := hr x.val
      rw [e',y.2,x.2] at t
      exact absurd t (by decide)
    · have e' : x.val = m y.val := e
      have t := hr y.val
      rw [← e',y.2,x.2] at t
      exact absurd t (by decide)
    · have e' : x.val = y.val := e
      rw [Subtype.ext e']
  have ψ_surj : Function.Surjective ψ := by
    intro f
    cases hf : r f
    · exact ⟨(⟨m f,by rw [hr,hf]; rfl⟩,false),inv f⟩
    · exact ⟨(⟨f,hf⟩,true),rfl⟩
  let Ψ : {f : F // r f = true} × Bool ≃ F := Equiv.ofBijective ψ ⟨ψ_inj,ψ_surj⟩
  have count : Fintype.card {f : F // r f = true} = n := by
    have t := Fintype.card_congr Ψ
    rw [Fintype.card_prod,Fintype.card_bool,card] at t
    omega
  let φ : Fin n × Bool ≃ F :=
    ((Fintype.equivFinOfCardEq count).symm.prodCongr (Equiv.refl Bool)).trans Ψ
  have hφ (k : Fin n) : φ (k,false) = m (φ (k,true)) := rfl
  refine ⟨fun i => s (φ i),φ,?_,?_,?_⟩
  · exact
    { nz := fun i => by rw [hA,hB,hD,hO]; exact nz (φ i)
      apex := fun i => hO (φ i)
      a := fun k => by rw [hφ k]; exact (fA _).symm
      b := fun k => by rw [hφ k]; exact (fB _).symm
      opposite := fun k => by rw [hφ k,hsign,hsign,hfw,sg_not]
      flip := fun t => (φ.symm (flipF (φ t.1,t.2)).1,(flipF (φ t.1,t.2)).2)
      back := fun t => by
        apply Prod.ext
        · change φ.symm (flipF (φ (φ.symm (flipF (φ t.1,t.2)).1),(flipF (φ t.1,t.2)).2)).1 = t.1
          rw [φ.apply_symm_apply,flip_flip,φ.symm_apply_apply]
        · change (flipF (φ (φ.symm (flipF (φ t.1,t.2)).1),(flipF (φ t.1,t.2)).2)).2 = t.2
          rw [φ.apply_symm_apply,flip_flip]
      sameRed := fun t => by
        change redAt (s (φ (φ.symm (flipF (φ t.1,t.2)).1))) (flipF (φ t.1,t.2)).2 =
          redAt (s (φ t.1)) t.2
        rw [φ.apply_symm_apply,hred,hred,δ_flip,q.rEnd_across]
      sameBlue := fun t => by
        change blueAt (s (φ (φ.symm (flipF (φ t.1,t.2)).1))) (flipF (φ t.1,t.2)).2 =
          blueAt (s (φ t.1)) t.2
        rw [φ.apply_symm_apply,hblue,hblue,δ_flip,q.bEnd_across]
      otherSide := fun t => by
        change sideSign (s (φ (φ.symm (flipF (φ t.1,t.2)).1))) (flipF (φ t.1,t.2)).2 =
          -sideSign (s (φ t.1)) t.2
        rw [φ.apply_symm_apply,hside,hside,δ_flip,q.across_tail,q.head_red]
        cases q.red (q.tail (δ (φ t.1,t.2))) <;> rfl }
  · intro i
    rw [hA,hB,hC,hD]
    exact (lab (φ i) _ _).2.1
  · intro i e
    have t := (lab (φ i) (fw (φ i)) (md (φ i))).2.2 e.eye
    unfold orient at t
    unfold Test.quad
    rw [hsign,hA,hB,hC,hD,(lab (φ i) (fw (φ i)) (md (φ i))).2.1,t,← mul_assoc,
      mul_comm (sg _) (e.w _),mul_assoc,← mul_assoc (sg _),sg_sq,one_mul]

/-- **Star-shaped surfaces.** An even number `2n` of quadrilaterals form an oriented closed
surface with a two-colouring. Their diagonals meet and one point sees all of them from the same
side. Then `385 n` cells realize the oriented quadrilaterals. No solid is mentioned yet, and the
surface need not be convex. -/
theorem Star.realizes (h : q.Star P o) {n : ℕ} (card : Fintype.card F = 2*n) :
    Realizes (385*n) (fun e => ∑ f, e.quad (P (q.corner f 0)) (P (q.corner f 1))
      (P (q.corner f 2)) (P (q.corner f 3))) := by
  obtain ⟨s,φ,pr,_,eq⟩ := h.pairing card
  apply pr.realizes.pointwise
  intro e
  rw [← Equiv.sum_comp φ]
  exact Finset.sum_congr rfl (fun i _ => eq i e)

/-- The cells of `Star.realizes` with their wall planes (`Atlas`), which `glue` needs, on a solid
whose boundary is the union of the faces. `close` turns a trace into a mesh: it is `mesh_of_trace`
on a convex solid and `mesh_of_view` on a star-shaped solid. -/
theorem Star.closes {K : Set Space} (h : q.Star P o) {n : ℕ} (card : Fintype.card F = 2*n)
    (f0 : F) (close : ∀ a : Atlas (Fin (385*n)), Trace a K → Mesh a.v K)
    (skin : frontier K = ⋃ f, q.face P f)
    (extreme : ∀ f g, f ≠ g → IsExtreme ℝ (q.face P f) (q.face P f ∩ q.face P g))
    (proper : ∀ f g, f ≠ g → ∃ x ∈ q.face P f, x ∉ q.face P g) :
    ∃ a : Atlas (Fin (385*n)), Mesh a.v K ∧
      (∀ f, ∃ j w, wallQuad (a.v j) w = q.face P f) ∧
      (∀ j c, a.v j c ∈ frontier K → ∃ f k, a.v j c = P (q.corner f k)) := by
  obtain ⟨s,φ,pr,set,_⟩ := h.pairing card
  have same (i : Fin n × Bool) : quad (s i) = q.face P (φ i) := by
    unfold quad face
    rw [set i]
  have skin' : frontier K = ⋃ i, quad (s i) := by
    simp_rw [same]
    rw [skin]
    exact (φ.surjective.iUnion_comp _).symm
  obtain ⟨t,mesh,full,old⟩ := pr.closes (φ.symm f0) close skin'
    (fun i j ne => by rw [same,same]; exact extreme _ _ (φ.injective.ne ne))
    (fun i j ne => by rw [same,same]; exact proper _ _ (φ.injective.ne ne))
  refine ⟨t,mesh,fun f => ?_,fun j c hc => ?_⟩
  · obtain ⟨j,w,e⟩ := full (φ.symm f)
    rw [same,φ.apply_symm_apply] at e
    exact ⟨j,w,e⟩
  · obtain ⟨i,hi⟩ := old j c hc
    rw [set i] at hi
    simp only [mem_insert_iff,mem_singleton_iff] at hi
    rcases hi with e|e|e|e
    · exact ⟨φ i,0,e⟩
    · exact ⟨φ i,1,e⟩
    · exact ⟨φ i,2,e⟩
    · exact ⟨φ i,3,e⟩

/-- The mesh of `Star.mesh` with the wall planes of its cells. -/
theorem Star.framed {K : Set Space} (h : q.Star P o) {n : ℕ} (card : Fintype.card F = 2*n)
    (f0 : F) (hk : IsCompact K) (cv : Convex ℝ K) (ho : o ∈ K)
    (skin : frontier K = ⋃ f, q.face P f)
    (extreme : ∀ f g, f ≠ g → IsExtreme ℝ (q.face P f) (q.face P f ∩ q.face P g))
    (proper : ∀ f g, f ≠ g → ∃ x ∈ q.face P f, x ∉ q.face P g) :
    ∃ a : Atlas (Fin (385*n)), Mesh a.v K ∧
      (∀ f, ∃ j w, wallQuad (a.v j) w = q.face P f) ∧
      (∀ j c, a.v j c ∈ frontier K → ∃ f k, a.v j c = P (q.corner f k)) :=
  h.closes card f0 (fun _ t => mesh_of_trace t hk.isClosed cv ho) skin extreme proper

/-- The mesh of `Star.meshView` with the wall planes of its cells. -/
theorem Star.framedView {K : Set Space} (h : q.Star P o) {n : ℕ}
    (card : Fintype.card F = 2*n) (f0 : F) (v : View K o)
    (skin : frontier K = ⋃ f, q.face P f)
    (extreme : ∀ f g, f ≠ g → IsExtreme ℝ (q.face P f) (q.face P f ∩ q.face P g))
    (proper : ∀ f g, f ≠ g → ∃ x ∈ q.face P f, x ∉ q.face P g) :
    ∃ a : Atlas (Fin (385*n)), Mesh a.v K ∧
      (∀ f, ∃ j w, wallQuad (a.v j) w = q.face P f) ∧
      (∀ j c, a.v j c ∈ frontier K → ∃ f k, a.v j c = P (q.corner f k)) :=
  h.closes card f0 (fun _ t => mesh_of_view t v) skin extreme proper

/-- **Convex solids with any even number of faces.** In addition, let a compact convex solid have
the union of the faces as its boundary, with the same contact hypotheses as `Envelope` (faces in
one plane are allowed). Then the `385 n` cells are a face-to-face mesh of the solid. Every face is
one whole cell face, no mesh vertex on the boundary is new, and every trilinear cell map is a
homeomorphism with a determinant of one sign. -/
theorem Star.mesh {K : Set Space} (h : q.Star P o) {n : ℕ} (card : Fintype.card F = 2*n)
    (f0 : F) (hk : IsCompact K) (cv : Convex ℝ K) (ho : o ∈ K)
    (skin : frontier K = ⋃ f, q.face P f)
    (extreme : ∀ f g, f ≠ g → IsExtreme ℝ (q.face P f) (q.face P f ∩ q.face P g))
    (proper : ∀ f g, f ≠ g → ∃ x ∈ q.face P f, x ∉ q.face P g) :
    ∃ t : Fin (385*n) → Corner → Space, Mesh t K ∧
      (∀ f, ∃ j w, wallQuad (t j) w = q.face P f) ∧
      (∀ j c, t j c ∈ frontier K → ∃ f k, t j c = P (q.corner f k)) ∧
      (∀ j, Trilinear.RegularQ1 (t j) ∧ Trilinear.HomeomorphicQ1 (t j)) := by
  obtain ⟨a,m,full,old⟩ := h.framed card f0 hk cv ho skin extreme proper
  exact ⟨a.v,m,full,old,fun j => ⟨Trilinear.signed (a.frame j),Trilinear.physical (a.frame j)⟩⟩

/-- **Star-shaped solids with any even number of faces.** The solid need not be convex. It is
compact, the point `o` is interior, and the segment from `o` to a boundary point meets the boundary
only at its end (`View`). Its boundary is the union of the faces, with the same contact hypotheses
as before. Then the `385 n` cells are a face-to-face mesh of the solid. Every face is one whole
cell face, no mesh vertex on the boundary is new, and every trilinear cell map is a homeomorphism
with a determinant of one sign. -/
theorem Star.meshView {K : Set Space} (h : q.Star P o) {n : ℕ} (card : Fintype.card F = 2*n)
    (f0 : F) (v : View K o)
    (skin : frontier K = ⋃ f, q.face P f)
    (extreme : ∀ f g, f ≠ g → IsExtreme ℝ (q.face P f) (q.face P f ∩ q.face P g))
    (proper : ∀ f g, f ≠ g → ∃ x ∈ q.face P f, x ∉ q.face P g) :
    ∃ t : Fin (385*n) → Corner → Space, Mesh t K ∧
      (∀ f, ∃ j w, wallQuad (t j) w = q.face P f) ∧
      (∀ j c, t j c ∈ frontier K → ∃ f k, t j c = P (q.corner f k)) ∧
      (∀ j, Trilinear.RegularQ1 (t j) ∧ Trilinear.HomeomorphicQ1 (t j)) := by
  obtain ⟨a,m,full,old⟩ := h.framedView card f0 v skin extreme proper
  exact ⟨a.v,m,full,old,fun j => ⟨Trilinear.signed (a.frame j),Trilinear.physical (a.frame j)⟩⟩
end Surface
end
end HexMesh.Cone.General

#print axioms HexMesh.Cone.General.Surface.Star.pairing
#print axioms HexMesh.Cone.General.Surface.Star.realizes
#print axioms HexMesh.Cone.General.Surface.Star.framed
#print axioms HexMesh.Cone.General.Surface.Star.mesh
#print axioms HexMesh.Cone.General.Surface.Star.meshView
