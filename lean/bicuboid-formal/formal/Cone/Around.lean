import Cone.Sides

namespace HexMesh.Cone.Shell
noncomputable section
open Set

def Quad.third (q : Quad) : SideId → Id
  | 0 | 1 => q.d
  | _ => q.b

def sense (p : Positions) (o : Space) (i : Face) :=
  sgn (orient (p (face i).a) (p (face i).b) (p (face i).d) o)
def fromEdge (p : Positions) (o : Space) (i : Face) (k : SideId) :=
  let r := (face i).rib k
  orient (p r.red) (p r.blue) (p ((face i).third k)) o
def polarity : SideId → ℤ
  | 0 | 2 => 1
  | _ => -1

variable {p : Positions} {o : Space} {Ω : Set Space}
lemma side_flip (a b d o : Space) : orient a d b o = - orient a b d o := by
  simp only [orient,vol,four,det3]; ring

lemma side_cross (a b c d o : Space) {u v w : ℝ}
    (h : hom a + v • hom c = u • hom b + w • hom d) :
    v * orient c b d o = -orient a b d o := by
  have h' : v • hom c = u • hom b + w • hom d - hom a := by rw [←h]; abel
  have k := vol_scale (hom c) (hom b) (hom d) (hom o) v 1 1 1
  simp only [one_smul,mul_one,h'] at k
  rw [orient,←k]
  simp only [vol,orient,asRow,four,det3,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma sense_ne {i : Face} (r : Regular p o i) : sense p o i ≠ 0 := sgn_ne (orient_nz r.full)
lemma edge_sign {i : Face} (r : Regular p o i) (k : SideId) :
    sgn (fromEdge p o i k) = polarity k * sense p o i := by
  obtain ⟨q,ha,hb,hc,hd,ho⟩ := inputShape r.full r.diagonal
  have e := q.diagonal
  rw [ha,hb,hc,hd] at e
  have cross := congrArg sgn (side_cross _ _ _ _ o e)
  rw [sgn_mul,sgn_pos q.hc,one_mul,sgn_minus] at cross
  fin_cases k <;> simp [fromEdge,Quad.rib,Quad.third,polarity,sense]
  · exact cross
  · rw [side_flip,sgn_minus,cross,_root_.neg_neg]
  · rw [side_flip,sgn_minus]

lemma other (i : Face) (k : SideId) :
    p ((face i).rib k).red ∈ surface p i ∧ p ((face i).rib k).blue ∈ surface p i ∧
      p ((face i).third k) ∈ surface p i := by
  have mem (x : Id) (h : x ∈ (face i).ids) : p x ∈ surface p i :=
    subset_convexHull ℝ _ ⟨_,h,rfl⟩
  fin_cases k <;> exact ⟨mem _ (by simp [Quad.rib,Quad.ids]),mem _ (by simp [Quad.rib,Quad.ids]),
    mem _ (by simp [Quad.third,Quad.ids])⟩

def touches (i j : Face) (k l : SideId) :=
  i ≠ j ∧ ((face i).rib k).red = ((face j).rib l).red ∧
    ((face i).rib k).blue = ((face j).rib l).blue ∧
    ∀ v, v ∈ (face i).ids → v ∈ (face j).ids → v ∈ ((face i).rib k).ids
instance (i j : Face) (k l : SideId) : Decidable (touches i j k l) := by
  unfold touches Quad.ids Rib.ids; infer_instance

lemma link (e : Embedded p Ω) (v : View Ω o) (r : ∀ i, Regular p o i)
    (i j : Face) (k l : SideId) (h : touches i j k l) :
    polarity l * sense p o j = -(polarity k * sense p o i) := by
  have ne (i : Face) (k : SideId) : fromEdge p o i k ≠ 0 := by
    intro hn
    have he := edge_sign (r i) k
    rw [hn,sgn_zero] at he
    exact mul_ne_zero (by fin_cases k <;> decide : polarity k ≠ 0) (sense_ne (r i)) he.symm
  rw [←edge_sign (r i),←edge_sign (r j)]
  obtain ⟨a,b,d⟩ := other (p:=p) i k
  obtain ⟨g,f,y⟩ := other (p:=p) j l
  have nj := ne j l
  unfold fromEdge at nj ⊢
  dsimp only at nj ⊢
  rw [←h.2.1,←h.2.2.1] at nj ⊢
  rw [←h.2.1] at g; rw [←h.2.2.1] at f
  apply divide_edge v (e.side i) (e.side j) (convex_convexHull _ _) (convex_convexHull _ _)
    a b d g f y _ (ne i k) nj
  rw [e.meet _ _ h.1]
  apply convexHull_mono
  rintro _ ⟨x,hx,rfl⟩
  have rel := h.2.2.2 x hx.1 hx.2
  simp only [Rib.ids,mem_insert_iff,mem_singleton_iff] at rel ⊢
  exact rel.imp (congrArg p) (congrArg p)

def winding : Face → ℤ
  | 0 | 2 | 4 | 7 | 9 => 1
  | _ => -1

lemma coherent (e : Embedded p Ω) (v : View Ω o) (r : ∀ i, Regular p o i) (i : Face) :
    sense p o i = winding i * sense p o 0 := by
  have a := link e v r 0 1 0 0 (by decide +kernel)
  have b := link e v r 0 2 2 1 (by decide +kernel)
  have c := link e v r 0 3 3 1 (by decide +kernel)
  have d := link e v r 0 4 1 2 (by decide +kernel)
  have f := link e v r 1 8 2 1 (by decide +kernel)
  have g := link e v r 2 7 3 2 (by decide +kernel)
  have j := link e v r 3 9 3 1 (by decide +kernel)
  have m := link e v r 4 5 0 0 (by decide +kernel)
  have n := link e v r 8 6 3 2 (by decide +kernel)
  simp [polarity] at a b c d f g j m n
  fin_cases i <;> simp [winding] <;> omega
end
end HexMesh.Cone.Shell
