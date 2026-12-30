import Cone.Boundary

/-! Relating two orders of the same ten quadrilaterals. This gives a
direct corollary for the hypotheses of the 8744-cell theorem. -/
namespace HexMesh.Cone
noncomputable section
open Set Proj

namespace Shell
def Good (a b c d o : Space) : Prop :=
  AffineIndependent ℝ (![a,b,d,o] : Fin 4 → Space) ∧
    (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty

private lemma to_affine {a b d o : Space}
    (h : ∀ i j k l : ℝ, i • hom a + j • hom b + k • hom d + l • hom o = 0 →
      i=0 ∧ j=0 ∧ k=0 ∧ l=0) : AffineIndependent ℝ (![a,b,d,o] : Fin 4 → Space) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv
  rw [Finset.univ.weightedVSub_eq_linear_combination hw,Fin.sum_univ_four] at hv
  change w 0 • a + w 1 • b + w 2 • d + w 3 • o = 0 at hv
  rw [Fin.sum_univ_four] at hw
  have H : w 0 • hom a + w 1 • hom b + w 2 • hom d + w 3 • hom o = 0 := by
    funext u
    fin_cases u
    · exact congrFun hv 0
    · exact congrFun hv 1
    · exact congrFun hv 2
    · simpa [hom] using hw
  obtain ⟨e,f,g,t⟩ := h _ _ _ _ H
  intro i
  fin_cases i <;> first | exact e | exact f | exact g | exact t

variable {a b c d o : Space}
lemma Good.flip (h : Good a b c d o) : Good a d c b o := by
  constructor
  · apply to_affine
    intro i j k l e
    have hg := (independentBase h.1).independent i k j l
    have eq : i • hom a + k • hom b + j • hom d + l • hom o = 0 := by
      rw [←e]
      ac_rfl
    obtain ⟨p,q,r,s⟩ := hg eq
    exact ⟨p,r,q,s⟩
  · rw [openSegment_symm ℝ d b]
    exact h.2

lemma Good.turn (h : Good a b c d o) : Good b c d a o := by
  constructor
  · obtain ⟨p,rfl,rfl,rfl,rfl,rfl⟩ := inputShape h.1 h.2
    apply to_affine
    intro i j k l e
    have v := p.diagonal
    have e' : (k*p.c-j) • hom p.A + (i*p.c+j*p.b) • hom p.B +
        (j*p.d) • hom p.D + (l*p.c) • hom p.O = 0 := by
      funext u
      have e1 := congrFun e u
      have e2 := congrFun v u
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at *
      linear_combination p.c*e1 - j*e2
    obtain ⟨e0,e1,e2,e3⟩ := p.independent _ _ _ _ e'
    have hj := (mul_eq_zero.mp e2).resolve_right p.hd.ne'
    simp only [hj,zero_mul,add_zero,sub_zero] at e0 e1
    exact ⟨(mul_eq_zero.mp e1).resolve_right p.hc.ne',hj,
      (mul_eq_zero.mp e0).resolve_right p.hc.ne',(mul_eq_zero.mp e3).resolve_right p.hc.ne'⟩
  · rw [openSegment_symm ℝ c a,inter_comm]
    exact h.2

namespace Original
def face : Face → Quad
  | 0 => ⟨0,1,2,3⟩
  | 1 => ⟨0,1,5,4⟩
  | 2 => ⟨8,9,10,11⟩
  | 3 => ⟨8,9,5,4⟩
  | 4 => ⟨5,6,2,1⟩
  | 5 => ⟨5,6,10,9⟩
  | 6 => ⟨7,6,2,3⟩
  | 7 => ⟨7,6,10,11⟩
  | 8 => ⟨7,4,0,3⟩
  | 9 => ⟨7,4,8,11⟩

def surface (p : Positions) (i : Face) := convexHull ℝ (p '' (face i).ids)

structure Regular (p : Positions) (o : Space) (i : Face) : Prop where
  full : AffineIndependent ℝ
    (![p (face i).a,p (face i).b,p (face i).d,o] : Fin 4 → Space)
  diagonal : (openSegment ℝ (p (face i).a) (p (face i).c) ∩
    openSegment ℝ (p (face i).b) (p (face i).d)).Nonempty

structure Embedded (p : Positions) (Ω : Set Space) : Prop where
  skin : frontier Ω = ⋃ i, surface p i
  meet : ∀ i j, i ≠ j → surface p i ∩ surface p j =
    convexHull ℝ (p '' ((face i).ids ∩ (face j).ids))
  extreme : ∀ i j, i ≠ j → IsExtreme ℝ (surface p i) (surface p i ∩ surface p j)
  proper : ∀ i j, i ≠ j → ∃ q ∈ surface p i, q ∉ surface p j

def order : Face ≃ Face where
  toFun := ![0,6,1,8,4,5,2,3,7,9]
  invFun := ![0,2,6,7,4,5,1,8,3,9]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem same_ids (i : Face) : (Shell.face i).ids = (face (order i)).ids := by
  apply Set.ext
  revert i
  unfold Quad.ids
  decide +kernel

theorem same_surface (p : Positions) (i : Face) :
    Shell.surface p i = surface p (order i) := by
  unfold Shell.surface surface
  rw [same_ids]

theorem embedded {p : Positions} {Ω : Set Space} (e : Embedded p Ω) : Shell.Embedded p Ω where
  skin := by
    simp_rw [same_surface]
    rw [e.skin]
    exact (order.surjective.iUnion_comp _).symm
  meet := by
    intro i j ne
    rw [same_surface,same_surface,same_ids,same_ids]
    exact e.meet _ _ (order.injective.ne ne)
  extreme := by
    intro i j ne
    rw [same_surface,same_surface]
    exact e.extreme _ _ (order.injective.ne ne)
  proper := by
    intro i j ne
    rw [same_surface,same_surface]
    exact e.proper _ _ (order.injective.ne ne)

lemma from_good {p : Positions} {i : Face}
    (h : Good (p (Shell.face i).a) (p (Shell.face i).b) (p (Shell.face i).c) (p (Shell.face i).d) o) :
    Shell.Regular p o i := ⟨h.1,h.2⟩

theorem regular {p : Positions} (h : ∀ i, Regular p o i) (i : Face) :
    Shell.Regular p o i := by
  have g (j : Face) : Good (p (face j).a) (p (face j).b) (p (face j).c) (p (face j).d) o :=
    ⟨(h j).full,(h j).diagonal⟩
  apply from_good
  fin_cases i
  · exact (g 0).turn.turn.turn.flip
  · exact (g 6).turn.turn.turn.flip
  · exact (g 1).turn.turn.turn
  · exact (g 8).turn
  · exact (g 4).turn.flip
  · exact (g 5).turn.flip
  · exact (g 2).turn.flip
  · exact (g 3).turn.flip
  · exact (g 7).turn.turn.turn
  · exact (g 9).turn.turn.turn

theorem same_input {p : Positions} {Ω : Set Space} 
    (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) :
    ∃ v : Fin 835 → Corner → Space, Mesh v Ω ∧
      (∀ i, ∃ j s, wallQuad (v j) s = surface p i) ∧
      (∀ i a, v i a ∈ frontier Ω → v i a ∈ range p) := by
  obtain ⟨v,m,f,b⟩ := intact (embedded e) k c h (regular r)
  refine ⟨v,m,?_,b⟩
  intro i
  obtain ⟨j,s,eq⟩ := f (order.symm i)
  exact ⟨j,s,by rw [eq,same_surface,order.apply_symm_apply]⟩
end Original
end Shell
end
end HexMesh.Cone
