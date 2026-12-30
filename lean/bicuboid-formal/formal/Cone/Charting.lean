import Cone.Motor
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell
set_option maxHeartbeats 1800000

def charge (p : Positions) (o : Space) (i : Face) (e : Test) :=
  sense p o i * footprint p e i

structure Tile (Ω : Set Space) (o a b c d : Space) (m : ℤ) (g : Test → ℤ) : Prop where
  diag : D a b c d
  spin : J a b d o = m
  support : ∃ l, Support Ω o a b c d l
  cost : ∀ z, J a b d o * z.quad a b c d = g z

variable {p : Positions} {o a b c d : Space} {Ω : Set Space} {m : ℤ} {g : Test → ℤ}
lemma Tile.rot (h : Tile Ω o a b c d m g) : Tile Ω o b c d a m g := by
  obtain ⟨l,t⟩ := h.support
  exact ⟨h.diag.rot,(h.diag.shift _).trans h.spin,
    ⟨l,t.pos,t.b0,t.c0,t.d0,t.a0,t.nonneg⟩,fun z => by rw [h.diag.rotQ,h.diag.shift,h.cost]⟩
lemma Tile.flip (h : Tile Ω o a b c d m g) : Tile Ω o a d c b (-m) g := by
  obtain ⟨l,t⟩ := h.support
  have spin : J a d b o = -J a b d o := by rw [J,J,side_flip,sgn_minus]
  exact ⟨h.diag.flip,by rw [spin,h.spin],⟨l,t.pos,t.a0,t.d0,t.c0,t.b0,t.nonneg⟩,
    fun z => by rw [h.diag.flipQ,spin,neg_mul_neg,h.cost]⟩

structure Picture (p : Positions) (o : Space) (Ω : Set Space) : Prop where
  good : Admissible p o
  points : ∀ i, p i ∈ Ω
  support : ∀ i, ∃ l, Support Ω o (p (face i).a) (p (face i).b) (p (face i).c) (p (face i).d) l
lemma picture (e : Embedded p Ω) (k : IsCompact Ω) (cv : Convex ℝ Ω)
    (ho : o ∈ interior Ω) (ad : Admissible p o) : Picture p o Ω := by
  refine ⟨ad,all_vertices e k,fun i => ?_⟩
  apply supports k cv ho (e.side i) _ _ _ _ (ad.1 i) (ad.2.1 i)
  · exact convex_convexHull _ _
  all_goals rw [corners]; apply subset_convexHull; simp

lemma Picture.tile (h : Picture p o Ω) (i : Face) :
    Tile Ω o (p (face i).a) (p (face i).b) (p (face i).c) (p (face i).d)
      (winding i*sense p o 0) (charge p o i) :=
  ⟨h.good.1 i,h.good.2.2 i,h.support i,fun _ => rfl⟩

lemma Picture.upper (h : Picture p o Ω) : Upper p o Ω :=
  ⟨(panels h.good).1,h.support 0,(h.tile 4).rot.rot.rot.flip.support,(h.tile 3).rot.support⟩
lemma Picture.lower (h : Picture p o Ω) : Lower p o Ω :=
  ⟨(panels h.good).2,h.support 6,(h.tile 9).rot.rot.rot.support,(h.tile 5).rot.rot.rot.flip.support⟩

lemma Picture.move {u : ℤ} {t : Positions} {j : Face → Face}
    (nz : u ≠ 0) (mem : ∀ i, t i ∈ Ω)
    (sum : ∀ x : Face → ℤ, ∑ i, x (j i) = ∑ i, x i)
    (grid : ∀ i, Tile Ω o (t (face i).a) (t (face i).b) (t (face i).c) (t (face i).d)
      (winding i*u) (charge p o (j i))) : Picture t o Ω ∧ outside t o = outside p o := by
  have eq (i : Face) : sense t o i = winding i * u := (grid i).spin
  have e0 : sense t o 0 = u := by rw [eq]; exact one_mul _
  refine ⟨⟨⟨fun i => (grid i).diag,fun i => ?_,fun i => by rw [eq,e0]⟩,mem,
      fun i => (grid i).support⟩,?_⟩
  · rw [eq]
    exact mul_ne_zero (by fin_cases i <;> decide) nz
  · funext z
    exact (Finset.sum_congr rfl (fun i _ => (grid i).cost z)).trans (sum (fun i => charge p o i z))

end
end HexMesh.Cone.Collar
