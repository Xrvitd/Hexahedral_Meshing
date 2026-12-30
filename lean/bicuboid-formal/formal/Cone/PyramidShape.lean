import Cone.Physical
namespace HexMesh.Cone
noncomputable section
open Set Proj

def independentBase {A B D O : Space}
    (h : AffineIndependent ℝ (![A,B,D,O] : Fin 4 → Space)) : Base where
  A := A
  B := B
  D := D
  O := O
  independent := by
    intro a b d o eq
    have t : a*1+b*1+d*1+o*1=(0:ℝ) := congrFun eq 3
    let w : Fin 4 → ℝ := ![a,b,d,o]
    have sw : ∑ i, w i = 0 := by
      rw [Fin.sum_univ_four]
      change a+b+d+o = 0
      simpa using t
    have sp : ∑ i, w i • (![A,B,D,O] : Fin 4 → Space) i = 0 := by
      rw [Fin.sum_univ_four]
      change a • A + b • B + d • D + o • O = 0
      funext i
      fin_cases i
      · exact congrFun eq 0
      · exact congrFun eq 1
      · exact congrFun eq 2
    have f := affineIndependent_iff.mp h _ _ sw sp
    exact ⟨f 0 (Finset.mem_univ _),f 1 (Finset.mem_univ _),
      f 2 (Finset.mem_univ _),f 3 (Finset.mem_univ _)⟩

lemma inputShape {A B C D O : Space}
    (h : AffineIndependent ℝ (![A,B,D,O] : Fin 4 → Space))
    (e : (openSegment ℝ A C ∩ openSegment ℝ B D).Nonempty) :
    ∃ p : Shape, p.A=A ∧ p.B=B ∧ p.C=C ∧ p.D=D ∧ p.O=O := by
  obtain ⟨x,⟨a,c,ha,hc,ac,e1⟩,⟨b,d,hb,hd,bd,e2⟩⟩ := e
  have v : a • hom A + c • hom C = b • hom B + d • hom D := by
    rw [←hom_blend _ _ _ _ ac,←hom_blend _ _ _ _ bd,e1,e2]
  have w := congrArg (fun u : H => a⁻¹ • u) v
  dsimp only at w
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    inv_mul_cancel₀ ha.ne',one_smul] at w
  refine ⟨⟨independentBase h,C,a⁻¹*b,a⁻¹*c,a⁻¹*d,
    mul_pos (inv_pos.mpr ha) hb,mul_pos (inv_pos.mpr ha) hc,
    mul_pos (inv_pos.mpr ha) hd,w⟩,rfl,rfl,rfl,rfl,rfl⟩

def wallQuad (v : Corner → Space) (s : Side) := part v (fun c => OnSide c s)

def rimBase : Side := (2,false)

lemma FrameData.base_image (p : FrameData) {v : Corner → Space}
    (h : body v ⊆ squareCone)
    (e : wallQuad v rimBase = convexHull ℝ ({a0,b0,c0,d0} : Set Space)) :
    wallQuad (fun c => act p.chart (v c)) rimBase =
    convexHull ℝ ({p.A,p.B,p.C,p.D} : Set Space) := by
  have sub : {a0,b0,c0,d0} ⊆ good p.chart := by
    apply Set.Subset.trans _ p.cornerFacts.1
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at *
    exact hx.imp_right (Or.imp_right (Or.imp_right (fun hh => Or.inl hh)))
  unfold wallQuad at *
  rw [part_eq p.chart (h.trans p.positive),e,image_hull p.chart sub]
  have c := map_corner (mul_pos p.alpha.pos p.hc) p.atC
  unfold FrameData.chart at c
  simp only [image_insert_eq,image_singleton,FrameData.chart,
    (map_corner p.alpha.pos (p.atA p.alpha p.hb p.hd)).2,
    (map_corner (mul_pos p.alpha.pos p.hb) (p.atB p.alpha p.hb p.hd)).2,c.2,
    (map_corner (mul_pos p.alpha.pos p.hd) (p.atD p.alpha p.hb p.hd)).2]

end
end HexMesh.Cone
