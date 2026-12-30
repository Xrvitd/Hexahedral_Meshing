import Cone.DriftBound
namespace HexMesh.Cone.Collar.Crown
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2200000
set_option maxRecDepth 3600
variable {p : Positions} {o x : Space} {Ω : Set Space} {n : FormH}

/-- The first five cells push the upper cap and its four walls.
    A sixth cell caps the image, leaving the five lower faces untouched. -/
def moved (p : Positions) (o : Space) (n : FormH) : Positions :=
  fun i => stepAt n (hom o) (p i)

def rest (p : Positions) (o : Space) (n : FormH) : Positions :=
  ![moved p o n 4,moved p o n 5,moved p o n 6,moved p o n 7,
    p 4,p 5,p 6,p 7,p 8,p 9,p 10,p 11]

structure Setting (p : Positions) (o : Space) (Ω : Set Space) : Prop where
  picture : Picture p o Ω
  top : TopOpen p o Ω
  low : Floor p o

lemma Setting.waist (s : Setting p o Ω) : Waist p :=
  plate s.picture s.top (floor_planar s.low)

structure Dial (p : Positions) (o : Space) (n : FormH) : Prop where
  pos : ∀ i, 0 < n (hom (p i))
  center : 0 < n (hom o)
  head : ∃ a b c d : ℝ, 0 < a ∧
    a • hom (p 7) + c • hom (p 5) = b • hom (p 6) + d • hom (p 4) ∧
    a * n (hom (p 7)) = b * n (hom (p 6))
  waist : ∃ c d : ℝ, n (hom (p 5)) • hom (p 6) + c • hom (p 9) =
    n (hom (p 6)) • hom (p 5) + d • hom (p 10)

lemma Setting.dial (s : Setting p o Ω) : ∃ n, Dial p o n := by
  have h := s.picture
  have w := s.waist
  obtain ⟨f,F⟩ := (upper_wall h 2).2
  obtain ⟨g,G⟩ := (upper_wall h 0).2
  have f7 : 0 < f (hom (p 7)) := bright h s.top w 2 F 0 (by decide) (by decide)
  have f6 : 0 < f (hom (p 6)) := bright h s.top w 2 F 1 (by decide) (by decide)
  have g5 : 0 < g (hom (p 5)) := bright h s.top w 0 G 2 (by decide) (by decide)
  have g4 : 0 < g (hom (p 4)) := bright h s.top w 0 G 3 (by decide) (by decide)
  have f5 : f (hom (p 5)) = 0 := F.d0
  have f4 : f (hom (p 4)) = 0 := F.c0
  have g7 : g (hom (p 7)) = 0 := G.d0
  have g6 : g (hom (p 6)) = 0 := G.c0
  have nn i := F.nonneg _ (h.points i)
  have mm i := G.nonneg _ (h.points i)
  have f3 : 0 < f (hom (p 3)) := D.lit h.upper.wx.rot.flip (nn _) f4 f7
  have f2 : 0 < f (hom (p 2)) := D.lit h.upper.yz (nn _) f5 f6
  have g1 : 0 < g (hom (p 1)) := D.lit h.upper.yz.rot.flip (mm _) g6 g5
  have g0 : 0 < g (hom (p 0)) := D.lit h.upper.wx (mm _) g7 g4
  have far : D (p 6) (p 5) (p 9) (p 10) := h.good.1 5
  obtain ⟨u,v,c,d,hu,hv,_,_,eq⟩ := far
  let r := v / f (hom (p 6))
  let t := u / g (hom (p 5))
  have pr := div_pos hv f6
  have pt := div_pos hu g5
  let k := r • f + t • g
  have liveF (i) (j : 0 < f (hom (p i))) : 0 < k (hom (p i)) :=
    add_pos_of_pos_of_nonneg (mul_pos pr j) (mul_nonneg pt.le (mm i))
  have liveG (i) (j : 0 < g (hom (p i))) : 0 < k (hom (p i)) :=
    add_pos_of_nonneg_of_pos (mul_nonneg pr.le (nn i)) (mul_pos pt j)
  have base := interior_light h s.low nn 0 f7
  refine ⟨k,?_,add_pos (mul_pos pr F.pos) (mul_pos pt G.pos),?_,?_⟩
  · intro i
    fin_cases i
    · exact liveG _ g0
    · exact liveG _ g1
    · exact liveF _ f2
    · exact liveF _ f3
    · exact liveG _ g4
    · exact liveG _ g5
    · exact liveF _ f6
    · exact liveF _ f7
    · exact liveF _ (base 3)
    · exact liveF _ (base 2)
    · exact liveF _ (base 1)
    · exact liveF _ (base 0)
  · obtain ⟨a,b,i,j,ha,_,_,_,e⟩ := w
    refine ⟨a,b,i,j,ha,e,?_⟩
    have z := congrArg f e
    simp only [map_add,map_smul,smul_eq_mul,f5,f4,mul_zero,add_zero] at z
    simp only [k,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,g7,g6,mul_zero,add_zero]
    linear_combination r*z
  · refine ⟨c,d,?_⟩
    simpa only [k,r,t,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,g6,f5,mul_zero,zero_add,
      add_zero,div_mul_cancel₀ _ f6.ne',div_mul_cancel₀ _ g5.ne'] using eq

end
end HexMesh.Cone.Collar.Crown
