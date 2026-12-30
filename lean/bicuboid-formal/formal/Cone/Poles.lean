import Cone.Layout

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj 
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Layout
variable (p : Params) (f : Frame4) (e : ℝ)

lemma poles00 (he : 0 < e) :
    V p f e = (g00 f e).mix (p.x00 e) ∧
    W p f e = (g00 f e).mix (p.y00 e) := by
  have h := p.mp
  have d := p.hl
  constructor
  all_goals
    funext n
    dsimp only [Frame4.mix,Params.x00,Params.y00,g00,W,V,Z,k,j,U,T,G,F,I,E,P,Frame4.c]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    all_goals ring

lemma poles01 (he : 0 < e) :
    W p f e = (g01 p f e).mix (p.x01 e) ∧
    V p f e = (g01 p f e).mix (p.y01 e) := by
  have h := p.mp
  have d := p.hl
  constructor
  all_goals
    funext n
    dsimp only [Frame4.mix,Params.x01,Params.y01,g01,W,V,Z,k,j,U,T,G,F,I,E,P,Frame4.c]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    all_goals ring

lemma poles10 (he : 0 < e) :
    U p f e = (g10 p f e).mix (p.x10 e) ∧
    V p f e = (g10 p f e).mix (p.y10 e) := by
  have h := p.mp
  have d := p.hl
  constructor
  all_goals
    funext n
    dsimp only [Frame4.mix,Params.x10,Params.y10,g10,W,V,Z,k,j,U,T,G,F,I,E,P,Frame4.c]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    all_goals ring

lemma poles11 (he : 0 < e) :
    V p f e = (g11 p f e).mix (p.x11 e) ∧
    U p f e = (g11 p f e).mix (p.y11 e) := by
  have h := p.mp
  have d := p.hl
  constructor
  all_goals
    funext n
    dsimp only [Frame4.mix,Params.x11,Params.y11,g11,W,V,Z,k,j,U,T,G,F,I,E,P,Frame4.c]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    all_goals ring

lemma poles20 (he : 0 < e) :
    U p f e = (g20 p f e).mix (p.x20 e) ∧
    Z p f e = (g20 p f e).mix (p.y20 e) := by
  have h := p.mp
  have d := p.hl
  constructor
  all_goals
    funext n
    dsimp only [Frame4.mix,Params.x20,Params.y20,g20,W,V,Z,k,j,U,T,G,F,I,E,P,Frame4.c]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    all_goals ring

lemma poles21 (he : 0 < e) :
    Z p f e = (g21 p f).mix (p.x21 e) ∧
    U p f e = (g21 p f).mix (p.y21 e) := by
  have h := p.mp
  have d := p.hl
  constructor
  all_goals
    funext n
    dsimp only [Frame4.mix,Params.x21,Params.y21,g21,W,V,Z,k,j,U,T,G,F,I,E,P,Frame4.c]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    all_goals ring

end Layout

end
end HexMesh.Cone.Sweep

