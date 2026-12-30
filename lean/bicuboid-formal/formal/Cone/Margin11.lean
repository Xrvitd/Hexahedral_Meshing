import Cone.PowerCheck

namespace HexMesh.Cone.Sweep.Params
noncomputable section
open Filter Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable (p : Params)

lemma margin11 : ∀ᶠ e in tiny,
    (p.s11 e).Pos ∧ (p.x11 e).test skip2 ∧
      ((p.s11 e).back (p.x11 e) (p.y11 e)).test uncut := by
  have pm := p.mp
  have lv := p.hl
  have pv := p.hv
  have px := p.xp
  have sa : ∀ᶠ e in tiny, 0 < (p.s11 e).a := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s11]
    try field_simp
    all_goals ring
  have sb : ∀ᶠ e in tiny, 0 < (p.s11 e).b := by
    refine leading (g:=fun e => -p.m) (h:=fun e => e) (8) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s11]
    try field_simp
    all_goals ring
  have sd : ∀ᶠ e in tiny, 0 < (p.s11 e).d := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (p.m + 1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s11]
    try field_simp
    all_goals ring
  have sc : ∀ᶠ e in tiny, 0 < (p.s11 e).c := by
    refine leading (g:=fun e => 0) (h:=fun e => e) (8) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.c,s11]
    try field_simp
    all_goals ring
  have so : ∀ᶠ e in tiny, 0 < (p.s11 e).o := by
    refine leading (g:=fun e => 0) (h:=fun e => (1/e^2)) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s11]
    try field_simp
    all_goals ring
  have f0 : ∀ᶠ e in tiny, 0 < (p.x11 e).o := by
    refine leading (g:=fun e => -4*e^2*p.m*p.x + e*(-4*p.m*p.v - p.m) + 8*p.m - 4*p.v + 4) (h:=fun e => 4*(e*p.m + e + 1)) (4) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x11]
    try field_simp
    all_goals ring
  have f1 : ∀ᶠ e in tiny, 0 < (p.x11 e).a+(p.x11 e).d := by
    refine leading (g:=fun e => 4*e*p.x - p.m + 4*p.v + 4*p.x) (h:=fun e => 4*(e*p.m + e + 1)/e) (4*p.m) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x11]
    try field_simp
    all_goals ring
  have f3 : ∀ᶠ e in tiny, 0 < (p.x11 e).b := by
    refine leading (g:=fun e => e*(-4*p.m*p.x + p.m + 1) - p.m + 4*p.v + 1) (h:=fun e => 4*(e*p.m + e + 1)) (4*p.m) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x11]
    try field_simp
    all_goals ring
  have r0 : ∀ᶠ e in tiny, 0 < ((p.s11 e).back (p.x11 e) (p.y11 e)).o := by
    refine leading (g:=fun e => e^3*(-4*p.m^2*p.x - 8*p.m*p.x) + e^2*(-4*p.m^2*p.v - 8*p.m*p.v - p.m) + e*(4*p.m^2 - 4*p.m*p.v + 4*p.m - 4*p.v + 4) - 32*p.m*p.v + 4*p.m + 4) (h:=fun e => 4*e*(e*p.m + e + 1)) (32*p.m) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x11,y11,s11]
    try field_simp
    all_goals ring
  have r1 : ∀ᶠ e in tiny, 0 < ((p.s11 e).back (p.x11 e) (p.y11 e)).a+((p.s11 e).back (p.x11 e) (p.y11 e)).d := by
    refine leading (g:=fun e => 4*e^3*p.m*p.x + 4*e^2*p.m*p.v + e*(4*p.m*p.x - 4*p.m + 4*p.x) + 4*p.m*p.v + 4*p.m*p.x - p.m + 4*p.v + 4*p.x) (h:=fun e => 4*(e*p.m + e + 1)/e) ((8*p.m)*(4*p.x - 1)) (by have key := p.u₆; positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x11,y11,s11]
    try field_simp
    all_goals ring
  have r2 : ∀ᶠ e in tiny, 0 < ((p.s11 e).back (p.x11 e) (p.y11 e)).a+((p.s11 e).back (p.x11 e) (p.y11 e)).b := by
    refine leading (g:=fun e => e^2*(4*p.m*p.x - 4*p.v + 8*p.x + 4) + e*(4*p.m*p.v + 4*p.m*p.x + 8*p.v + 8*p.x + 5) + 9) (h:=fun e => 4*(e*p.m + e + 1)) (8*(4*p.v + 1)) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x11,y11,s11]
    try field_simp
    all_goals ring
  have r3 : ∀ᶠ e in tiny, 0 < ((p.s11 e).back (p.x11 e) (p.y11 e)).b := by
    refine leading (g:=fun e => e^2*p.m + 4*e*p.m*p.v - 4*p.m^2*p.x + p.m^2 - 8*p.m*p.x - p.m + 1) (h:=fun e => 4*(e*p.m + e + 1)/e) (4*p.m*p.v + 4*p.v + 1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x11,y11,s11]
    try field_simp
    all_goals ring
  filter_upwards [sa,sb,sd,sc,so,f0,f1,f3,r0,r1,r2,r3] with e hsa hsb hsd hsc hso hf0 hf1 hf3 hr0 hr1 hr2 hr3
  exact ⟨⟨hsa,hsb,hsc,hsd,hso⟩,
    ⟨hf0,fun _ => hf1,by simp [skip2],fun _ => hf3⟩,
    ⟨hr0,fun _ => hr1,fun _ => hr2,fun _ => hr3⟩⟩

end
end HexMesh.Cone.Sweep.Params
