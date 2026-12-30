import Cone.PowerCheck

namespace HexMesh.Cone.Sweep.Params
noncomputable section
open Filter Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable (p : Params)

lemma margin01 : ∀ᶠ e in tiny,
    (p.s01 e).Pos ∧ (p.x01 e).test skip0 ∧
      ((p.s01 e).back (p.x01 e) (p.y01 e)).test uncut := by
  have pm := p.mp
  have lv := p.hl
  have pv := p.hv
  have px := p.xp
  have sa : ∀ᶠ e in tiny, 0 < (p.s01 e).a := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s01]
    try field_simp
    all_goals ring
  have sb : ∀ᶠ e in tiny, 0 < (p.s01 e).b := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s01]
    try field_simp
    all_goals ring
  have sd : ∀ᶠ e in tiny, 0 < (p.s01 e).d := by
    refine leading (g:=fun e => 0) (h:=fun e => e*p.m) (8) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s01]
    try field_simp
    all_goals ring
  have sc : ∀ᶠ e in tiny, 0 < (p.s01 e).c := by
    refine leading (g:=fun e => 0) (h:=fun e => e*p.m) (8) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.c,s01]
    try field_simp
    all_goals ring
  have so : ∀ᶠ e in tiny, 0 < (p.s01 e).o := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s01]
    try field_simp
    all_goals ring
  have f0 : ∀ᶠ e in tiny, 0 < (p.x01 e).o := by
    refine leading (g:=fun e => e*(-4*p.m^2 - p.m - 1) + 4*p.m - 4*p.v) (h:=fun e => 4) (4) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x01]
    try field_simp
    all_goals ring
  have f1 : ∀ᶠ e in tiny, 0 < (p.x01 e).a+(p.x01 e).d := by
    refine leading (g:=fun e => -4*p.m^3 - 5*p.m^2 + 4*p.m*p.x - 2*p.m - 1) (h:=fun e => 4/e) ((1)*(4*p.m - 4*p.v - 1)) (by have key := p.u₃; positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x01]
    try field_simp
    all_goals ring
  have f2 : ∀ᶠ e in tiny, 0 < (p.x01 e).a+(p.x01 e).b := by
    refine leading (g:=fun e => -1) (h:=fun e => 4) (4) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x01]
    try field_simp
    all_goals ring
  have f3 : ∀ᶠ e in tiny, 0 < (p.x01 e).b := by
    refine leading (g:=fun e => e*(4*p.m^2 + p.m + 1) - 4*p.m + 4*p.v) (h:=fun e => 4) (4) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x01]
    try field_simp
    all_goals ring
  have r0 : ∀ᶠ e in tiny, 0 < ((p.s01 e).back (p.x01 e) (p.y01 e)).o := by
    refine leading (g:=fun e => e^3*(128*p.m^2*p.x - 4*p.m^2 + 32*p.m*p.x - p.m) + e^2*(128*p.m^2*p.v + 48*p.m^2 + 32*p.m*p.v - 128*p.m*p.x + 48*p.m + 4) + e*(-256*p.m^2 - 112*p.m + 16*p.v - 32) + 128*p.m - 128*p.v - 16) (h:=fun e => 16*e) (128) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x01,y01,s01]
    try field_simp
    all_goals ring
  have r1 : ∀ᶠ e in tiny, 0 < ((p.s01 e).back (p.x01 e) (p.y01 e)).a+((p.s01 e).back (p.x01 e) (p.y01 e)).d := by
    refine leading (g:=fun e => e^3*(-16*p.m^3*p.x - 4*p.m^2*p.x) + e^2*(-16*p.m^3*p.v - 8*p.m^3 - 4*p.m^2*p.v + 144*p.m^2*p.x - 6*p.m^2 + 32*p.m*p.x - p.m) + e*(48*p.m^3 + 128*p.m^2*p.v + 112*p.m^2 + 28*p.m*p.v - 112*p.m*p.x + 55*p.m + 4) - 144*p.m^2 + 16*p.m*p.v - 80*p.m + 16*p.v - 28) (h:=fun e => 16) ((16)*(5*p.m - 8*p.v - 2)) (by have key := p.u₂; positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x01,y01,s01]
    try field_simp
    all_goals ring
  have r2 : ∀ᶠ e in tiny, 0 < ((p.s01 e).back (p.x01 e) (p.y01 e)).a+((p.s01 e).back (p.x01 e) (p.y01 e)).b := by
    refine leading (g:=fun e => e^3*(4*p.m^2 + p.m) + 16*e^2*p.m^2 + e*(-128*p.m^2 - 16*p.m + 4) - 48) (h:=fun e => 16*e) (128) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x01,y01,s01]
    try field_simp
    all_goals ring
  have r3 : ∀ᶠ e in tiny, 0 < ((p.s01 e).back (p.x01 e) (p.y01 e)).b := by
    refine leading (g:=fun e => e^3*(-128*p.m^2*p.x + 4*p.m^2 - 32*p.m*p.x + p.m) + e^2*(-128*p.m^2*p.v - 80*p.m^2 - 32*p.m*p.v + 128*p.m*p.x - 56*p.m - 4) + e*(80*p.m - 16*p.v + 32) - 128*p.m + 128*p.v - 16) (h:=fun e => 16*e) (128) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x01,y01,s01]
    try field_simp
    all_goals ring
  filter_upwards [sa,sb,sd,sc,so,f0,f1,f2,f3,r0,r1,r2,r3] with e hsa hsb hsd hsc hso hf0 hf1 hf2 hf3 hr0 hr1 hr2 hr3
  exact ⟨⟨hsa,hsb,hsc,hsd,hso⟩,
    ⟨hf0,fun _ => hf1,fun _ => hf2,fun _ => hf3⟩,
    ⟨hr0,fun _ => hr1,fun _ => hr2,fun _ => hr3⟩⟩

end
end HexMesh.Cone.Sweep.Params
