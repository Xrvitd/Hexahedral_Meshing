import Cone.PowerCheck

namespace HexMesh.Cone.Sweep.Params
noncomputable section
open Filter Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable (p : Params)

lemma margin00 : ∀ᶠ e in tiny,
    (p.s00 e).Pos ∧ (p.x00 e).test skip1 ∧
      ((p.s00 e).back (p.x00 e) (p.y00 e)).test uncut ∧ (p.x00 e).join (p.y00 e) := by
  have pm := p.mp
  have lv := p.hl
  have pv := p.hv
  have px := p.xp
  have sa : ∀ᶠ e in tiny, 0 < (p.s00 e).a := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s00]
    try field_simp
    all_goals ring
  have sb : ∀ᶠ e in tiny, 0 < (p.s00 e).b := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (p.m + 1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s00]
    try field_simp
    all_goals ring
  have sd : ∀ᶠ e in tiny, 0 < (p.s00 e).d := by
    refine leading (g:=fun e => -p.m) (h:=fun e => e) (8) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s00]
    try field_simp
    all_goals ring
  have sc : ∀ᶠ e in tiny, 0 < (p.s00 e).c := by
    refine leading (g:=fun e => 0) (h:=fun e => e) (8) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.c,s00]
    try field_simp
    all_goals ring
  have so : ∀ᶠ e in tiny, 0 < (p.s00 e).o := by
    refine leading (g:=fun e => 0) (h:=fun e => (1/e^2)) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s00]
    try field_simp
    all_goals ring
  have f0 : ∀ᶠ e in tiny, 0 < (p.x00 e).o := by
    refine leading (g:=fun e => -4*e*p.x - 4*p.v - 1) (h:=fun e => 4) (8) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x00]
    try field_simp
    all_goals ring
  have f2 : ∀ᶠ e in tiny, 0 < (p.x00 e).a+(p.x00 e).b := by
    refine leading (g:=fun e => -1) (h:=fun e => 4) (4) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x00]
    try field_simp
    all_goals ring
  have f3 : ∀ᶠ e in tiny, 0 < (p.x00 e).b := by
    refine leading (g:=fun e => 4*p.x) (h:=fun e => 4/e) (4*p.v + 1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x00]
    try field_simp
    all_goals ring
  have r0 : ∀ᶠ e in tiny, 0 < ((p.s00 e).back (p.x00 e) (p.y00 e)).o := by
    refine leading (g:=fun e => e^4*(-16*p.m^3*p.x - 4*p.m^2*p.x) + e^3*(-16*p.m^3*p.v - 4*p.m^3 - 4*p.m^2*p.v + 144*p.m^2*p.x - 5*p.m^2 + 32*p.m*p.x - 5*p.m - 16*p.x - 1) + e^2*(32*p.m^3 + 128*p.m^2*p.v + 76*p.m^2 + 28*p.m*p.v - 128*p.m*p.x + 84*p.m - 16*p.v + 16) + e*(-272*p.m^2 + 16*p.m*p.v - 124*p.m + 32*p.v - 32) + 112*p.m - 128*p.v - 32) (h:=fun e => 16*e^2) (128) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x00,y00,s00]
    try field_simp
    all_goals ring
  have r1 : ∀ᶠ e in tiny, 0 < ((p.s00 e).back (p.x00 e) (p.y00 e)).a+((p.s00 e).back (p.x00 e) (p.y00 e)).d := by
    refine leading (g:=fun e => e^5*(-16*p.m^2*p.x - 4*p.m*p.x) + e^4*(-16*p.m^2*p.v - 4*p.m^2 - 4*p.m*p.v + 16*p.m*p.x - p.m) + e^3*(32*p.m^2 + 28*p.m - 4*p.v + 4) + e^2*(-4*p.m^3 + 128*p.m^2*p.x - 9*p.m^2 + 32*p.m*p.x - 22*p.m + 16*p.v - 16*p.x - 13) + e*(16*p.m^3 + 128*p.m^2*p.v + 116*p.m^2 + 32*p.m*p.v - 128*p.m*p.x + 95*p.m - 16*p.v - 16*p.x - 1) - 128*p.m^2 - 72*p.m + 32*p.v - 32) (h:=fun e => 16*e) ((16)*(7*p.m - 8*p.v - 3)) (by have key := p.u₁; positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x00,y00,s00]
    try field_simp
    all_goals ring
  have r2 : ∀ᶠ e in tiny, 0 < ((p.s00 e).back (p.x00 e) (p.y00 e)).a+((p.s00 e).back (p.x00 e) (p.y00 e)).b := by
    refine leading (g:=fun e => e^5*(4*p.m + 1) + e^4*(-16*p.m - 8) + e^3*(-4*p.m^3 - 5*p.m^2 - p.m + 16) + e^2*(16*p.m^3 + 52*p.m^2 + 15*p.m - 4) + e*(-128*p.m^2 - 40*p.m + 24) - 16*p.m - 64) (h:=fun e => 16*e^2) (128) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x00,y00,s00]
    try field_simp
    all_goals ring
  have r3 : ∀ᶠ e in tiny, 0 < ((p.s00 e).back (p.x00 e) (p.y00 e)).b := by
    refine leading (g:=fun e => e^4*(16*p.m^3*p.x + 4*p.m^2*p.x - 32*p.m - 8) + e^3*(16*p.m^3*p.v + 4*p.m^3 + 4*p.m^2*p.v - 144*p.m^2*p.x + 5*p.m^2 - 32*p.m*p.x + 5*p.m + 16*p.x + 33) + e^2*(-128*p.m^2*p.v - 36*p.m^2 - 28*p.m*p.v + 128*p.m*p.x - 76*p.m + 16*p.v - 16) + e*(16*p.m^2 - 16*p.m*p.v + 36*p.m - 32*p.v + 64) - 144*p.m + 128*p.v - 32) (h:=fun e => 16*e^2) (128) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x00,y00,s00]
    try field_simp
    all_goals ring
  have b0 : ∀ᶠ e in tiny, 0 < (p.x00 e).d*(p.y00 e).o-(p.x00 e).o*(p.y00 e).d := by
    refine leading (g:=fun e => e^3*(16*p.m^2*p.x + 4*p.m*p.x) + e^2*(16*p.m^2*p.v + 4*p.m^2 + 4*p.m*p.v - 16*p.m*p.x + 5*p.m + 1) + e*(-32*p.m^2 - 12*p.m + 4*p.v - 4) + 16*p.m - 16*p.v - 4) (h:=fun e => 16*e) (16) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x00,y00]
    try field_simp
    all_goals ring
  have b1 : ∀ᶠ e in tiny, 0 < (p.x00 e).d*(p.y00 e).a-(p.x00 e).a*(p.y00 e).d := by
    refine leading (g:=fun e => e^2*(16*p.m^2*p.x + 4*p.m*p.x) + e*(16*p.m^2*p.v + 8*p.m^2 + 4*p.m*p.v - 16*p.m*p.x + 6*p.m + 1) - 16*p.m^2 - 8*p.m + 4*p.v - 3) (h:=fun e => 16) ((4)*(4*p.m - 4*p.v - 1)) (by have key := p.u₃; positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x00,y00]
    try field_simp
    all_goals ring
  have b2 : ∀ᶠ e in tiny, 0 < (p.x00 e).d*(p.y00 e).b-(p.x00 e).b*(p.y00 e).d := by
    refine leading (g:=fun e => e^3*(-16*p.m^2*p.x - 4*p.m*p.x) + e^2*(-16*p.m^2*p.v - 4*p.m^2 - 4*p.m*p.v + 16*p.m*p.x - 5*p.m - 1) + e*(4*p.m - 4*p.v + 4) - 16*p.m + 16*p.v - 4) (h:=fun e => 16*e) (16) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x00,y00]
    try field_simp
    all_goals ring
  filter_upwards [sa,sb,sd,sc,so,f0,f2,f3,r0,r1,r2,r3,b0,b1,b2] with e hsa hsb hsd hsc hso hf0 hf2 hf3 hr0 hr1 hr2 hr3 hb0 hb1 hb2
  exact ⟨⟨hsa,hsb,hsc,hsd,hso⟩,
    ⟨hf0,by simp [skip1],fun _ => hf2,fun _ => hf3⟩,
    ⟨hr0,fun _ => hr1,fun _ => hr2,fun _ => hr3⟩,⟨hb0,hb1,hb2⟩⟩

end
end HexMesh.Cone.Sweep.Params
