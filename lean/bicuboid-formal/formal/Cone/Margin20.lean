import Cone.PowerCheck

namespace HexMesh.Cone.Sweep.Params
noncomputable section
open Filter Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable (p : Params)

lemma margin20 : ∀ᶠ e in tiny,
    (p.s20 e).Pos ∧ (p.x20 e).test skip3 ∧
      ((p.s20 e).back (p.x20 e) (p.y20 e)).test uncut ∧ (p.x20 e).join (p.y20 e) := by
  have pm := p.mp
  have lv := p.hl
  have pv := p.hv
  have px := p.xp
  have sa : ∀ᶠ e in tiny, 0 < (p.s20 e).a := by
    refine leading (g:=fun e => 0) (h:=fun e => e) (16*p.m) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s20]
    try field_simp
    all_goals ring
  have sb : ∀ᶠ e in tiny, 0 < (p.s20 e).b := by
    refine leading (g:=fun e => 1) (h:=fun e => e) (16*p.m) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s20]
    try field_simp
    all_goals ring
  have sd : ∀ᶠ e in tiny, 0 < (p.s20 e).d := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s20]
    try field_simp
    all_goals ring
  have sc : ∀ᶠ e in tiny, 0 < (p.s20 e).c := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (2) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.c,s20]
    try field_simp
    all_goals ring
  have so : ∀ᶠ e in tiny, 0 < (p.s20 e).o := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s20]
    try field_simp
    all_goals ring
  have f0 : ∀ᶠ e in tiny, 0 < (p.x20 e).o := by
    refine leading (g:=fun e => -e*p.x - p.v) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x20]
    try field_simp
    all_goals ring
  have f1 : ∀ᶠ e in tiny, 0 < (p.x20 e).a+(p.x20 e).d := by
    refine leading (g:=fun e => 0) (h:=fun e => 4/e) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x20]
    try field_simp
    all_goals ring
  have f2 : ∀ᶠ e in tiny, 0 < (p.x20 e).a+(p.x20 e).b := by
    refine leading (g:=fun e => -4*p.x) (h:=fun e => 4*p.m/e) ((1)*(p.m - 4*p.v - 4*p.x)) (by have key := p.diff; positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x20]
    try field_simp
    all_goals ring
  have r0 : ∀ᶠ e in tiny, 0 < ((p.s20 e).back (p.x20 e) (p.y20 e)).o := by
    refine leading (g:=fun e => -16*p.a*p.m^2 - 16*p.b*p.m + e^3*(p.b*p.x - p.m*p.x + p.d*p.x) + e^2*(16*p.a*p.m^2*p.x + 16*p.b*p.m*p.x + p.b*p.v - 16*p.m*p.d*p.x - p.m*p.v + p.d*p.v - p.d*p.x) + e*(16*p.a*p.m^2*p.v + 16*p.b*p.m*p.v - p.b + 4*p.l*p.m^2 - 16*p.l*p.m*p.x + p.l*p.m + p.l*p.v - p.l*p.x + p.l + 4*p.m^2*p.d - 16*p.m*p.d*p.v - 16*p.m*p.d*p.x + p.m*p.d + p.m) - 16*p.l*p.m - p.l*p.v - p.l) (h:=fun e => p.l*(16*p.m + 1)) (p.l) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x20,y20,s20]
    try field_simp
    all_goals ring
  have r1 : ∀ᶠ e in tiny, 0 < ((p.s20 e).back (p.x20 e) (p.y20 e)).a+((p.s20 e).back (p.x20 e) (p.y20 e)).d := by
    refine leading (g:=fun e => -64*p.a*p.m*p.v - 64*p.a*p.m*p.x + 8*p.a*p.m - 16*p.b*p.m + e^2*(-4*p.a*p.m*p.x + 4*p.a*p.x + 4*p.m*p.x - 4*p.x) + e*(-4*p.a*p.m*p.v - 64*p.a*p.m*p.x + 4*p.a*p.v - 4*p.a*p.x - p.b - p.l*p.m + p.l - p.m*p.d + 4*p.m*p.v + 64*p.m*p.x + p.m - 4*p.v + 4*p.x) - 16*p.l*p.m - p.l - 16*p.m^2 + 64*p.m*p.v + 64*p.m*p.x - 8*p.m) (h:=fun e => 4*p.l*(16*p.m + 1)/e) (p.l) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x20,y20,s20]
    try field_simp
    all_goals ring
  have r2 : ∀ᶠ e in tiny, 0 < ((p.s20 e).back (p.x20 e) (p.y20 e)).a+((p.s20 e).back (p.x20 e) (p.y20 e)).b := by
    refine leading (g:=fun e => 8*p.a*p.m^2 + 8*p.b*p.m + e^2*(-4*p.a*p.m^2*p.x + 4*p.a*p.m*p.x - 4*p.b*p.m*p.x + 8*p.b*p.x + 4*p.m*p.d*p.x - 4*p.m*p.x) + e*(-4*p.a*p.m^2*p.v + 4*p.a*p.m*p.v - 4*p.a*p.m*p.x - 4*p.b*p.m*p.v - p.b*p.m + 8*p.b*p.v - p.l*p.m^2 + p.l*p.m - p.m^2*p.d + p.m^2 + 4*p.m*p.d*p.v + 4*p.m*p.d*p.x - 4*p.m*p.v - 4*p.m*p.x) - 4*p.l*p.m*p.v - 64*p.l*p.m*p.x + 7*p.l*p.m + 8*p.l*p.v - 4*p.l*p.x) (h:=fun e => 4*p.l*p.m*(16*p.m + 1)/e) ((p.l)*(16*p.m^2 - 64*p.m*p.v - 64*p.m*p.x + 9*p.m - 4*p.v - 4*p.x)) (by have key := p.u₇; positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x20,y20,s20]
    try field_simp
    all_goals ring
  have r3 : ∀ᶠ e in tiny, 0 < ((p.s20 e).back (p.x20 e) (p.y20 e)).b := by
    refine leading (g:=fun e => 16*p.a*p.m^2*p.x + 4*p.b*p.m^2 - 16*p.b*p.m*p.v + 2*p.b*p.m + e^2*(-p.b*p.m*p.x + p.b*p.x) + e*(-p.b*p.m*p.v - 16*p.b*p.m*p.x + p.b*p.v + p.m*p.d*p.x - p.m*p.x) - p.l*p.m*p.v + p.l*p.v) (h:=fun e => p.l*p.m*(16*p.m + 1)/e) ((p.l)*(4*p.m^2 - 16*p.m*p.v - 16*p.m*p.x + 2*p.m - p.x)) (by have key := p.u₈; positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x20,y20,s20]
    try field_simp
    all_goals ring
  have b0 : ∀ᶠ e in tiny, 0 < (p.x20 e).d*(p.y20 e).o-(p.x20 e).o*(p.y20 e).d := by
    refine leading (g:=fun e => e*(-p.m*p.x + p.d*p.x) - p.m*p.v + p.d*p.v) (h:=fun e => p.l*(16*p.m + 1)/e^2) (p.l + p.m) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x20,y20]
    try field_simp
    all_goals ring
  have b1 : ∀ᶠ e in tiny, 0 < (p.x20 e).d*(p.y20 e).a-(p.x20 e).a*(p.y20 e).d := by
    refine leading (g:=fun e => 4*p.a*p.x - 4*p.x) (h:=fun e => 4*p.l*(16*p.m + 1)/e^3) (4*p.a*p.v + p.l + p.m - 4*p.v) (by linarith only [p.opposite,p.mp])
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x20,y20]
    try field_simp
    all_goals ring
  have b2 : ∀ᶠ e in tiny, 0 < (p.x20 e).d*(p.y20 e).b-(p.x20 e).b*(p.y20 e).d := by
    refine leading (g:=fun e => p.b*e*p.x + p.b*p.v - p.m*p.x) (h:=fun e => p.l*p.m*(16*p.m + 1)/e^2) (p.l*p.v) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x20,y20]
    try field_simp
    all_goals ring
  filter_upwards [sa,sb,sd,sc,so,f0,f1,f2,r0,r1,r2,r3,b0,b1,b2] with e hsa hsb hsd hsc hso hf0 hf1 hf2 hr0 hr1 hr2 hr3 hb0 hb1 hb2
  exact ⟨⟨hsa,hsb,hsc,hsd,hso⟩,
    ⟨hf0,fun _ => hf1,fun _ => hf2,by simp [skip3]⟩,
    ⟨hr0,fun _ => hr1,fun _ => hr2,fun _ => hr3⟩,⟨hb0,hb1,hb2⟩⟩

end
end HexMesh.Cone.Sweep.Params
