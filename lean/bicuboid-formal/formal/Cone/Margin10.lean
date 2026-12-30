import Cone.PowerCheck

namespace HexMesh.Cone.Sweep.Params
noncomputable section
open Filter Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable (p : Params)

lemma margin10 : ∀ᶠ e in tiny,
    (p.s10 e).Pos ∧ (p.x10 e).test skip1 ∧
      ((p.s10 e).back (p.x10 e) (p.y10 e)).test uncut ∧ (p.x10 e).join (p.y10 e) := by
  have pm := p.mp
  have lv := p.hl
  have pv := p.hv
  have px := p.xp
  have sa : ∀ᶠ e in tiny, 0 < (p.s10 e).a := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s10]
    try field_simp
    all_goals ring
  have sb : ∀ᶠ e in tiny, 0 < (p.s10 e).b := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s10]
    try field_simp
    all_goals ring
  have sd : ∀ᶠ e in tiny, 0 < (p.s10 e).d := by
    refine leading (g:=fun e => 0) (h:=fun e => e) (16*p.m) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s10]
    try field_simp
    all_goals ring
  have sc : ∀ᶠ e in tiny, 0 < (p.s10 e).c := by
    refine leading (g:=fun e => 0) (h:=fun e => e) (16*p.m) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.c,s10]
    try field_simp
    all_goals ring
  have so : ∀ᶠ e in tiny, 0 < (p.s10 e).o := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s10]
    try field_simp
    all_goals ring
  have f0 : ∀ᶠ e in tiny, 0 < (p.x10 e).o := by
    refine leading (g:=fun e => -p.v) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x10]
    try field_simp
    all_goals ring
  have f2 : ∀ᶠ e in tiny, 0 < (p.x10 e).a+(p.x10 e).b := by
    refine leading (g:=fun e => 0) (h:=fun e => p.m/e) (p.v) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x10]
    try field_simp
    all_goals ring
  have f3 : ∀ᶠ e in tiny, 0 < (p.x10 e).b := by
    refine leading (g:=fun e => 0) (h:=fun e => 4/e) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x10]
    try field_simp
    all_goals ring
  have r0 : ∀ᶠ e in tiny, 0 < ((p.s10 e).back (p.x10 e) (p.y10 e)).o := by
    refine leading (g:=fun e => -16*e^2*p.m^2*p.x + e*(-16*p.m^2*p.v - 4*p.m^2 - p.m*p.v - p.m + p.v - 1) - 16*p.m^2*p.v + 16*p.m^2 - 16*p.m*p.v + 17*p.m - 1) (h:=fun e => e*p.m) (16*p.m*(p.m + 1)) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x10,y10,s10]
    try field_simp
    all_goals ring
  have r1 : ∀ᶠ e in tiny, 0 < ((p.s10 e).back (p.x10 e) (p.y10 e)).a+((p.s10 e).back (p.x10 e) (p.y10 e)).d := by
    refine leading (g:=fun e => e*(p.m*p.x - p.x) + p.m*p.v + 17*p.m*p.x - p.v - p.x) (h:=fun e => p.m/e) ((2*p.m)*(8*p.m*p.x - 2*p.m + 8*p.v + 8*p.x - 1)) (by have key := p.u₄; positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x10,y10,s10]
    try field_simp
    all_goals ring
  have r2 : ∀ᶠ e in tiny, 0 < ((p.s10 e).back (p.x10 e) (p.y10 e)).a+((p.s10 e).back (p.x10 e) (p.y10 e)).b := by
    refine leading (g:=fun e => 16*e*p.m*p.x + 16*p.m*p.v + 16*p.m*p.x + 4*p.m + 2) (h:=fun e => p.m) (2*(8*p.m*p.v + 2*p.m + 1)) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x10,y10,s10]
    try field_simp
    all_goals ring
  have r3 : ∀ᶠ e in tiny, 0 < ((p.s10 e).back (p.x10 e) (p.y10 e)).b := by
    refine leading (g:=fun e => e*(p.m - 1) - 64*p.m^2*p.x + 16*p.m^2 + 4*p.m*p.v + 17*p.m - 4*p.v - 1) (h:=fun e => 4*p.m) (8*p.m*(8*p.v + 1)) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x10,y10,s10]
    try field_simp
    all_goals ring
  have b0 : ∀ᶠ e in tiny, 0 < (p.x10 e).d*(p.y10 e).o-(p.x10 e).o*(p.y10 e).d := by
    refine leading (g:=fun e => -4*e^2*p.m*p.x + e*(-4*p.m*p.v - p.m) - 4*p.m*p.v + 4*p.m - 4*p.v + 4) (h:=fun e => 4*p.m) (4*(p.m + 1)) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x10,y10]
    try field_simp
    all_goals ring
  have b1 : ∀ᶠ e in tiny, 0 < (p.x10 e).d*(p.y10 e).a-(p.x10 e).a*(p.y10 e).d := by
    refine leading (g:=fun e => 4*p.x) (h:=fun e => 4*p.m/e^2) ((1)*(4*p.m*p.x - p.m + 4*p.v + 4*p.x)) (by have key := p.u₅; positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x10,y10]
    try field_simp
    all_goals ring
  have b2 : ∀ᶠ e in tiny, 0 < (p.x10 e).d*(p.y10 e).b-(p.x10 e).b*(p.y10 e).d := by
    refine leading (g:=fun e => -4*p.m*p.x + p.m + 1) (h:=fun e => 4*p.m/e) (4*p.v + 1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x10,y10]
    try field_simp
    all_goals ring
  filter_upwards [sa,sb,sd,sc,so,f0,f2,f3,r0,r1,r2,r3,b0,b1,b2] with e hsa hsb hsd hsc hso hf0 hf2 hf3 hr0 hr1 hr2 hr3 hb0 hb1 hb2
  exact ⟨⟨hsa,hsb,hsc,hsd,hso⟩,
    ⟨hf0,by simp [skip1],fun _ => hf2,fun _ => hf3⟩,
    ⟨hr0,fun _ => hr1,fun _ => hr2,fun _ => hr3⟩,⟨hb0,hb1,hb2⟩⟩

end
end HexMesh.Cone.Sweep.Params
