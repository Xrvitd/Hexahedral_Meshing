import Cone.PowerCheck

namespace HexMesh.Cone.Sweep.Params
noncomputable section
open Filter Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable (p : Params)

lemma margin21 : ∀ᶠ e in tiny,
    (p.s21 e).Pos ∧ (p.x21 e).test skip0 ∧
      ((p.s21 e).back (p.x21 e) (p.y21 e)).test uncut := by
  have pm := p.mp
  have lv := p.hl
  have pv := p.hv
  have px := p.xp
  have sa : ∀ᶠ e in tiny, 0 < (p.s21 e).a := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s21]
    try field_simp
    all_goals ring
  have sb : ∀ᶠ e in tiny, 0 < (p.s21 e).b := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s21]
    try field_simp
    all_goals ring
  have sd : ∀ᶠ e in tiny, 0 < (p.s21 e).d := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s21]
    try field_simp
    all_goals ring
  have sc : ∀ᶠ e in tiny, 0 < (p.s21 e).c := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.c,s21]
    try field_simp
    all_goals ring
  have so : ∀ᶠ e in tiny, 0 < (p.s21 e).o := by
    refine leading (g:=fun e => 0) (h:=fun e => 1) (1) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [s21]
    try field_simp
    all_goals ring
  have f0 : ∀ᶠ e in tiny, 0 < (p.x21 e).o := by
    refine leading (g:=fun e => e*(-p.l*p.m^2 + 16*p.l*p.m*p.d*p.x + p.l*p.d*p.x - p.m^2*p.d) + 16*p.l*p.m*p.d*p.v + p.l*p.d*p.v) (h:=fun e => p.l^2*(16*p.m + 1)) (p.l^2*(16*p.m + 1)) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x21]
    try field_simp
    all_goals ring
  have f1 : ∀ᶠ e in tiny, 0 < (p.x21 e).a+(p.x21 e).d := by
    refine leading (g:=fun e => 64*p.a*p.l*p.m*p.x + 4*p.a*p.l*p.x - 4*p.a*p.m^2 - 64*p.l*p.m*p.x - 4*p.l*p.x + 4*p.m^2) (h:=fun e => 4*p.l^2*(16*p.m + 1)/e) ((p.l*(16*p.m + 1))*(4*p.a*p.v + p.l - 4*p.v)) (by have key := p.opposite; positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x21]
    try field_simp
    all_goals ring
  have f2 : ∀ᶠ e in tiny, 0 < (p.x21 e).a+(p.x21 e).b := by
    refine leading (g:=fun e => 64*p.a*p.l*p.m^2*p.v + 4*p.a*p.l*p.m*p.v + 64*p.b*p.l*p.m*p.v + 4*p.b*p.l*p.v + e*(64*p.a*p.l*p.m^2*p.x + 4*p.a*p.l*p.m*p.x - 4*p.a*p.m^3 + 64*p.b*p.l*p.m*p.x + 4*p.b*p.l*p.x - 4*p.b*p.m^2 - 4*p.l*p.m^2) + 16*p.l^2*p.m^2 + p.l^2*p.m - 4*p.l*p.m^2) (h:=fun e => 4*p.l^2*p.m*(16*p.m + 1)) (4*p.l^2*p.v*(16*p.m + 1)) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x21]
    try field_simp
    all_goals ring
  have f3 : ∀ᶠ e in tiny, 0 < (p.x21 e).b := by
    refine leading (g:=fun e => 16*p.b*p.l*p.m*p.v + p.b*p.l*p.v + e*(16*p.b*p.l*p.m*p.x + p.b*p.l*p.x - p.b*p.m^2) - p.l*p.m^2) (h:=fun e => p.l^2*p.m*(16*p.m + 1)) (p.l^2*p.v*(16*p.m + 1)) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [x21]
    try field_simp
    all_goals ring
  have r0 : ∀ᶠ e in tiny, 0 < ((p.s21 e).back (p.x21 e) (p.y21 e)).o := by
    refine leading (g:=fun e => e^3*(4*p.a*p.m^2*p.x + 4*p.b*p.m*p.x - 4*p.m^2*p.x) + e^2*(4*p.a*p.m^2*p.v + 4*p.b*p.m*p.v + p.l*p.m^2 + p.m^2*p.d - 4*p.m^2*p.v - 4*p.m*p.d*p.x) + e*(-4*p.a*p.m^2 - 4*p.b*p.m + 64*p.l*p.m*p.d*p.x + 4*p.l*p.m*p.v + 4*p.l*p.d*p.x + 4*p.m^2) + 64*p.l*p.m*p.d*p.v - 4*p.l*p.m + 4*p.l*p.d*p.v) (h:=fun e => 4*p.l^2*(16*p.m + 1)) (4*p.l^2*(16*p.m + 1)) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x21,y21,s21]
    try field_simp
    all_goals ring
  have r1 : ∀ᶠ e in tiny, 0 < ((p.s21 e).back (p.x21 e) (p.y21 e)).a+((p.s21 e).back (p.x21 e) (p.y21 e)).d := by
    refine leading (g:=fun e => 64*p.a*p.l*p.m*p.x + 4*p.a*p.l*p.x + 4*p.a*p.m^2 + e^2*(-4*p.a*p.m^2*p.x + 4*p.m^2*p.x) + e*(-4*p.a*p.m^2*p.v - 4*p.a*p.m*p.x - p.b*p.m - p.l*p.m^2 - p.m^2*p.d + 4*p.m^2*p.v + 4*p.m*p.x) - 64*p.l*p.m*p.x - p.l*p.m - 4*p.l*p.x - 4*p.m^2) (h:=fun e => 4*p.l^2*(16*p.m + 1)/e) ((p.l*(16*p.m + 1))*(4*p.a*p.v + p.l - 4*p.v)) (by have key := p.opposite; positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x21,y21,s21]
    try field_simp
    all_goals ring
  have r2 : ∀ᶠ e in tiny, 0 < ((p.s21 e).back (p.x21 e) (p.y21 e)).a+((p.s21 e).back (p.x21 e) (p.y21 e)).b := by
    refine leading (g:=fun e => 64*p.a*p.l*p.m^2*p.v + 4*p.a*p.l*p.m*p.v + 64*p.b*p.l*p.m*p.v + 4*p.b*p.l*p.v + e^3*(-4*p.a*p.m^3*p.x + 4*p.a*p.m^2*p.x - 4*p.b*p.m^2*p.x + 4*p.b*p.m*p.x + 4*p.m^2*p.d*p.x - 4*p.m^2*p.x) + e^2*(-4*p.a*p.m^3*p.v + 4*p.a*p.m^2*p.v - 4*p.b*p.m^2*p.v + 4*p.b*p.m*p.v - p.l*p.m^3 + p.l*p.m^2 - p.m^3*p.d + p.m^3 + 4*p.m^2*p.d*p.v + 4*p.m^2*p.d*p.x - 4*p.m^2*p.v - 4*p.m^2*p.x) + e*(64*p.a*p.l*p.m^2*p.x + 4*p.a*p.l*p.m*p.x + 4*p.a*p.m^3 + 64*p.b*p.l*p.m*p.x + 4*p.b*p.l*p.x + 4*p.b*p.m^2 - 4*p.l*p.m^2*p.v + 4*p.l*p.m^2 + 4*p.l*p.m*p.v) + 16*p.l^2*p.m^2 + p.l^2*p.m + 4*p.l*p.m^2) (h:=fun e => 4*p.l^2*p.m*(16*p.m + 1)) (4*p.l^2*p.v*(16*p.m + 1)) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x21,y21,s21]
    try field_simp
    all_goals ring
  have r3 : ∀ᶠ e in tiny, 0 < ((p.s21 e).back (p.x21 e) (p.y21 e)).b := by
    refine leading (g:=fun e => -4*p.b*e^3*p.m^2*p.x + 64*p.b*p.l*p.m*p.v + 4*p.b*p.l*p.v + e^2*(4*p.a*p.m^2*p.x - 4*p.b*p.m^2*p.v + p.b*p.m^2 + 4*p.m^2*p.d*p.x - 4*p.m^2*p.x) + e*(64*p.b*p.l*p.m*p.x + 4*p.b*p.l*p.x + 4*p.b*p.m^2 - 4*p.l*p.m^2*p.v + p.l*p.m^2) + 4*p.l*p.m^2) (h:=fun e => 4*p.l^2*p.m*(16*p.m + 1)) (4*p.l^2*p.v*(16*p.m + 1)) (by positivity)
      (by fun_prop) (by intro e he; positivity) ?_
    intro e he
    simp only [Rate.back,Rate.dot,x21,y21,s21]
    try field_simp
    all_goals ring
  filter_upwards [sa,sb,sd,sc,so,f0,f1,f2,f3,r0,r1,r2,r3] with e hsa hsb hsd hsc hso hf0 hf1 hf2 hf3 hr0 hr1 hr2 hr3
  exact ⟨⟨hsa,hsb,hsc,hsd,hso⟩,
    ⟨hf0,fun _ => hf1,fun _ => hf2,fun _ => hf3⟩,
    ⟨hr0,fun _ => hr1,fun _ => hr2,fun _ => hr3⟩⟩

end
end HexMesh.Cone.Sweep.Params
