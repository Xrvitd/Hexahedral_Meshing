import S488.Pair
import Cone.CrownBound

/-! A coplanar end: 6+108+58+159+151 = 482. The star replaces the last flexible
pair. It works for one of the two orders of that pair, because the layer below
the lid turns by less than a half turn at each corner. -/
namespace HexMesh.Cone.Shell.Adaptive
open Ratios HexMesh.Cone.Collar
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {p : Positions} {o : Space} {q : Face → Shape}

/-- Whether the star is visible does not depend on the weights. -/
lemma litB_weights (r w r' w' : Id → Scale) (i j : Face) (a : (face i).a = (face j).a)
    (h : (leaf q r w i).LitB (leaf q r w j)) : (leaf q r' w' i).LitB (leaf q r' w' j) := by
  obtain ⟨α,β,l,v,hl,k,eq⟩ := h
  have n := (r (face j).a).pos.ne'
  obtain ⟨c,hc⟩ : ∃ c : ℝ, (r' (face j).a).val = c*(r (face j).a).val :=
    ⟨(r' (face j).a).val/(r (face j).a).val,by field_simp⟩
  refine ⟨α,β,l,c*v,hl,k,?_⟩
  funext t
  have e := congrFun eq t
  simp only [Sheet.grid,Sheet.axes,leaf,a,hc,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e ⊢
  linear_combination c*e

theorem thread_star (l : Admissible p o) (h : Ordered p o q)
    (top : Same p 0 1) (mid : Same p 4 5) (g : OpenRay p o)
    (a : Same p 2 3) (r : Rising p) (t : J (p 7) (p 6) (p 4) o = -sense p o 0) :
    Realizes 476 (outside p o) := by
  have run : ∃ (u : Bool) (x w : Id → Scale), ((eqn q true 0 1 .direct).Holds x ∧
      (eqn q true 2 3 .direct).Holds x ∧ (eqn q true 4 5 .direct).Holds x ∧
      (eqn q true 6 7 .reverse).Holds x) ∧ ((eqn q false 0 1 .direct).Holds w ∧
      (eqn q false 2 3 .direct).Holds w ∧ (eqn q false 4 5 .direct).Holds w ∧
      (eqn q false 6 7 .reverse).Holds w) ∧
      Realizes 151 (fun z => outer p o x w 8 z + outer p o x w 9 z) := by
    have one : Id → Scale := fun _ => Scale.unit
    rcases waist_lit l h t one one with z|z
    · obtain ⟨x,r0,r1,r2,r3,r4⟩ := slide_weights q true false
      obtain ⟨w,w0,w1,w2,w3,w4⟩ := slide_weights q false false
      exact ⟨false,x,w,⟨r0,r1,r2,r3⟩,⟨w0,w1,w2,w3⟩,flex_star l h x w 8 9 rfl rfl (by decide)
        (.inr (litB_weights _ _ _ _ 8 9 rfl z)) r4 w4⟩
    · obtain ⟨x,r0,r1,r2,r3,r4⟩ := slide_weights q true true
      obtain ⟨w,w0,w1,w2,w3,w4⟩ := slide_weights q false true
      have r4' : (eqn q true 9 8 .forward).Holds x := by rw [←eqn_flip];exact r4
      have w4' : (eqn q false 9 8 .forward).Holds w := by rw [←eqn_flip];exact w4
      exact ⟨true,x,w,⟨r0,r1,r2,r3⟩,⟨w0,w1,w2,w3⟩,(flex_star l h x w 9 8 rfl rfl (by decide)
        (.inr (litB_weights _ _ _ _ 9 8 rfl z)) r4' w4').pointwise (fun _ => add_comm _ _)⟩
  obtain ⟨_,x,w,⟨r0,r1,r2,r3⟩,⟨w0,w1,w2,w3⟩,a4⟩ := run
  have fused := Double.merged l h x w top mid r0 w0 r2 w2 g
  have a1 := flex_pair l h x w 2 3 rfl rfl (by decide) .direct
    (fun _ => a) false (by intro t;cases t) r1 w1
  have a3 := flex_pair l h x w 6 7 rfl rfl (by decide) .reverse
    (by intro t;cases t) true (fun _ => rising_lt r h) r3 w3
  apply (((fused.add a1).add a3).add a4).pointwise
  intro z
  rw [add_right_comm (outer p o x w 0 z + outer p o x w 1 z) (outer p o x w 4 z + outer p o x w 5 z)]
  refine (ring_sum (fun i => outer p o x w i z)).symm.trans ?_
  unfold outer outside
  rw [show sense p o = fun i => winding i * sense p o 0 from funext (l.2.2)]
  exact telescope (footprint p z) (patch p o x w z) _

lemma thread_star_cases (l : Admissible p o) (top : Same p 0 1) (mid : Same p 4 5)
    (g : OpenRay p o) (a : Same p 2 3) (t : J (p 7) (p 6) (p 4) o = -sense p o 0)
    (r : Rising p ∨ Same p 6 7) : ∃ n ≤ 476, Realizes n (outside p o) := by
  obtain ⟨q,h⟩ := l.order
  rcases r with s|s
  · exact ⟨476,le_rfl,thread_star l h top mid g a s t⟩
  · exact ⟨399,by decide,project l ⟨true,true,true,true,false⟩
      ⟨fun _ => top,fun _ => a,fun _ => mid,fun _ => s,by simp⟩⟩
end
end HexMesh.Cone.Shell.Adaptive

namespace HexMesh.Cone.Collar.Crown
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2200000
set_option maxRecDepth 3600
variable {p : Positions} {o x : Space} {Ω : Set Space} {n : FormH}

theorem Dial.fill_star (t : Dial p o n) (s : Setting p o Ω) (w : Rising p ∨ Same p 6 7) :
    ∃ k ≤ 482, Realizes k (outside p o) := by
  obtain ⟨x,u⟩ := t.inside s
  have r : Rising (rest p o n) ∨ Same (rest p o n) 6 7 := by
    cases w with
    | inl z => exact .inl z
    | inr z => exact .inr z
  have ad := u.admissible s t
  have waist : J (rest p o n 7) (rest p o n 6) (rest p o n 4) x = -sense (rest p o n) x 0 := by
    obtain ⟨m,z,mo,mx⟩ := u.floor
    rw [ad.2]
    exact (viewed (z 7 (by decide)) (z 6 (by decide)) (z 4 (by decide)) mx mo).trans s.sign
  obtain ⟨k,h,a⟩ := thread_star_cases ad.1 t.top t.middle u.ray t.axis waist r
  refine ⟨6+k,by omega,?_⟩
  apply ((u.six s t).add a).pointwise
  intro z
  ring

theorem Setting.solve_star (s : Setting p o Ω) : ∃ k ≤ 482, Realizes k (outside p o) := by
  obtain ⟨_,t⟩ := s.dial
  rcases rotate_rising s.picture.good with a|b|c
  · exact t.fill_star s (.inl a)
  · exact t.fill_star s (.inr b)
  · obtain ⟨_,v⟩ := s.flip.dial
    rw [←s.picture.mirror_eq.2]
    exact v.fill_star s.flip (.inl c)
end
end HexMesh.Cone.Collar.Crown
#print axioms HexMesh.Cone.Shell.Adaptive.thread_star
#print axioms HexMesh.Cone.Collar.Crown.Setting.solve_star
