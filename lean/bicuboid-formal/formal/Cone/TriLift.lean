import Cone.PortMesh

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

/- All sweeps in a connected chain allow two common perturbations.
First translate every pole along the apex to enter the affine chart.
Then add the same infinitesimal physical displacement to every rail. -/

def tri (a b d : ℝ) : Rate := ⟨a,b,d,0⟩

def boost (x : Rate) (h : ℝ) : Rate := ⟨x.a,x.b,x.d,h⟩
def up (L O : H) (h : ℝ) := L + h • O
def excite (p : Frame4) (s : Rate) (e : ℝ) : Rate :=
  ⟨s.a+e*p.a 3,s.b+e*p.b 3,s.d+e*p.d 3,e*p.o 3⟩

lemma excite_c (p : Frame4) (s : Rate) (e : ℝ) :
    (excite p s e).c = s.c+e*p.c 3 := by
  simp only [excite,Rate.c,Frame4.c,Pi.add_apply,Pi.sub_apply]
  ring

def Nonneg (s : Rate) :=
  0 ≤ s.a ∧ 0 ≤ s.b ∧ 0 ≤ s.c ∧ 0 ≤ s.d ∧ s.o = 0

lemma excite_pos {p : Frame4} {s : Rate} {e : ℝ}
    (hp : p.Pos) (hs : Nonneg s) (he : 0 < e) : (excite p s e).Pos := by
  refine ⟨add_pos_of_nonneg_of_pos hs.1 (mul_pos he hp.1),
    add_pos_of_nonneg_of_pos hs.2.1 (mul_pos he hp.2.1),?_,
    add_pos_of_nonneg_of_pos hs.2.2.2.1 (mul_pos he hp.2.2.2.1),mul_pos he hp.2.2.2.2⟩
  rw [excite_c]
  exact add_pos_of_nonneg_of_pos hs.2.2.1 (mul_pos he hp.2.2.1)

def dx (s x : Rate) := s.a*x.a + s.b*x.b + s.d*x.d
def inside (x : Rate) (c : Cut) :=
  (c.first=false → 0 < x.a+x.d) ∧ (c.second=false → 0 < x.a+x.b) ∧
    (c.third=false → 0 < x.b)

def Post (x y s : Rate) (d : ℝ) :=
  0 < d+dx s x-dx s y ∧
  0 < (d+dx s x)*(y.a+y.d)-dx s y*(x.a+x.d) ∧
  0 < (d+dx s x)*(y.a+y.b)-dx s y*(x.a+x.b) ∧
  0 < (d+dx s x)*y.b-dx s y*x.b

def Across (x y : Rate) :=
  0 < x.d-y.d ∧ 0 < x.d*y.a-x.a*y.d ∧ 0 < x.d*y.b-x.b*y.d

def OK (x y s : Rate) (c : Cut) (d : ℝ) :=
  inside x c ∧ Post x y s d

/-- Coordinates of a pole in the quotient by the line through the apex. -/
def At (p : Frame4) (L : H) (x : Rate) (d : ℝ) :=
  ∃ z : ℝ, d • L = x.a • p.a + x.b • p.b + x.d • p.d + z • p.o

def norm (x : Rate) (d : ℝ) := tri (x.a/d) (x.b/d) (x.d/d)

lemma At.lift {p : Frame4} {L : H} {x : Rate} {d : ℝ} (h : At p L x d) (hd : 0 < d) :
    ∃ t : ℝ, ∀ a : ℝ, up L p.o a = p.mix (boost (norm x d) (t+a)) := by
  obtain ⟨z,e⟩ := h
  refine ⟨z/d,fun a => ?_⟩
  have r := congrArg (fun w : H => (1/d) • w) e
  dsimp only at r
  rw [smul_smul,one_div,inv_mul_cancel₀ hd.ne',one_smul] at r
  rw [up,r]
  funext i
  simp only [Frame4.mix,boost,norm,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma OK.divide {x y s : Rate} {c : Cut} {d : ℝ} (h : OK x y s c d) (hd : 0 < d) :
    OK (norm x d) (norm y d) s c 1 := by
  obtain ⟨⟨a,b,k⟩,w,i,j,l⟩ := h
  simp only [OK,inside,Post,norm,tri,dx] at *
  refine ⟨⟨fun t => ?_,fun t => ?_,fun t => ?_⟩,?_,?_,?_,?_⟩
  · rw [←add_div];exact div_pos (a t) hd
  · rw [←add_div];exact div_pos (b t) hd
  · exact div_pos (k t) hd
  · field_simp;linarith only [w]
  · field_simp;linarith only [i]
  · field_simp;linarith only [j]
  · field_simp;linarith only [l]

lemma Across.divide {x y : Rate} {d : ℝ} (h : Across x y) (hd : 0 < d) :
    Across (norm x d) (norm y d) := by
  obtain ⟨a,b,c⟩ := h
  simp only [Across,norm,tri]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> linarith

lemma high {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ h : ℝ in atTop, 0 < b+h*a := by
  filter_upwards [eventually_gt_atTop (-b/a)] with h r
  linarith only [(div_lt_iff₀ ha).mp r]

lemma persists {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h : 0 < f 0) :
    ∀ᶠ e in tiny, 0 < f e :=
  (hf.continuousWithinAt : ContinuousWithinAt f (Set.Ioi 0) 0).eventually
    (lt_mem_nhds h)

end
end HexMesh.Cone.Sweep.Trident

