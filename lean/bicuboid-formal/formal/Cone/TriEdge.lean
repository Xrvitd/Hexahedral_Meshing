import Cone.TriWest

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

/-- The first normal on a moving face can tend to zero. We divide
just that normal by the small parameter and keep the other signs strict. -/
def keep (x y s : Rate) (d : ℝ) :=
  0 < d+dx s x-dx s y ∧
  0 < (d+dx s x)*(y.a+y.b)-dx s y*(x.a+x.b) ∧
  0 < (d+dx s x)*y.b-dx s y*x.b

def lateral (x y s : Rate) (d : ℝ) :=
  (d+dx s x)*(y.a+y.d)-dx s y*(x.a+x.d)

def smooth (x : ℝ → Rate) :=
  Continuous (fun e => (x e).a) ∧ Continuous (fun e => (x e).b) ∧ Continuous (fun e => (x e).d)

lemma valid {x y : ℝ → Rate} {s : Rate} {c : Cut} {d : ℝ → ℝ}
    (a : smooth x) (b : smooth y) (q : Continuous d)
    (first : ∀ᶠ e in tiny, inside (x e) c)
    (next : keep (x 0) (y 0) s (d 0))
    (edge : ∀ᶠ e in tiny, 0 < lateral (x e) (y e) s (d e)) :
    ∀ᶠ e in tiny, OK (x e) (y e) s c (d e) := by
  obtain ⟨i,j,k⟩ := a
  obtain ⟨u,v,w⟩ := b
  have e0 : ∀ᶠ e in tiny, 0 < d e+dx s (x e)-dx s (y e) :=
    persists (by unfold dx; fun_prop) next.1
  have e2 : ∀ᶠ e in tiny, 0 < (d e+dx s (x e))*((y e).a+(y e).b)-dx s (y e)*((x e).a+(x e).b) :=
    persists (by unfold dx; fun_prop) next.2.1
  have e3 : ∀ᶠ e in tiny, 0 < (d e+dx s (x e))*(y e).b-dx s (y e)*(x e).b :=
    persists (by unfold dx; fun_prop) next.2.2
  filter_upwards [first,e0,edge,e2,e3] with e h0 h1 h2 h3 h4
  exact ⟨h0,h1,h2,h3,h4⟩

lemma slope {f g : ℝ → ℝ} (hc : Continuous g) (hp : 0 < g 0)
    (eq : ∀ t : ℝ, f t = t*g t) : ∀ᶠ e in tiny, 0 < f e := by
  filter_upwards [small_pos,persists hc.continuousAt hp] with e h r
  rw [eq]
  exact mul_pos h r

end
end HexMesh.Cone.Sweep.Trident

