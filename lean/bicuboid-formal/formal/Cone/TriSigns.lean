import Cone.TriTune

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

lemma opens {x y : ℝ → Rate} {s : Rate} {k : Cut} {d : ℝ}
    (h : OK (x 0) (y 0) s k d)
    (a : Continuous (fun e => (x e).a)) (b : Continuous (fun e => (x e).b))
    (c : Continuous (fun e => (x e).d)) (j : Continuous (fun e => (y e).a))
    (l : Continuous (fun e => (y e).b)) (q : Continuous (fun e => (y e).d)) :
    ∀ᶠ e in tiny, OK (x e) (y e) s k d := by
  obtain ⟨⟨ma,mb,mc⟩,g,u,v,w⟩ := h
  have z1 : ∀ᶠ e in tiny, k.first=false → 0 < (x e).a+(x e).d := by
    by_cases z : k.first=false
    · exact (persists (a.add c).continuousAt (ma z)).mono (fun _ he _ => he)
    exact Eventually.of_forall fun _ hx => (z hx).elim
  have z2 : ∀ᶠ e in tiny, k.second=false → 0 < (x e).a+(x e).b := by
    by_cases z : k.second=false
    · exact (persists (a.add b).continuousAt (mb z)).mono (fun _ he _ => he)
    exact Eventually.of_forall fun _ hx => (z hx).elim
  have z3 : ∀ᶠ e in tiny, k.third=false → 0 < (x e).b := by
    by_cases z : k.third=false
    · exact (persists b.continuousAt (mc z)).mono (fun _ he _ => he)
    exact Eventually.of_forall fun _ hx => (z hx).elim
  have e0 : ∀ᶠ e in tiny, 0 < d+dx s (x e)-dx s (y e) :=
    persists (by unfold dx; fun_prop) g
  have e1 : ∀ᶠ e in tiny, 0 < (d+dx s (x e))*((y e).a+(y e).d)-dx s (y e)*((x e).a+(x e).d) :=
    persists (by unfold dx; fun_prop) u
  have e2 : ∀ᶠ e in tiny, 0 < (d+dx s (x e))*((y e).a+(y e).b)-dx s (y e)*((x e).a+(x e).b) :=
    persists (by unfold dx; fun_prop) v
  have e3 : ∀ᶠ e in tiny, 0 < (d+dx s (x e))*(y e).b-dx s (y e)*(x e).b :=
    persists (by unfold dx; fun_prop) w
  filter_upwards [z1,z2,z3,e0,e1,e2,e3] with e h1 h2 h3 k0 k1 k2 k3
  exact ⟨⟨h1,h2,h3⟩,k0,k1,k2,k3⟩

lemma clears {x y : ℝ → Rate}
    (h : Across (x 0) (y 0))
    (a : Continuous (fun e => (x e).a)) (b : Continuous (fun e => (x e).b))
    (c : Continuous (fun e => (x e).d)) (j : Continuous (fun e => (y e).a))
    (l : Continuous (fun e => (y e).b)) (q : Continuous (fun e => (y e).d)) :
    ∀ᶠ e in tiny, Across (x e) (y e) := by
  have x0 : ∀ᶠ e in tiny, 0 < (x e).d-(y e).d := persists (c.sub q).continuousAt h.1
  have x1 : ∀ᶠ e in tiny, 0 < (x e).d*(y e).a-(x e).a*(y e).d :=
    persists (by fun_prop) h.2.1
  have x2 : ∀ᶠ e in tiny, 0 < (x e).d*(y e).b-(x e).b*(y e).d :=
    persists (by fun_prop) h.2.2
  filter_upwards [x0,x1,x2] with e u v w
  exact ⟨u,v,w⟩

end
end HexMesh.Cone.Sweep.Trident

