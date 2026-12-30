import Cone.LensMove
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


lemma twice (p : Positions) : swapEnds (swapEnds p) = p := by
  funext i
  fin_cases i <;> rfl

def still (u : LowerPlan p o) : Glide u.f := ⟨u.s,0,0,le_rfl,le_rfl,by simp,by simp⟩

def motor (u : LowerPlan p o) : Motor (swapEnds p) o u.f := by
  refine ⟨still u,u.n,u.l,u.matched,u.level,u.high,?_,?_,?_,?_,?_,?_,u.light.no,
    u.light.ni,u.light.nj,u.light.nk,u.light.nr⟩
  · simpa [still,Glide.U] using u.light.na
  · simpa [still,Glide.V] using u.light.nb
  · simpa [still,Glide.W] using u.light.nc
  · simpa [still,Glide.D] using u.light.nd
  · simpa [still] using u.light.np
  · simpa [still] using u.light.nq

lemma corners_low (u : LowerPlan p o) (L : H) :
    (still u).E L=u.f.E u.s L ∧ (still u).F L=u.f.F u.s L ∧
    (still u).G L=u.f.G u.s L ∧ (still u).K L=u.f.J u.s L := by
  simp [Glide.E,Glide.F,Glide.G,Glide.K,Glide.I,Glide.J,Glide.U,Glide.V,Glide.W,Glide.D,
    Roof.E,Roof.F,Roof.G,Roof.J,still]

lemma turns (u : LowerPlan p o) (L : H) :
    (motor u).move L = swapEnds (turnBottom u L) := by
  obtain ⟨a,b,c,d⟩ := corners_low u L
  have eq : (motor u).g = still u := rfl
  rw [Motor.move,eq,a,b,c,d]
  funext i
  fin_cases i <;> rfl

lemma low_lens (u : LowerPlan p o) (r : Room u.f u.s o u.l L)
    (a : Vista p o Ω) : Lens (swapEnds p) (swapEnds (turnBottom u L)) o u.n u.l L := by
  obtain ⟨b,c,d,e⟩ := corners_low u L
  have v : Vault u.f (still u) o u.l L :=
    ⟨r.orig,r.high,by rw [b]; exact r.e,by rw [c];exact r.b,by rw [d];exact r.c,by rw [e];exact r.d⟩
  rw [←turns]
  exact motor_lens (motor u) v a.swap.pic a.swap.up

lemma low_view (u : LowerPlan p o) (r : Room u.f u.s o u.l L)
    (a : Vista p o Ω) : Vista (turnBottom u L) o (range (swapEnds (turnBottom u L))) := by
  have e := ((low_lens u r a).view a.swap).swap
  rwa [twice] at e
end
end HexMesh.Cone.Collar.Window
