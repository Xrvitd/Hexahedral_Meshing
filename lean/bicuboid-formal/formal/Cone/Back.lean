import Cone.Coordinates

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj 
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


namespace Frame4

variable {p : Frame4} {k : Cut} {s x y : Rate} {L R : H} {σ : ℤ}

lemma evaluator (s : Rate) (d : p.det ≠ 0) :
    ∃ f : H →ₗ[ℝ] ℝ, ∀ u, f (p.mix u) = s.dot u := by
  have eq : LinearMap.det p.basis ≠ 0 := by
    have t := vol_linear p.basis A.col B.col D₀.col O.col
    change vol (p.mix A) (p.mix B) (p.mix D₀) (p.mix O) = _ at t
    rw [atA,atB,atD,atO] at t
    exact left_ne_zero_of_mul (t ▸ (show vol p.a p.b p.d p.o ≠ 0 from d))
  let f := LinearMap.equivOfDetNeZero p.basis eq
  let g : H →ₗ[ℝ] ℝ := {
    toFun := fun u => s.a*u 0+s.b*u 1+s.d*u 2+s.o*u 3
    map_add' := by intro a b; simp only [Pi.add_apply];ring
    map_smul' := by intro a b; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring }
  refine ⟨g.comp f.symm.toLinearMap, fun u => ?_⟩
  change g (f.symm (f u.col)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma after_move (d : p.det ≠ 0) (s x y : Rate)
    (lit : 0 < x.o) :
    let g := p.move (p.mix x) s
    let z := p.mix (s.back x y)
    vol g.a g.b g.d (p.mix y) = vol p.a p.b p.d z ∧
    vol g.c g.b g.o (p.mix y) = vol p.c p.b p.o z ∧
    vol g.c g.d g.o (p.mix y) = vol p.c p.d p.o z ∧
    vol g.a g.d g.o (p.mix y) = vol p.a p.d p.o z := by
  intro g z
  obtain ⟨n,hn⟩ := evaluator s d
  have nz : vol p.a p.b p.d (p.mix x) ≠ 0 := by
    rw [(p.surfaces x).1];exact mul_ne_zero lit.ne' d
  let F := push n (p.mix x)
  have strip (a b c : H) :
      vol (F a) (F b) (F c) (p.mix y) = vol a b c z := by
    have h := vol_linear (push n (p.mix x)) a b c (p.mix y)
    rw [pushing n _ (p.mix y),vadd,vmul,pin n nz,hn x,hn y,
      show vol (push n (p.mix x) a) (push n (p.mix x) b) (push n (p.mix x) c) (p.mix x) =
        vol a b c (p.mix x) from vpush _ _ _ _ _ _ _] at h
    have e : z = (1+s.dot x) • p.mix y - (s.dot y) • p.mix x := by
      unfold z mix Rate.back
      dsimp only
      simp only [smul_add,sub_smul,smul_smul]
      abel
    rw [e,Collar.vsub,vmul,vmul]
    exact eq_sub_of_add_eq h
  have a : F p.a = g.a := by
    have t : n p.a = s.a := by have t := hn A;rw [atA] at t;simpa [Rate.dot,A] using t
    change p.a + n p.a • p.mix x = _;rw [t];rfl
  have b : F p.b = g.b := by
    have t : n p.b = s.b := by have t := hn B;rw [atB] at t;simpa [Rate.dot,B] using t
    change p.b + n p.b • p.mix x = _;rw [t];rfl
  have d' : F p.d = g.d := by
    have t : n p.d = s.d := by have t := hn D₀;rw [atD] at t;simpa [Rate.dot,D₀] using t
    change p.d + n p.d • p.mix x = _;rw [t];rfl
  have c : F p.c = g.c := by rw [Frame4.c,map_sub,map_add,b,d',a];rfl
  have o : F p.o = g.o := by
    have t : n p.o = s.o := by have t := hn O;rw [atO] at t;simpa [Rate.dot,O] using t
    change p.o + n p.o • p.mix x = _;rw [t];rfl
  rw [←a,←b,←c,←d',←o]
  exact ⟨strip _ _ _,strip _ _ _,strip _ _ _,strip _ _ _⟩

lemma certify (nz : σ ≠ 0) (e : sgn p.det = σ) (hp : p.Pos)
    (l : 0 < L 3) (u : L = p.mix x) (v : R = p.mix y)
    (j : s.Pos) (f : x.test k) (r : (s.back x y).test uncut) : Ready p L R s k σ := by
  have d : p.det ≠ 0 := by intro h;rw [h,sgn_zero] at e;exact nz e.symm
  subst L R
  refine ⟨hp,j,l,align e f,?_⟩
  obtain ⟨a,b,c,h⟩ := after_move d s x y f.1
  rw [Aligned,a,b,c,h]
  exact align e r

end Frame4

end
end HexMesh.Cone.Sweep

