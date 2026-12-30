import Cone.TriEdge

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

namespace Tune
variable (p : Tune)

def d8 (e : ℝ) := 1 + p.m.val*e*p.l
def x8 (e : ℝ) := tri (e*p.d8 e+p.a₀ e*p.m.val*(p.x+e*p.a-e*p.l))
    (e*p.d8 e+p.a₀ e*(p.y+p.m.val*e*p.b)) 0
def y8 (e : ℝ) := tri ((e+p.a₀ e*p.m.val*(p.x+e*p.a))*p.d8 e)
    ((e+p.a₀ e*(p.y+p.m.val*e*p.b))*p.d8 e) (-(p.m.val*e*p.l)*p.a₀ e*p.d8 e)
def xe (e : ℝ) := tri (-p.p₀*p.d8 e) (e*p.d8 e) (p.a₀ e*p.d8 e)
def se := tri 0 (p.m.val^2*p.ℓ) (p.m.val*p.ℓ)

lemma nne : Nonneg p.se := by
  have a := mul_pos (pow_pos p.pm 2) p.pl'
  have b := mul_pos p.pm p.pl'
  simp [Nonneg,se,tri,Rate.c,a.le,b.le,(add_pos a b).le]

lemma pd8 (e : ℝ) (he : 0 < e) : 0 < p.d8 e :=
  add_pos zero_lt_one (mul_pos (mul_pos p.pm he) p.pl)

lemma step_pos (e : ℝ) (he : 0 < e) : 0 < p.step e :=
  div_pos (mul_pos (add_pos p.pp he) (mul_pos (mul_pos p.pm he) p.pl)) (p.pd8 e he)

lemma far8 : ∀ᶠ e in tiny, inside (p.x8 e) uncut ∧ Across (p.x8 e) (p.y8 e) := by
  have a : ∀ᶠ e in tiny, 0 < (p.x8 e).a := by
    apply persists (by dsimp only [x8,d8,a₀,tri];fun_prop)
    simpa [x8,a₀,tri] using mul_pos (mul_pos p.pp p.pm) p.px
  have b : ∀ᶠ e in tiny, 0 < (p.x8 e).b := by
    apply persists (by dsimp only [x8,d8,a₀,tri];fun_prop)
    simpa [x8,a₀,tri] using mul_pos p.pp p.py
  filter_upwards [a,b,small_pos] with e h k he
  have w : (p.y8 e).d < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos p.pm he) p.pl)) (add_pos p.pp he))
      (p.pd8 e he)
  have z : (p.x8 e).d = 0 := rfl
  rw [inside,Across,z,add_zero,zero_mul,zero_mul,zero_sub,zero_sub,zero_sub]
  exact ⟨⟨fun _ => h,fun _ => add_pos h k,fun _ => k⟩,neg_pos.mpr w,
    neg_pos.mpr (mul_neg_of_pos_of_neg h w),neg_pos.mpr (mul_neg_of_pos_of_neg k w)⟩

lemma post8 : Post (p.xe 0) (p.x8 0) p.se (p.d8 0) := by
  have balance : dx p.se (p.xe 0) = dx p.se (p.x8 0) := by
    simp only [dx,se,xe,x8,a₀,d8,tri,mul_zero,zero_mul,add_zero,sub_zero,mul_one,zero_add]
    linear_combination -p.m.val*p.ℓ*p.p₀*p.by_y
  have g : 0 < dx p.se (p.xe 0) := by
    simpa [dx,se,xe,a₀,d8,tri] using mul_pos (mul_pos p.pm p.pl') p.pp
  rw [Post,←balance,show p.d8 0 = 1 by simp [d8]]
  have b : (p.xe 0).b = 0 := by simp [xe,tri]
  have a : (p.xe 0).a = -p.p₀ := by simp [xe,d8,tri]
  have d : (p.xe 0).d = p.p₀ := by simp [xe,d8,tri,a₀]
  have u : 0 < (p.x8 0).a := by simpa [x8,a₀,tri] using mul_pos (mul_pos p.pp p.pm) p.px
  have v : 0 < (p.x8 0).b := by simpa [x8,a₀,tri] using mul_pos p.pp p.py
  rw [a,b,d,show (p.x8 0).d = 0 from rfl]
  have t := add_pos zero_lt_one g
  exact ⟨by linarith,by linarith only [mul_pos t u],
    by linarith only [mul_pos t (add_pos u v),mul_pos g p.pp],by linarith only [mul_pos t v]⟩

lemma front : ∀ᶠ e in tiny, (inside (p.x8 e) uncut ∧ Across (p.x8 e) (p.y8 e)) ∧
    OK (p.xe e) (p.x8 e) p.se skip2 (p.d8 e) := by
  refine p.far8.and (valid ?_ ?_ ?_ ?_ ⟨p.post8.1,p.post8.2.2⟩ ?_)
  · unfold smooth;dsimp only [xe,tri,d8,a₀];exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  · unfold smooth;dsimp only [x8,tri,d8,a₀];exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  · unfold d8;fun_prop
  · filter_upwards [small_pos] with e h
    have v := mul_pos h (p.pd8 e h)
    simp only [inside,xe,tri,a₀,skip2]
    exact ⟨fun _ => by linarith only [v],by simp,fun _ => v⟩
  · apply persists
    · dsimp only [lateral,dx,x8,xe,tri,d8,a₀];fun_prop
    exact p.post8.2.1

end Tune

end
end HexMesh.Cone.Sweep.Trident

