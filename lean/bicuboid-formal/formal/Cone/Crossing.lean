import Cone.Equator
namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj Filter Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Equator
open Params
variable {p q u v : Frame4}

lemma coef_neg {x a b : ℝ} (z : sgn b ≠ 0) (h : sgn a = -sgn b) (k : a=x*b) :
    x < 0 := by
  rcases lt_trichotomy x 0 with lt|eq|gt
  · exact lt
  · rw [k,eq,zero_mul,sgn_zero] at h; omega
  · rw [k,sgn_mul,sgn_pos gt,one_mul] at h; omega

lemma det_c (p : Frame4) : vol p.a p.b p.c p.o = p.det := by
  rw [swap₃,Frame4.c,Collar.vsub,vadd,on₁,on₂,zero_add,sub_zero,swap₃ p.a p.b p.o p.d,_root_.neg_neg]
  rfl

lemma transposed (p : Frame4) : vol p.c p.d p.o p.a = -p.det := by
  simp only [Frame4.c,Frame4.det,vol,four,asRow,det3,Pi.sub_apply,Pi.add_apply]
  ring

lemma flank (p : Frame4) : vol p.c p.b p.o p.a = p.det := by
  simp only [Frame4.c,Frame4.det,vol,four,asRow,det3,Pi.sub_apply,Pi.add_apply]
  ring

/-- In the basis B,C,Y,O, A is across both adjacent faces. -/
lemma across (nz : sgn p.det ≠ 0)
    (opp : sgn q.det = -sgn p.det) (adj : sgn u.det = sgn p.det)
    (a : p.a=q.a) (b : p.b=q.b) (o : p.o=q.o) (w : u.o=p.o)
    {β γ δ : ℝ} (hb : 0 < β) (hc : 0 < γ) (hy : 0 < δ)
    (B : p.b=β • u.d) (C : p.c=γ • u.c) (Y : q.c=δ • u.a) :
    ∃ s t r h : ℝ, 0 < s ∧ 0 < t ∧
       q.c = (-t) • p.a + r • p.b + (-s) • p.c + h • p.o := by
  have n : vol p.a p.b p.c p.o ≠ 0 := by
    rw [det_c];intro e;apply nz;rw [e,sgn_zero]
  obtain ⟨x,r,z,h,eq⟩ := expand4 n q.c
  have zs : z < 0 := by
    apply coef_neg nz opp
    rw [←det_c q,←a,←b,←o,eq,Axes.vol_expand (p:=⟨p.a,p.b,p.c,p.o⟩)]
    exact congrArg (z * ·) (det_c p)
  have xs : x < 0 := by
    have id : vol p.c p.b p.o q.c = x * p.det := by
      rw [eq,vadd,vadd,vadd,vmul,vmul,vmul,vmul,on₁,on₂,on₃,flank]
      ring
    have si : sgn (vol p.c p.b p.o q.c) = -sgn p.det := by
      rw [C,B,Y,←w,show u.o=(1:ℝ) • u.o from (one_smul ℝ _).symm,
        vol_sgn _ _ _ _ hc hb zero_lt_one hy,transposed,sgn_minus,adj]
    exact coef_neg nz si id
  exact ⟨-z,-x,r,h,neg_pos.mpr zs,neg_pos.mpr xs,by simpa using eq⟩

lemma small_linear {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ e in tiny, 0 < a+e*b :=
  leading (g:=fun _ => b) (h:=fun _ => 1) a ha (by fun_prop)
    (fun _ _ => zero_lt_one) (fun _ _ => mul_one _)

def pole (p q : Frame4) (e : ℝ) := p.b + e • (p.c - (2:ℝ) • q.c) + p.o
lemma pole_pos (hp : p.Pos) (q : Frame4) : ∀ᶠ e in tiny, 0 < pole p q e 3 := by
  filter_upwards [small_linear (add_pos hp.2.1 hp.2.2.2.2) (p.c 3 - 2*q.c 3)] with e h
  simp only [pole,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linarith

lemma cap_route (hp : p.Pos) (a : p.a=q.a) (b : p.b=q.b)
    {s t r h : ℝ} (hs : 0 < s) (ht : 0 < t)
    (eq : q.c = (-t) • p.a + r • p.b + (-s) • p.c + h • p.o) :
    ∀ᶠ e in tiny, Route p q (pole p q e) skip1 := by
  have sp : 0 < 1+s := by positivity
  have sw : 0 < 1+2*s := by positivity
  filter_upwards [small_pos,pole_pos hp q,small_linear zero_lt_one (-(2*h)),
    small_linear zero_lt_one (2*t-2*r),small_linear zero_lt_one (1+2*s-2*r),
    small_linear zero_lt_one (-r/(1+s)),small_linear zero_lt_one (-h/(1+s))] with e he pl hx hy hz hu hv
  refine ⟨pl,⟨e*(2*t-1-2*s),1+e*(1+2*s-2*r),e*(1+2*s),1+e*(-(2*h))⟩,
    ⟨e*t/(1+s),1+e*(-r/(1+s)),0,1+e*(-h/(1+s))⟩,e*(1+2*s)/(1+s),?_,
    ⟨hx,by simp [skip1],fun _ => ?_,fun _ => hz⟩,mul_pos he sw,
    ⟨div_pos (mul_pos he ht) sp,hu,hv,rfl⟩,div_pos (mul_pos he sw) sp,?_⟩
  · unfold pole
    rw [eq]
    funext i; simp only [Frame4.mix,Frame4.c,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · dsimp only;linarith only [hy]
  · have sh : q.d-p.d=q.c-p.c := by rw [Frame4.c,Frame4.c,←a,←b];abel
    unfold pole
    rw [sh,eq]
    funext i; simp only [Frame4.mix,Frame4.c,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
def Clear (a b d t o : H) : Prop := ∃ i j l h : ℝ, 0 < i ∧ 0 ≤ j ∧ 0 < l ∧ 0 ≤ h ∧
  t = i • a + j • b + (-l) • d + h • o

lemma waist_route (hp : p.Pos) (w : u.o=p.o)
    {β γ δ : ℝ} (hb : 0 < β) (hc : 0 < γ) (_hy : 0 < δ)
    (B : p.b=β • u.d) (C : p.c=γ • u.c) (Y : q.c=δ • u.a)
    (clear : Clear u.a u.b u.d v.d u.o) :
    ∀ᶠ e in tiny, Route u v (pole p q e) skip2 := by
  obtain ⟨i,j,l,h,hi,hj,hl,hh,eq⟩ := clear
  have hd : 0 < 1+l := by positivity
  have hpz : 0 < β/(1+l)*i := by positivity
  filter_upwards [small_pos,pole_pos hp q,small_linear hb (-(2*δ)),
    small_linear hpz (γ/(1+l)*i-(γ+2*δ))] with e he pl ha hu
  let ρ := (β+e*γ)/(1+l)
  have pr : 0 < ρ := by unfold ρ;positivity
  have eg := mul_pos he hc
  refine ⟨pl,⟨-e*(γ+2*δ),e*γ,β+e*γ,1⟩,⟨-e*(γ+2*δ)+ρ*i,e*γ+ρ*j,0,1+ρ*h⟩,
    ρ,?_,⟨zero_lt_one,fun _ => ?_,by simp [skip2],fun _ => eg⟩,add_pos hb eg,
    ⟨?_,add_pos_of_pos_of_nonneg eg (mul_nonneg pr.le hj),add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg pr.le hh),rfl⟩,pr,?_⟩
  · unfold pole
    rw [B,C,Y,←w]
    funext k; simp only [Frame4.mix,Frame4.c,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · dsimp only;linarith only [ha]
  · dsimp only [ρ]
    convert hu using 1; ring
  · unfold pole ρ
    rw [eq,B,C,Y,←w]
    funext k; simp only [Frame4.mix,Frame4.c,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

theorem common (hp : p.Pos) (nz : sgn p.det ≠ 0)
    (opp : sgn q.det = -sgn p.det) (adj : sgn u.det = sgn p.det)
    (a : p.a=q.a) (b : p.b=q.b) (o : p.o=q.o) (w : u.o=p.o)
    {β γ δ : ℝ} (hb : 0 < β) (hc : 0 < γ) (hy : 0 < δ)
    (B : p.b=β • u.d) (C : p.c=γ • u.c) (Y : q.c=δ • u.a)
    (clear : Clear u.a u.b u.d v.d u.o) :
    ∃ L, Route p q L skip1 ∧ Route u v L skip2 := by
  obtain ⟨s,t,r,h,hs,ht,eq⟩ := across nz opp adj a b o w hb hc hy B C Y
  obtain ⟨e,u,v⟩ := ((cap_route hp a b hs ht eq).and
    (waist_route hp w hb hc hy B C Y clear)).exists
  exact ⟨_,u,v⟩

end Equator
end
end HexMesh.Cone.Sweep
