import Cone.Align
namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj Filter Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/- A direct sweep can aim its far pole at a point in the open common
triangle. Only the near pole needs to be chosen jointly across faces. -/
namespace Equator

def short (p : Frame4) (e : ℝ) : Rate := ⟨e*p.a 3,e*p.b 3,e*p.d 3,e*p.o 3⟩
def long (e : ℝ) : Rate := ⟨1,1,1/e,1⟩

lemma short_c (p : Frame4) (e : ℝ) : (short p e).c = e*p.c 3 := by
  simp [Rate.c,short,Frame4.c]; ring
lemma short_pos {p : Frame4} (h : p.Pos) {e : ℝ} (he : 0 < e) : (short p e).Pos := by
  exact ⟨mul_pos he h.1,mul_pos he h.2.1,by rw [short_c];exact mul_pos he h.2.2.1,
    mul_pos he h.2.2.2.1,mul_pos he h.2.2.2.2⟩

lemma long_pos {e : ℝ} (he : 0 < e) : (long e).Pos := by
  have hh := one_div_pos.mpr he
  exact ⟨zero_lt_one,zero_lt_one,by simp [Rate.c,long];exact he,hh,zero_lt_one⟩

structure Rim (r : Rate) : Prop where
  a : 0 < r.a
  b : 0 < r.b
  o : 0 < r.o
  d : r.d = 0

variable {r : Rate}
lemma Rim.front (v : Rim r) : r.test uncut :=
  ⟨v.o,fun _ => by rw [v.d,add_zero];exact v.a,fun _ => add_pos v.a v.b,fun _ => v.b⟩

lemma Rim.join (v : Rim r) {x : Rate} (d : 0 < x.d) : x.join r := by
  simp only [Rate.join,v.d,mul_zero,sub_zero]
  exact ⟨mul_pos d v.o,mul_pos d v.a,mul_pos d v.b⟩

lemma Rim.near (v : Rim r) (p : Frame4) (x : Rate) :
    ∀ᶠ e in tiny, ((short p e).back x r).test uncut := by
  have g (u w : ℝ) (hw : 0 < w) :
      ∀ᶠ e in tiny, 0 < (1+(short p e).dot x)*w-(short p e).dot r*u := by
    apply leading (g:=fun _ => (short p 1).dot x*w-(short p 1).dot r*u)
      (h:=fun _ => 1) w hw (by fun_prop) (fun _ _ => zero_lt_one)
    intro e he
    simp only [short,Rate.dot]
    ring
  filter_upwards [g x.o r.o v.o,g (x.a+x.d) (r.a+r.d) (v.front.2.1 rfl),
    g (x.a+x.b) (r.a+r.b) (add_pos v.a v.b),g x.b r.b v.b] with e ho hd ha hb
  simp only [Rate.test,Rate.back,uncut,true_implies]
  exact ⟨ho,by linarith only [hd],by linarith only [ha],hb⟩

lemma Rim.far (v : Rim r) {y : Rate} (d : y.d < 0) :
    ∀ᶠ e in tiny, ((long e).back r y).test uncut := by
  have g (u w : ℝ) (hw : 0 < w) :
      ∀ᶠ e in tiny, 0 < (1+(long e).dot r)*u-(long e).dot y*w := by
    apply leading (g:=fun _ => (1+r.a+r.b+r.o)*u-(y.a+y.b+y.o)*w)
      (h:=fun e => e) (-y.d*w) (mul_pos (neg_pos.mpr d) hw) (by fun_prop) (fun _ he => he)
    intro e he
    simp only [long,Rate.dot,v.d]
    field_simp
    ring
  filter_upwards [g y.o r.o v.o,g (y.a+y.d) (r.a+r.d) (v.front.2.1 rfl),
    g (y.a+y.b) (r.a+r.b) (add_pos v.a v.b),g y.b r.b v.b] with e ho hd ha hb
  simp only [Rate.test,Rate.back,uncut,true_implies]
  exact ⟨ho,by linarith only [hd],by linarith only [ha],hb⟩

/-- A route specifies the common near pole, the sign checks left
after a cut, and a crossing point with three positive rim weights. -/
def Route (p q : Frame4) (L : H) (k : Cut) : Prop :=
  0 < L 3 ∧ ∃ (x r : Rate) (ρ : ℝ), L = p.mix x ∧ x.test k ∧ 0 < x.d ∧
    Rim r ∧ 0 < ρ ∧ p.mix r - L = ρ • (q.d - p.d)

variable {p q : Frame4} {L : H} {k : Cut} {σ : ℤ}

lemma neg_coord {x : Rate} (nz : σ ≠ 0) (u : sgn p.det = σ) (v : sgn q.det = -σ)
    (a : p.a = q.a) (b : p.b = q.b) (o : p.o = q.o)
    (l : L = p.mix x) (d : 0 < x.d) : ∃ y : Rate, L = q.mix y ∧ y.d < 0 := by
  have hv : q.det ≠ 0 := by
    intro z
    rw [z,sgn_zero] at v
    exact neg_ne_zero.mpr nz v.symm
  obtain ⟨i,j,t,g,eq⟩ := expand4 hv L
  have w : x.d * p.det = t * q.det := by
    have e := congrArg (fun z => vol p.a p.b z p.o) (l.symm.trans eq)
    change vol p.a p.b (p.mix x) p.o = vol p.a p.b _ p.o at e
    unfold Frame4.mix at e
    rw [Axes.vol_expand (p:=⟨p.a,p.b,p.d,p.o⟩),a,b,o,
      Axes.vol_expand (p:=⟨q.a,q.b,q.d,q.o⟩)] at e
    unfold Frame4.det
    rw [a,b,o]
    exact e
  have h := congrArg sgn w
  rw [sgn_mul,sgn_mul,sgn_pos d,u,v,one_mul,mul_neg] at h
  refine ⟨⟨i,j,t,g⟩,eq,?_⟩
  rcases lt_trichotomy t 0 with z|z|z
  · exact z
  · rw [z,sgn_zero,zero_mul,_root_.neg_zero] at h;exact (nz h).elim
  · rw [sgn_pos z,one_mul] at h;omega

lemma Route.travel (route : Route p q L k) (w : Dye)
    (nz : σ ≠ 0) (u : sgn p.det = σ) (v : sgn q.det = -σ)
    (a : p.a = q.a) (b : p.b = q.b) (o : p.o = q.o)
    (hp : p.Pos) (hq : q.Pos) :
    ∀ᶠ e in tiny, Realizes (k.cost + 13 + (uncut.cost + 13) + 6)
       (fun z => σ * (score p L (short p e) k w z - q.disk w z)) := by
  obtain ⟨hl,x,r,ρ,ex,s,dx,hr,hρ,eq⟩ := route
  obtain ⟨y,ey,dy⟩ := neg_coord nz u v a b o ex dx
  have hpm : p.mix r = q.mix r := by simp only [Frame4.mix,a,b,o,hr.d,zero_smul]
  have hrp : 0 < p.mix r 3 := by
    simp only [Frame4.mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hr.d,zero_mul,add_zero]
    exact add_pos (add_pos (mul_pos hr.a hp.1) (mul_pos hr.b hp.2.1))
      (mul_pos hr.o hp.2.2.2.2)
  filter_upwards [small_pos,hr.near p x,hr.far dy] with e he near far
  have lft := Frame4.certify nz u hp hl ex (rfl : p.mix r = _) (short_pos hp he) s near
  have rgt := Frame4.certify (neg_ne_zero.mpr nz) v hq hrp hpm ey (long_pos he) hr.front far
  apply (run w nz lft rgt a b o hρ eq
    (Frame4.safe_of u ex (rfl : p.mix r = _) (hr.join dx))).pointwise
  intro z
  rw [onestep]

end Equator
end
end HexMesh.Cone.Sweep
