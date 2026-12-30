import Cone.TriLift

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable {x y s : Rate} {p : Frame4} {L R : H} {c : Cut} {d : ℝ} {σ : ℤ}

lemma height_back (h : Post x y s 1) (a b : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ᶠ e in tiny,
    ((excite p s e).back (boost x (a+l)) (boost y (b+l))).test uncut := by
  obtain ⟨z,u,v,w⟩ := h
  filter_upwards [high z ((1+dx s x)*b-dx s y*a)] with l hl
  let f := fun e => (excite p s e).back (boost x (a+l)) (boost y (b+l))
  change ∀ᶠ e in tiny, (f e).test uncut
  have g0 : ∀ᶠ e in tiny, 0 < (f e).o := by
    apply persists
    · dsimp only [f,Rate.back,Rate.dot,excite];fun_prop
    · simp only [f,Rate.back,Rate.dot,boost,excite,zero_mul,add_zero]
      unfold dx at hl
      linarith only [hl]
  have g1 : ∀ᶠ e in tiny, 0 < (f e).a+(f e).d := by
    apply persists
    · dsimp only [f,Rate.back,Rate.dot,excite];fun_prop
    · simp only [f,Rate.back,Rate.dot,boost,excite,zero_mul,add_zero]
      unfold dx at u
      linarith only [u]
  have g2 : ∀ᶠ e in tiny, 0 < (f e).a+(f e).b := by
    apply persists
    · dsimp only [f,Rate.back,Rate.dot,excite];fun_prop
    · simp only [f,Rate.back,Rate.dot,boost,excite,zero_mul,add_zero]
      unfold dx at v
      linarith only [v]
  have g3 : ∀ᶠ e in tiny, 0 < (f e).b := by
    apply persists
    · dsimp only [f,Rate.back,Rate.dot,excite];fun_prop
    · simpa only [f,Rate.back,Rate.dot,boost,excite,zero_mul,add_zero] using w
  filter_upwards [g0,g1,g2,g3] with e h0 h1 h2 h3
  exact ⟨h0,fun _ => h1,fun _ => h2,fun _ => h3⟩

lemma lift_ready (hd : 0 < d) (hs : Nonneg s) (v : OK x y s c d)
    (l : At p L x d) (r : At p R y d)
    (nz : σ ≠ 0) (eq : sgn p.det = σ) (hp : p.Pos) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ e in tiny,
    Ready p (up L p.o a) (up R p.o a) (excite p s e) c σ := by
  obtain ⟨i,xl⟩ := l.lift hd
  obtain ⟨j,yr⟩ := r.lift hd
  obtain ⟨⟨u,w,q⟩,y0⟩ := v.divide hd
  filter_upwards [height_back (p:=p) y0 i j,high hp.2.2.2.2 (L 3),eventually_gt_atTop (-i)]
    with a back height h
  filter_upwards [small_pos,back] with e he test
  exact Frame4.certify nz eq hp height (xl a) (yr a) (excite_pos hp hs he)
    ⟨by dsimp only [boost];linarith,u,w,q⟩ test

lemma lift_safe (hd : 0 < d) (v : Across x y) (l : At p L x d) (r : At p R y d)
    (eq : sgn p.det = σ) :
    ∀ᶠ a : ℝ in atTop, p.safe (up L p.o a) (up R p.o a) σ := by
  obtain ⟨i,xl⟩ := l.lift hd
  obtain ⟨j,yr⟩ := r.lift hd
  obtain ⟨w,u,z⟩ := v.divide hd
  filter_upwards [high w ((norm x d).d * j - i * (norm y d).d)] with a h
  apply Frame4.safe_of eq (xl a) (yr a)
  refine ⟨?_,u,z⟩
  dsimp only [boost]
  linarith only [h]

/-- A free end can take an arbitrarily large transverse speed. -/
lemma free (_hd : 0 < d) (b : inside x uncut) (r : Across x y) :
    ∃ f : Rate, Nonneg f ∧ OK x y f uncut d := by
  have z₁ : x.d*(y.a+y.d)-y.d*(x.a+x.d)>0 := by linarith only [r.2.1]
  have z₂ : 0 < x.d*(y.a+y.b)-y.d*(x.a+x.b) := by linarith only [r.2.1,r.2.2]
  obtain ⟨k,q,u,v,w,t⟩ := ((eventually_gt_atTop (0:ℝ)).and ((high r.1 d).and
    ((high z₁ (d*(y.a+y.d))).and ((high z₂ (d*(y.a+y.b))).and (high r.2.2 (d*y.b)))))).exists
  refine ⟨tri 0 0 k,by simp [tri,Nonneg,Rate.c,q.le],b,?_⟩
  simp only [Post,dx,tri,zero_mul,zero_add]
  exact ⟨by linarith only [u],by linarith only [v],by linarith only [w],by linarith only [t]⟩

end
end HexMesh.Cone.Sweep.Trident

