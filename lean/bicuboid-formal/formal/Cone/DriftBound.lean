import Cone.DriftFrame
namespace HexMesh.Cone.Collar.Redraw
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep
set_option maxHeartbeats 2300000
set_option maxRecDepth 3800
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem Chart.Safe.fill {f : Chart p o} {d : f.Motion} {e : ℝ} (s : Chart.Safe d e) :
    ∃ n ≤ 504, Realizes n (outside p o) := by
  let v := f.represent d.z e
  let x := dropH (f.apex e)
  have b : Picture v x (range v) := s.frame
  have r : Support (range v) x (v 3) (v 2) (v 1) (v 0) (f.high e) := s.top_support
  have pw : 0 < f.high e (hom (v 7)) := (s.ri 0).from_pos
    (by rw [f.hri]; exact f.width_pos s.pos)
  obtain ⟨u,m,q⟩ := normalize b.upper.toDeck _ r pw (b.good.2.1 0)
  have zero := top_zero m b.good s.same
  let g : Heading v x (range v) := ⟨b,u,zero.le,_,q,r.pos,m⟩
  obtain ⟨n,w,t⟩ := g.glue_first zero
  rw [←s.sign]
  exact ⟨10+n,by omega,s.layer.combine s.ad t⟩

theorem Chart.fill (f : Chart p o) (b : Picture p o Ω) (g : f.Works) :
    ∃ n ≤ 504, Realizes n (outside p o) := by
  obtain ⟨d⟩ := Chart.Works.motion f g
  obtain ⟨_,s⟩ := (d.safe b).exists
  exact s.fill

def Gap (p : Positions) := ∃ r,
    Coeff (fun i => hom (p (wi i))) (fun i => hom (p (ui i))) r ∧ factor r ≠ 1

lemma Chart.of_gap (f : Chart p o) (q : Gap p) : f.Works := by
  obtain ⟨r,ok,ne⟩ := q
  obtain ⟨t,ht,g⟩ := f.speeds
  let u : Index → ℝ := fun i => r i * (f.w i 3 / f.w (i+1) 3)
  have pw := fun i => (f.rw' i).1
  have pu := fun i => (f.ru i).1
  have pass {a : Space} {X : H} (b : Rep X a) (v y : ℝ) :
      (v*(y/X 3)) • X = y • v • hom a := by
    calc
      _ = (v*(y/X 3)) • (X 3 • hom a) := congrArg (fun t => (v*(y/X 3)) • t) b.eq
      _ = _ := by rw [smul_smul,smul_smul, mul_assoc,div_mul_cancel₀ _ b.1.ne',mul_comm]
  refine ⟨u,t,?_,ht,g,.inl ?_⟩
  · intro i
    obtain ⟨a,b,x,y,e⟩ := ok i
    refine ⟨a*(f.w i 3 / f.u (i+1) 3),b*(f.w i 3 / f.u i 3),
      mul_pos x (div_pos (pw _) (pu _)),mul_pos y (div_pos (pw _) (pu _)),?_⟩
    unfold u
    rw [pass (f.ru _),pass (f.rw' _),pass (f.ru _)]
    have j := congrArg (fun z : H => f.w i 3 • z) e
    simpa only [smul_add,←(f.rw' i).eq] using j
  · have w : factor u = factor r := by
      change r 0*(f.w 0 3/f.w 1 3)*(r 1*(f.w 1 3/f.w 2 3))*
        (r 2*(f.w 2 3/f.w 3 3))*(r 3*(f.w 3 3/f.w 0 3))=factor r
      unfold factor
      field_simp [(pw 0).ne',(pw 1).ne',(pw 2).ne',(pw 3).ne']
    exact w.symm ▸ ne

def OpenFlat (p : Positions) :=
  orient (p 3) (p 2) (p 0) (p 7) ≠ 0 ∧ orient (p 9) (p 8) (p 10) (p 5) = 0

def Eligible (p : Positions) := OpenFlat p ∧ Gap p

theorem budget (h : Picture p o Ω) (z : Eligible p) :
    ∃ n ≤ 504, Realizes n (outside p o) := by
  obtain ⟨l,r⟩ := h.upper.cap
  have t : TopOpen p o Ω := ⟨l,r,open_of_volume (h.good.2.1 0) r (h.points 7) z.1.1⟩
  have bot : ¬BottomOpen p o Ω := by
    rintro ⟨m,k,x⟩
    have v : J (p 9) (p 8) (p 10) (p 5) = sense p o 6 := nearer k (h.good.2.1 6) x
    apply h.good.2.1 6
    rw [←v,J,z.1.2,sgn_zero]
  obtain ⟨f⟩ := charts h t bot
  exact f.fill h (f.of_gap z.2)

theorem either (h : Picture p o Ω) (z : Eligible p ∨ Eligible (swapEnds p)) :
    ∃ n ≤ 504, Realizes n (outside p o) := by
  rcases z with v|v
  · exact budget h v
  · rw [←h.swapEnds_eq.2]
    exact budget h.swapEnds_eq.1 v
end
end HexMesh.Cone.Collar.Redraw

namespace HexMesh.Cone.Shell.Original
open Set Collar Collar.Redraw
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem redraw_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (z : Eligible p ∨ Eligible (swapEnds p)) :
    ∃ n ≤ 504, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  have b := picture (embedded e) k c h (original (embedded e) (View.of_convex k c h) (regular r))
  obtain ⟨n,w,t⟩ := either b z
  exact ⟨n,w,finish e k c h r t⟩
end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.redraw_intact
