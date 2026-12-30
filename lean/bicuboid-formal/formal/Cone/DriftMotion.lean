import Cone.DriftPlanes
namespace HexMesh.Cone.Collar.Redraw
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep
set_option maxHeartbeats 2300000
set_option maxRecDepth 3800
variable {p : Positions} {o : Space} {Ω : Set Space}
namespace Chart
variable {f : Chart p o} (d : f.Motion)

lemma ScaleEdge.inv {a b x y : H} {s : ℝ}
    (q : ScaleEdge a b x y s) : ScaleEdge b a y x s := by
  unfold ScaleEdge at q ⊢
  rw [←neg_sub b a,smul_neg,←q,neg_sub]

lemma Motion.sectors : ∀ᶠ e in tiny, ∀ i : Index,
    Diag (f.rim e i) (f.rim e (i+1)) (f.panel d.z e (i+1)) (f.panel d.z e i) := by
  apply eventually_all.mpr
  intro i
  let v := adjusted f.a f.w f.u d.z
  let w : Chain := ![f.w i,f.w (i+1),f.u (i+1),f.u i]
  let a : Chain := ![f.a i,f.a (i+1),v (i+1),v i]
  let t : Index → ℝ := ![d.t i,d.z (i+1),d.y i,d.z i]
  have LV : ∀ j, f.l (w j) = 1 := by
    intro j; fin_cases j
    · exact f.lw i
    · exact f.lw (i+1)
    · exact f.lu (i+1)
    · exact f.lu i
  have r : Coherent w a t := by
    intro j;fin_cases j
    · exact d.speed i
    · exact adjusted_parallel f.a f.w f.u d.z (i+1)
    · exact ScaleEdge.inv (d.echo i)
    · exact ScaleEdge.inv (adjusted_parallel f.a f.w f.u d.z i)
  exact draft_quad (w:=w) (f.base i) LV r (hom o)

structure Safe (e : ℝ) : Prop where
  pos : 0 < e
  lim : e < f.m (hom o)
  ad : Admissible p (dropH (f.apex e))
  sign : outside p (dropH (f.apex e)) = outside p o
  ca : ∀ i, Rep (f.cap e i) (f.represent d.z e (ai i))
  ri : ∀ i, Rep (f.rim e i) (f.represent d.z e (wi i))
  pa : ∀ i, Rep (f.panel d.z e i) (f.represent d.z e (ui i))
  center : Rep (f.apex e) (dropH (f.apex e))
  top : Quad (f.cap e)
  bottom : Quad (f.panel d.z e)
  sector : ∀ i : Index, Diag (f.rim e i) (f.rim e (i+1)) (f.panel d.z e (i+1)) (f.panel d.z e i)
  light : f.SideLight d.z e
  st : ∀ i, 0 < 1-e*d.t i
  sz : ∀ i, 0 < 1-e*d.z i
  sy : ∀ i, 0 < 1-e*d.y i

lemma Motion.safe (fr : Picture p o Ω) : ∀ᶠ e in tiny, Safe d e := by
  have y : ∀ᶠ e in tiny, e < f.m (hom o) := by
    have a : ∀ᶠ e in 𝓝 (0:ℝ), e < f.m (hom o) := gt_mem_nhds f.pm
    exact a.filter_mono nhdsWithin_le_nhds
  have po : 0 < hom o 3 := zero_lt_one
  filter_upwards [small_pos,y,f.apices fr,
    near_hom f.a ((2:ℝ) • hom o) (fun i => (f.rw' i).1) (mul_pos (by norm_num) po),
    near_hom f.a (hom o) (fun i => (f.rw' i).1) po,
    near_hom (adjusted f.a f.w f.u d.z) (hom o) (fun i => (f.ru i).1) po,
    draft_quad f.qw f.lw d.speed ((2:ℝ) • hom o),draft_quad f.qu f.lu d.echo (hom o),
    d.sectors,f.light d.z,near_length d.t,near_length d.z,near_length d.y]
    with e he hl ha a b c q r sec v t z u
  refine ⟨he,hl,ha.1,ha.2,?_,?_,?_,⟨add_pos (add_pos (b 0) (b 2)) po,rfl⟩,q,r,sec,v,t,z,u⟩
  · intro i; refine ⟨a i,?_⟩;fin_cases i <;> rfl
  · intro i; refine ⟨b i,?_⟩;fin_cases i <;> rfl
  · intro i; refine ⟨c i,?_⟩;fin_cases i <;> rfl

namespace Safe
variable {d} {e : ℝ} (s : Safe d e)
include s

lemma top_edge (i : Index) :
    Diag (f.a i) (f.a (i+1)) (f.cap e (i+1)) (f.cap e i) := by
  have p : 0 < (d.t i)⁻¹-e := by
    rw [←one_div,sub_pos,lt_div_iff₀ (d.pos i)]
    exact sub_pos.mp (s.st i)
  exact diagonal_pair p (transfer (d.speed i) (d.pos i) _ _)

lemma waist_edge (i : Index) :
    Diag (f.w i) (f.w (i+1)) (f.rim e (i+1)) (f.rim e i) :=
  diagonal_pair (s.st i) (advance (d.speed i) _ _)

lemma inner_edge (i : Index) :
    Diag (f.u i) (f.u (i+1)) (f.panel d.z e (i+1)) (f.panel d.z e i) :=
  diagonal_pair (s.sy i) (advance (d.echo i) _ _)

lemma spoke (i : Index) :
    Diag (f.w i) (f.u i) (f.panel d.z e i) (f.rim e i) :=
  diagonal_pair (s.sz i) (advance (adjusted_parallel f.a f.w f.u d.z i) _ _)

omit s in
lemma new_side (i : Index) :
    Diag (f.cap e i) (f.cap e (i+1)) (f.rim e (i+1)) (f.rim e i) := by
  apply Diag.unit
  rw [f.cap_eq,f.cap_eq]; abel

end Safe
end Chart
end
end HexMesh.Cone.Collar.Redraw
