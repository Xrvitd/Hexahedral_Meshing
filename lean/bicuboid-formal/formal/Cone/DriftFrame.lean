import Cone.DriftLayer
namespace HexMesh.Cone.Collar.Redraw
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep
set_option maxHeartbeats 2300000
set_option maxRecDepth 3800
variable {p : Positions} {o : Space} {Ω : Set Space}
namespace Chart.Safe
variable {f : Chart p o} {d : f.Motion} {e : ℝ} (s : Safe d e)
include s

lemma nonneg {n : FormH} (a : ∀ i, 0 ≤ n (f.cap e i))
    (w : ∀ i, 0 ≤ n (f.rim e i)) (u : ∀ i, 0 ≤ n (f.panel d.z e i)) :
    ∀ x ∈ range (f.represent d.z e), 0 ≤ n (hom x) := by
  rintro _ ⟨i,rfl⟩
  have ac (j) := fall_nn (s.ca j) (a j)
  have wc (j) := fall_nn (s.ri j) (w j)
  have uc (j) := fall_nn (s.pa j) (u j)
  fin_cases i
  · exact ac 3
  · exact ac 2
  · exact ac 1
  · exact ac 0
  · exact wc 3
  · exact wc 2
  · exact wc 1
  · exact wc 0
  · exact uc 3
  · exact uc 2
  · exact uc 1
  · exact uc 0

lemma top_support : let v := f.represent d.z e
    Support (range v) (dropH (f.apex e)) (v 3) (v 2) (v 1) (v 0) (f.high e) := by
  have r := f.width_pos s.pos
  exact rep_support (s.ca 0) (s.ca 1) (s.ca 2) (s.ca 3) s.center
    (f.hcap e _) (f.hcap e _) (f.hcap e _) (f.hcap e _) (by rw [f.hcenter];exact r)
    (s.nonneg (fun i => (f.hcap e i).ge) (fun i => by rw [f.hri];exact r.le)
      (fun i => by rw [f.hpa];exact r.le))

lemma wall_support (i : Index) : let v := f.represent d.z e
    Support (range v) (dropH (f.apex e)) (v (ai i)) (v (ai (i+1))) (v (wi (i+1)))
      (v (wi i)) (f.edge e i) := by
  exact rep_support (s.ca i) (s.ca (i+1)) (s.ri (i+1)) (s.ri i) s.center
    (by rw [f.e_ca,f.e_first]) (by rw [f.e_ca,f.e_second]) (f.e_second e i) (f.e_first _ _)
    (s.light.center i) (s.nonneg (fun j => by rw [f.e_ca];exact s.light.base i j)
      (s.light.base i) (fun j => (s.light.inner i j).le))

lemma floor_support : let v := f.represent d.z e
    ∀ i j k r : Shell.Id, 4 ≤ i → 4 ≤ j → 4 ≤ k → 4 ≤ r →
      Support (range v) (dropH (f.apex e)) (v i) (v j) (v k) (v r) (f.low e) := by
  let v := f.represent d.z e
  have h (i : Shell.Id) (g : 4 ≤ i) : f.low e (hom (v i))=0 := by
    have zero {X : H} {x : Space} (p : Rep X x) (q : f.low e X = 0) : f.low e (hom x) = 0 := by
      rw [p.eq,map_smul,smul_eq_mul] at q
      exact (mul_eq_zero.mp q).resolve_left p.1.ne'
    have w (j) := zero (s.ri j) (f.lri e j)
    have u (j) := zero (s.pa j) (f.lpa d.z e j)
    fin_cases i
    · exact False.elim ((by decide : ¬_) g)
    · exact False.elim ((by decide : ¬_) g)
    · exact False.elim ((by decide : ¬_) g)
    · exact False.elim ((by decide : ¬_) g)
    · exact w 3
    · exact w 2
    · exact w 1
    · exact w 0
    · exact u 3
    · exact u 2
    · exact u 1
    · exact u 0
  have y := f.width_pos s.pos
  intro v' i j k r a b c g
  exact ⟨s.center.from_pos (by rw [f.lcenter];exact y),h _ a,h _ b,h _ c,h _ g,
    s.nonneg (fun i => by rw [f.lca];exact y.le) (fun i => (f.lri e i).ge)
      (fun i => (f.lpa d.z e i).ge)⟩

lemma frame : Picture (f.represent d.z e) (dropH (f.apex e)) (range (f.represent d.z e)) := by
  let v := f.represent d.z e
  refine ⟨s.layer.inside s.ad,fun i => mem_range_self i,?_⟩
  have b := s.wall_support 1
  have c := s.wall_support 2
  have k := s.wall_support 3
  intro i
  fin_cases i
  · exact ⟨_,s.top_support⟩
  · exact ⟨_,s.wall_support 0⟩
  · exact ⟨_,c.pos,c.c0,c.b0,c.a0,c.d0,c.nonneg⟩
  · exact ⟨_,k.pos,k.d0,k.a0,k.b0,k.c0,k.nonneg⟩
  · exact ⟨_,b.pos,b.d0,b.c0,b.b0,b.a0,b.nonneg⟩
  all_goals exact ⟨_,s.floor_support _ _ _ _ (by decide) (by decide) (by decide) (by decide)⟩

lemma same : Same (f.represent d.z e) 2 3 := by
  let v := f.represent d.z e
  have q (i) : Strut (v (wi i)) (v (ai i)) (-(hom o)) := by
    refine ⟨_,_,(s.ri i).1,(s.ca i).1,?_⟩
    rw [←(s.ri i).eq,←(s.ca i).eq,f.cap_eq]; abel
  exact (long₁ _).mpr ((q 3).alike (q 2) (q 0))

#print axioms frame
end Chart.Safe
end
end HexMesh.Cone.Collar.Redraw
