import Cone.QualityBound

/-! Test the three required matches on the four waist vertices alone. -/
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


section
variable {a b c d y z : Space}
lemma read_ratio (h : D a b c d) (g : FormH) (c0 : g (hom c) = 0)
    (d0 : g (hom d) = 0) (pos : 0 < g (hom b)) :
    ∃ u v : ℝ, hom a + u • hom c =
      (g (hom a) / g (hom b)) • hom b + v • hom d := by
  obtain ⟨α,β,γ,δ,hα,_,_,_,eq⟩ := h
  have e := congrArg g eq
  simp only [map_add,map_smul,smul_eq_mul,c0,d0,mul_zero,add_zero] at e
  have r : g (hom a) / g (hom b) = α⁻¹*β := by
    rw [div_eq_iff pos.ne',mul_assoc,←e,←mul_assoc,inv_mul_cancel₀ hα.ne',one_mul]
  refine ⟨α⁻¹*γ,α⁻¹*δ,?_⟩
  rw [r]
  simpa only [smul_add,smul_smul,inv_mul_cancel₀ hα.ne',one_smul] using
    congrArg (fun w : H => α⁻¹ • w) eq

lemma cap_read (top : D a b c d) (side : D a b y z)
    (g u : FormH) (gc : g (hom c) = 0) (gd : g (hom d) = 0)
    (ua : u (hom a) = 0) (ub : u (hom b) = 0)
    (pos : 0 < g (hom b)) (uz : 0 < u (hom z))
    (eq : u (hom z)*g (hom y)=u (hom y)*g (hom z)) :
    Alike a b c d y z := by
  obtain ⟨r,t,h⟩ := read_ratio top g gc gd pos
  obtain ⟨α,β,γ,δ,pa,_,_,_,k⟩ := side
  have e := congrArg u k
  simp only [map_add,map_smul,smul_eq_mul,ua,ub,mul_zero,zero_add] at e
  have cancel : γ*g (hom y) = δ*g (hom z) := by
    apply mul_left_cancel₀ uz.ne'
    calc
      _ = γ*(u (hom z)*g (hom y)) := by ring
      _ = _ := by rw [eq,←mul_assoc,e];ring
  have w := congrArg g k
  simp only [map_add,map_smul,smul_eq_mul,cancel,add_left_inj] at w
  have s : g (hom a) / g (hom b) = α⁻¹*β := by
    rw [div_eq_iff pos.ne',mul_assoc,←w,←mul_assoc,inv_mul_cancel₀ pa.ne',one_mul]
  refine ⟨_,r,t,α⁻¹*γ,α⁻¹*δ,h,?_⟩
  rw [s]
  simpa only [smul_add,smul_smul,inv_mul_cancel₀ pa.ne',one_smul] using
    congrArg (fun w : H => α⁻¹ • w) k

lemma meet_read (l : D a b c d) (r : D a b y z)
    (g u : FormH) (gc : g (hom c) = 0) (gd : g (hom d) = 0)
    (uy : u (hom y) = 0) (uz : u (hom z) = 0)
    (pos : 0 < g (hom b)) (pb : 0 < u (hom b))
    (eq : g (hom a)*u (hom b)=g (hom b)*u (hom a)) :
    Alike a b c d y z := by
  obtain ⟨s,t,h⟩ := read_ratio l g gc gd pos
  obtain ⟨p,q,k⟩ := read_ratio r u uy uz pb
  have e : g (hom a) / g (hom b) = u (hom a) / u (hom b) := by
    rw [div_eq_div_iff pos.ne' pb.ne',eq,mul_comm]
  exact ⟨_,s,t,p,q,h,by rw [e];exact k⟩
end

abbrev Planes := Face → FormH
def testAt (F : Planes) (q : Positions) (i : Face) (a : Shell.Id) :=
  F i (hom (q a))

/-- Only linear and scalar comparisons in a given point configuration. -/
structure Measured (q : Positions) (o : Space) (F : Planes) : Prop where
  support : ∀ i, Support (range q) o (q (face i).a) (q (face i).b)
    (q (face i).c) (q (face i).d) (F i)
  posU : 0 < testAt F q 0 7
  posV : 0 < testAt F q 6 5
  posZ : 0 < testAt F q 0 5
  rear : 0 < testAt F q 2 2
  fore : 0 < testAt F q 8 8
  sharp : 0 < testAt F q 4 0 ∧ 0 < testAt F q 1 0 ∧
    testAt F q 4 4 * testAt F q 1 0 < testAt F q 1 4 * testAt F q 4 0
  aim : CanAim q

structure Matched (q : Positions) (F : Planes) : Prop where
  first : testAt F q 0 7 * testAt F q 2 6 = testAt F q 0 6 * testAt F q 2 7
  second : testAt F q 0 6 * testAt F q 6 5 = testAt F q 0 5 * testAt F q 6 6
  third : testAt F q 6 5 * testAt F q 8 4 = testAt F q 6 4 * testAt F q 8 5

theorem measured_join {F : Planes} (a : Admissible q o) (m : Measured q o F)
    (d : Matched q F) : Realizes 484 (outside q o) := by
  have h := m.support
  have view : Vista q o (range q) := ⟨⟨a,fun i => mem_range_self i,fun i => ⟨_,h i⟩⟩,
    ⟨_,h 0,m.posU⟩,⟨_,h 6,m.posV⟩⟩
  apply two_joints view _ _ _ _ m.aim
  · apply topSame
    exact cap_read (a.1 0) (a.1 1) (F 2) (F 0) (h 2).c0 (h 2).b0 (h 0).a0
      (h 0).b0 m.rear m.posU d.first
  · obtain ⟨r,s,t,u,v,w,z⟩ := meet_read (a.1 4) (a.1 5) (F 0) (F 6)
      (h 0).c0 (h 0).b0 (h 6).a0 (h 6).d0 m.posZ m.posV d.second
    exact ⟨r,⟨s,t,w⟩,⟨u,v,z⟩⟩
  · apply bottomSame
    exact cap_read (a.1 6) (a.1 7) (F 8) (F 6) (h 8).a0 (h 8).d0 (h 6).a0
      (h 6).b0 m.fore m.posV d.third
  · obtain ⟨g,u,w⟩ := m.sharp
    obtain ⟨s,t,e⟩ := read_ratio (a.1 2) (F 4) (h 4).c0 (h 4).b0 g
    obtain ⟨y,z,f⟩ := read_ratio (a.1 3) (F 1) (h 1).a0 (h 1).d0 u
    exact ⟨_,s,t,_,y,z,(div_lt_div_iff₀ g u).mpr w,e,f⟩
end
end HexMesh.Cone.Collar.Window
#print axioms HexMesh.Cone.Collar.Window.measured_join

