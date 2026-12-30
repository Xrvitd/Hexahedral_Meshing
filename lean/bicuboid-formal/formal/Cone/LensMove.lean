import Cone.LensView
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


lemma ray_of {a w e : Space} {A W : H} {u v : ℝ}
    (ha : Rep A a) (hw : Rep W w) (la : l A = 0) (lw : l W = 1)
    (na : n A = u) (nw : n W = v) (hu : 0 < u) (hv : 0 < v)
    (z : Rep ((1+v) • A - u • W + u • L) e) : Ray n l L a w e := by
  refine ⟨(1+v)*A 3,u*W 3,mul_pos (add_pos zero_lt_one hv) ha.1,mul_pos hu hw.1,?_⟩
  rw [mul_smul,mul_smul,←ha.eq,←hw.eq]
  constructor
  · rw [pushing,map_sub,map_smul,map_smul,na,nw,smul_eq_mul,smul_eq_mul,
      show (1+v)*u-u*v=u by ring]
    exact z
  · simp only [LinearMap.add_apply,map_sub,map_smul,smul_eq_mul,la,lw,na,nw]
    ring

variable {f : Roof}

lemma levels (s : Level f l) : l f.C = 0 ∧ l f.Y = 1 ∧ l f.Z = 1 ∧ l f.W = 1 := by
  have c : l f.C = 0 := by simpa [s.a0,s.b0,s.d0] using congrArg l f.top
  have y : l f.Y = 1 := by simpa [s.a0,s.b0,s.x1] using congrArg l f.xy.symm
  have z : l f.Z = 1 := by simpa [s.b0,c,y] using congrArg l f.yz.symm
  have w : l f.W = 1 := by simpa [s.d0,c,z] using congrArg l f.zw.symm
  exact ⟨c,y,z,w⟩

lemma motor_height (h : Motor p o f) (a : Picture p o Ω) (t : TopOpen p o Ω) (i : Shell.Id) :
    0 ≤ h.l (hom (p i)) := by
  obtain ⟨m,s,y⟩ := t
  obtain ⟨r,u,v,w,e⟩ := expand4 f.nz (hom (p i))
  have g := s.nonneg _ (a.points i)
  simp only [e,map_add,map_smul,smul_eq_mul,h.matched.a'.zero s.a0,
    h.matched.b'.zero s.b0,h.matched.d'.zero s.d0,mul_zero,zero_add] at g
  simpa only [e,map_add,map_smul,smul_eq_mul,h.level.a0,h.level.b0,h.level.d0,h.level.x1,
    mul_zero,zero_add,mul_one] using nonneg_of_mul_nonneg_left g (h.matched.x'.pos y)

lemma motor_lens (h : Motor p o f) (z : Vault f h.g o h.l L)
    (a : Picture p o Ω) (t : TopOpen p o Ω) : Lens p (h.move L) o h.n h.l L := by
  have pos (i : Shell.Id) (k : 4 ≤ i) : 0 < h.n (hom (p i)) := by
    fin_cases i <;> try contradiction
    · exact h.nw
    · exact h.nz
    · exact h.ny
    · exact h.nx
    · exact h.illum.nr
    · exact h.illum.nk
    · exact h.illum.nj
    · exact h.illum.ni
  refine ⟨(h.layer z a.good).inside a.good,z.orig,h.illum.no,h.high,motor_height h a t,pos,?_,?_⟩
  · intro i k
    rw [show h.move L i = stepAt h.n L (p i) by fin_cases i <;> first | rfl | contradiction]
    exact (Rep.unit _).pushed h.n L z.orig.1 (pos i k)
  obtain ⟨c,y,w,r⟩ := levels h.level
  intro i
  fin_cases i
  · apply ray_of h.matched.a' h.matched.x' h.level.a0 h.level.x1 h.illum.na h.illum.nx h.g.pu h.g.pp
    rw [←h.g.first]
    exact ⟨z.e,rfl⟩
  · apply ray_of h.matched.b' h.matched.y' h.level.b0 y h.illum.nb h.illum.ny h.g.pv h.g.pq
    rw [←h.g.second]
    exact ⟨z.b,rfl⟩
  · apply ray_of h.matched.c' h.matched.z' c w h.illum.nc h.illum.nz h.g.pw h.g.pr
    rw [←h.g.third]
    exact ⟨z.c,rfl⟩
  · apply ray_of h.matched.d' h.matched.w' h.level.d0 r h.illum.nd h.illum.nw h.g.pd h.g.pw'
    rw [←h.g.fourth]
    exact ⟨z.d,rfl⟩
end
end HexMesh.Cone.Collar.Window
