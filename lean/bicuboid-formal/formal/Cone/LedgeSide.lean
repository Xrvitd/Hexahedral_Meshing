import Cone.Ledge
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


lemma other_side {a b c d : Space} (q : D a b c d)
    (x : n (hom b)=0) (y : n (hom d)=0) (t : n (hom c)<0) : 0 < n (hom a) := by
  obtain ⟨α,β,γ,δ,pa,_,pc,_,eq⟩ := q
  have e := congrArg n eq
  simp only [map_add,map_smul,smul_eq_mul,x,y,mul_zero,zero_add] at e
  exact pos_of_mul_pos_right (by linarith only [e,mul_neg_of_pos_of_neg pc t]) pa.le

lemma ledge_j (v : Vista p o Ω) (low : Same p 6 7)
    (z : n (hom (p 5))=0) (w : n (hom (p 4))=0) (i : n (hom (p 11))=0) :
    n (hom (p 10)) = 0 := by
  obtain ⟨q,h⟩ := v.pic.good.order
  have a : hom (p 9) + (q 6).c • hom (p 11) = (q 6).b • hom (p 8) + (q 6).d • hom (p 10) := by
    simpa only [h.a,h.b,h.c,h.d] using (q 6).diagonal
  have b : hom (p 9) + (q 7).c • hom (p 4) = (q 7).b • hom (p 8) + (q 7).d • hom (p 5) := by
    simpa only [h.a,h.b,h.c,h.d] using (q 7).diagonal
  have x := congrArg n a
  have y := congrArg n b
  simp only [map_add,map_smul,smul_eq_mul,z,w,i,mul_zero,add_zero,(exact_test h _ _).mp low] at x y
  exact (mul_eq_zero.mp (by linarith only [x,y] : (q 6).d*n (hom (p 10))=0)).resolve_left (q 6).hd.ne'

lemma corner_basis (v : Vista p o Ω) :
    orient (p 11) (p 7) (p 10) (p 8) ≠ 0 := by
  obtain ⟨l,s⟩ := (upper_wall v.swap.pic 2).2
  have r : Support Ω o (p 11) (p 7) (p 6) (p 10) l :=
    ⟨s.pos,s.a0,s.d0,s.c0,s.b0,s.nonneg⟩
  have y : 0 < l (hom (p 8)) := bright_wall v.swap.pic v.down 2 s 1 (by decide) (by decide)
  have g : J (p 11) (p 7) (p 10) o ≠ 0 := v.pic.good.2.1 8
  exact nzJ (by rw [nearer r g y];exact g)

lemma positive_b (v : Vista p o Ω) (u : ¬Flat p 0)
    (i : n (hom (p 11))<0) (x : n (hom (p 7))=0)
    (j : n (hom (p 10))=0) (r : n (hom (p 8))=0) :
    0 < n (hom (p 2)) := by
  obtain ⟨α,β,δ,ρ,eq⟩ := expand4 (corner_basis v) (hom (p 2))
  have pd : 0 ≤ δ := by
    obtain ⟨f,s⟩ := (upper_wall v.swap.pic 1).2
    have p0 : f (hom (p 11))=0 := s.b0
    have p1 : f (hom (p 7))=0 := s.c0
    have p2 : f (hom (p 8))=0 := s.a0
    have pj : 0 < f (hom (p 10)) := bright_wall v.swap.pic v.down 1 s 3 (by decide) (by decide)
    have e := s.nonneg _ (v.pic.points 2)
    simp only [eq,map_add,map_smul,smul_eq_mul,p0,p1,p2,mul_zero,zero_add,add_zero] at e
    exact nonneg_of_mul_nonneg_left e pj
  have pr : 0 < ρ := by
    obtain ⟨f,s⟩ := (upper_wall v.swap.pic 2).2
    have p0 : f (hom (p 11))=0 := s.a0
    have p1 : f (hom (p 7))=0 := s.d0
    have p2 : f (hom (p 10))=0 := s.b0
    have pj : 0 < f (hom (p 8)) := bright_wall v.swap.pic v.down 2 s 1 (by decide) (by decide)
    have e : 0 < f (hom (p 2)) := (shine v.swap 2 (fun h => u ((flat_swap p 0).mp h)) s).2
    simp only [eq,map_add,map_smul,smul_eq_mul,p0,p1,p2,mul_zero,zero_add] at e
    exact pos_of_mul_pos_left e pj.le
  have pa : α < 0 := by
    obtain ⟨f,s⟩ := (upper_wall v.pic 0).2
    have p0 : f (hom (p 7))=0 := s.d0
    have e : f (hom (p 2))=0 := s.b0
    have pj : 0 < f (hom (p 8)) := (upper_lamp v.pic v.up 0 s).2.2.2
    simp only [eq,map_add,map_smul,smul_eq_mul,p0,mul_zero,add_zero] at e
    by_contra! h
    linarith only [e,mul_nonneg h (s.nonneg _ (v.pic.points 11)),
      mul_nonneg pd (s.nonneg _ (v.pic.points 10)),mul_pos pr pj]
  simp only [eq,map_add,map_smul,smul_eq_mul,x,j,r,mul_zero,add_zero]
  exact mul_pos_of_neg_of_neg pa i

end
end HexMesh.Cone.Collar.Window
