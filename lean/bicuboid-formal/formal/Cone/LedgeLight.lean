import Cone.Landing
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}

open Params Ratios Adaptive.Double
variable {w : Face → Shape}


def LitAt (p : Positions) (Ω : Set Space) (o x : Space) :=
  ∀ i, ∃ f, Support Ω o (p (face i).a) (p (face i).b) (p (face i).c) (p (face i).d) f ∧
    0 < f (hom x)

lemma light6 (v : Vista p o Ω) (h : LitAt p Ω o x) :
    ∃ f : FormH, f (hom (p 9))=0 ∧ f (hom (p 8))=0 ∧ f (hom (p 10))=0 ∧
       0 < f (hom x) ∧ 0 < f (hom (p 5)) := by
  obtain ⟨m,s,y⟩ := v.down
  obtain ⟨f,u,t⟩ := h 6
  have z := v.pic.good.2.1 6
  exact ⟨f,u.a0,u.b0,u.d0,t,open_of_volume z u (v.pic.points 5)
    (nzJ (by change J (p 9) (p 8) (p 10) (p 5) ≠ 0;rw [nearer s z y];exact z))⟩

lemma light7 (v : Vista p o Ω) (h : LitAt p Ω o x) :
    ∃ f : FormH, f (hom (p 9))=0 ∧ f (hom (p 8))=0 ∧ f (hom (p 5))=0 ∧
       0 < f (hom x) ∧ 0 < f (hom (p 10)) := by
  obtain ⟨f,u,t⟩ := h 7
  exact ⟨f,u.a0,u.b0,u.d0,t,bright_wall v.swap.pic v.down 0
    (show Support Ω o (swapEnds p (ai 0)) (swapEnds p (ai (0+1))) (swapEnds p (wi (0+1)))
      (swapEnds p (wi 0)) f from u) 3 (by decide) (by decide)⟩

lemma light5 (v : Vista p o Ω) (h : LitAt p Ω o x) :
    ∃ f : FormH, f (hom (p 9))=0 ∧ f (hom (p 10))=0 ∧ f (hom (p 5))=0 ∧
       0 < f (hom x) ∧ 0 < f (hom (p 8)) := by
  obtain ⟨f,u,t⟩ := h 5
  exact ⟨f,u.c0,u.d0,u.b0,t,bright_wall v.swap.pic v.down 3
    ⟨u.pos,u.d0,u.c0,u.b0,u.a0,u.nonneg⟩ 1 (by decide) (by decide)⟩

lemma light8 (v : Vista p o Ω) (h : LitAt p Ω o x) :
    ∃ f : FormH, f (hom (p 11))=0 ∧ f (hom (p 7))=0 ∧ f (hom (p 10))=0 ∧
       0 < f (hom x) ∧ 0 < f (hom (p 8)) := by
  obtain ⟨f,u,t⟩ := h 8
  exact ⟨f,u.a0,u.b0,u.d0,t,open_of_volume (v.pic.good.2.1 8) u (v.pic.points 8) (corner_basis v)⟩

lemma light9 (v : Vista p o Ω) (h : LitAt p Ω o x) :
    ∃ f : FormH, f (hom (p 11))=0 ∧ f (hom (p 7))=0 ∧ f (hom (p 8))=0 ∧
       0 < f (hom x) ∧ 0 < f (hom (p 10)) := by
  obtain ⟨f,u,t⟩ := h 9
  exact ⟨f,u.a0,u.b0,u.d0,t,bright_wall v.swap.pic v.down 1
    ⟨u.pos,u.d0,u.a0,u.b0,u.c0,u.nonneg⟩ 3 (by decide) (by decide)⟩

lemma light_neg {a b c d e : H} {i j k t : ℝ}
    (z : e = i • a + j • b + k • c + t • d) (pt : 0 < t)
    (x : n a=0) (y : n b=0) (u : 0 < n c) (v : 0 < n d) (w : n e=0) : k < 0 := by
  rw [z] at w
  simp only [map_add,map_smul,smul_eq_mul,x,y,mul_zero,zero_add] at w
  by_contra! h
  linarith only [w,mul_nonneg h u.le,mul_pos pt v]

lemma light_pos {a b c d e : H} {i j k t : ℝ}
    (z : e = i • a + j • b + k • c + t • d)
    (x : n a=0) (y : n b=0) (u : n c=0) (v : 0 < n d) (w : 0 < n e) : 0 < t := by
  rw [z] at w
  simp only [map_add,map_smul,smul_eq_mul,x,y,u,mul_zero,zero_add] at w
  exact pos_of_mul_pos_left w v.le

lemma rep_neg {X : H} {a : Space} (r : Rep X a) (v : n (hom a) < 0) : n X < 0 := by
  rw [r.eq,map_smul,smul_eq_mul]
  exact mul_neg_of_pos_of_neg r.1 v
end
end HexMesh.Cone.Collar.Window
