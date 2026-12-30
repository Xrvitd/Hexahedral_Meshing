import Cone.ConeTest
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


lemma bright_wall (h : Picture p o Ω) (t : TopOpen p o Ω) (i : Index)
    (s : Support Ω o (p (ai i)) (p (ai (i+1))) (p (wi (i+1))) (p (wi i)) n)
    (j : Index) (a : j ≠ i) (b : j ≠ i+1) : 0 < n (hom (p (ai j))) := by
  have nx (k : Index) (e : n (hom (p (ai k)))=0) (v : n (hom (p (ai (k+1))))=0)
      (y : n (hom (p (ai (k+3))))=0) : n (hom (p (ai (k+2))))=0 := by
    have u : D (p (ai k)) (p (ai (k+1))) (p (ai (k+2))) (p (ai (k+3))) := by
      fin_cases k
      · exact h.upper.roof
      · exact h.upper.roof.rot
      · exact h.upper.roof.rot.rot
      · exact h.upper.roof.rot.rot.rot
    exact u.zero e v y
  apply lt_of_le_of_ne (s.nonneg _ (h.points _))
  intro z
  have f : n (hom (p (ai (i+2))))=0 := by
    rcases (show j=i+2 ∨ j=i+3 from
      (by decide : ∀ i j : Index, j ≠ i → j ≠ i+1 → j=i+2 ∨ j=i+3) i j a b) with e|e
    · exact e ▸ z.symm
    · exact nx i s.a0 s.b0 (e ▸ z.symm)
  have g : n (hom (p (ai (i+3))))=0 := by
    have v := nx (i+1) s.b0 (by rw [show i+1+1=i+2 from (by decide : ∀ i : Index, i+1+1=i+2) i];exact f)
      (by rw [show i+1+3=i from (by decide : ∀ i : Index, i+1+3=i) i];exact s.a0)
    rwa [show i+1+2=i+3 from (by decide : ∀ i : Index, i+1+2=i+3) i] at v
  have cap : ∀ j, n (hom (p (ai j)))=0 := by
    intro k
    rcases (show k=i ∨ k=i+1 ∨ k=i+2 ∨ k=i+3 from
      (by decide : ∀ k i : Index, k=i ∨ k=i+1 ∨ k=i+2 ∨ k=i+3) k i) with e|e|e|e
    all_goals subst k
    · exact s.a0
    · exact s.b0
    · exact f
    · exact g
  have sn : ∀ j, n (hom (p (wi j)))=0 → n (hom (p (wi (j+1))))=0 :=
    fun j => (upper_wall h j).1.zero (cap j) (cap _)
  have w : n (hom (p 7))=0 := by
    have start : n (hom (p (wi i)))=0 := s.d0
    have second := sn i start
    have third := sn _ second
    have fourth := sn _ third
    fin_cases i
    · exact start
    · exact fourth
    · exact third
    · exact second
  obtain ⟨m,e,u⟩ := t
  obtain ⟨r,k,_⟩ := normalize h.upper.toDeck _ e u (h.good.2.1 0)
  exact no_dark (f:=r) s.pos (k.a'.zero (cap 0)) (k.b'.zero (cap 1)) (k.d'.zero (cap 3))
    (k.x'.zero w)

lemma top_cone (h : Picture p o Ω) (s : Support Ω o (p 3) (p 2) (p 1) (p 0) m)
    (p7 : 0 < m (hom (p 7))) (pl : m X = 0) (side : TestSide p X)
    (v : ∀ i, 0 ≤ l (hom (p (ai i)))) : 0 ≤ l X := by
  have t : TopOpen p o Ω := ⟨m,s,p7⟩
  obtain ⟨f,k,z⟩ := normalize h.upper.toDeck _ s p7 (h.good.2.1 0)
  choose g b using fun i => (upper_wall h i).2
  have w (i) := side _ (fun j => (b i).nonneg _ (h.points j)) (onEdge (i:=i) (b i).d0 (b i).c0)
  exact cone_quad f z (r:=g 0) (s:=g 1) (t:=g 2) (u:=g 3) pl
    (k.a'.zero (b 0).a0) (k.b'.zero (b 0).b0) (k.d'.pos (bright_wall h t 0 (b 0) 3 (by decide) (by decide)))
    (k.b'.zero (b 1).a0) (k.c'.zero (b 1).b0) (k.a'.pos (bright_wall h t 1 (b 1) 0 (by decide) (by decide)))
    (k.c'.zero (b 2).a0) (k.d'.zero (b 2).b0) (k.a'.pos (bright_wall h t 2 (b 2) 0 (by decide) (by decide)))
    (k.d'.zero (b 3).a0) (k.a'.zero (b 3).b0) (k.b'.pos (bright_wall h t 3 (b 3) 1 (by decide) (by decide)))
    (w 0) (w 1) (w 2) (w 3) (k.a'.nn (v 0)) (k.b'.nn (v 1)) (k.c'.nn (v 2)) (k.d'.nn (v 3))

lemma through (h : Picture p o Ω) (s : Support Ω o (p 9) (p 8) (p 11) (p 10) m)
    (p5 : 0 < m (hom (p 5))) (i : Index) (y : 0 < m (hom (p (wi i))))
    (al : ∀ j, 0 ≤ l (hom (p (ui j)))) (wl : l (hom (p (wi i)))=0)
    (z : l X < 0) (r : TestSide p X) : 0 < m X := by
  by_contra! ng
  let V := m (hom (p (wi i))) • X + (-m X) • hom (p (wi i))
  have a : m V = 0 := by simp [V]; ring
  have u : TestSide p V := by
    intro f k w
    simp only [V,map_add,map_smul,smul_eq_mul]
    exact add_nonneg (mul_nonneg y.le (r f k w)) (mul_nonneg (neg_nonneg.mpr ng) (k _))
  have v : ∀ j, 0 ≤ l (hom (swapEnds p (ai j))) := by
    intro j;fin_cases j
    · exact al 2
    · exact al 3
    · exact al 0
    · exact al 1
  have b := top_cone h.swapEnds_eq.1 s p5 a u.swap v
  simp only [V,map_add,map_smul,smul_eq_mul,wl,mul_zero,add_zero] at b
  exact not_lt.mpr b (mul_neg_of_pos_of_neg y z)

end
end HexMesh.Cone.Collar.Window
