import Cone.FlatCycle
namespace HexMesh.Cone.Collar.Redraw
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep
set_option maxHeartbeats 2300000
set_option maxRecDepth 3800
variable {p : Positions} {o : Space} {Ω : Set Space}

lemma black (h : Picture p o Ω) (t : TopOpen p o Ω)
    {n : FormH} (pn : 0 < n (hom o))
    (w : ∀ i, n (hom (p (wi i)))=0) (j : Index) (a : n (hom (p (ai j)))=0) :
    False := by
  obtain ⟨l,s,x⟩ := t
  obtain ⟨f,r,_⟩ := normalize h.upper.toDeck l s x (h.good.2.1 0)
  have nx (i : Index) (g : n (hom (p (ai i)))=0) :
      n (hom (p (ai (i+1))))=0 :=
    D.zero (upper_wall h i).1.rot.rot.rot (w i) g (w (i+1))
  have b := nx j a
  have c := nx _ b
  have d := nx _ c
  have all (i : Index) : n (hom (p (ai i)))=0 := by
    rcases (show i=j ∨ i=j+1 ∨ i=j+1+1 ∨ i=j+1+1+1 from
      (by decide : ∀ i j : Index, i=j ∨ i=j+1 ∨ i=j+1+1 ∨ i=j+1+1+1) i j) with r|r|r|r
    all_goals subst i
    · exact a
    · exact b
    · exact c
    · exact d
  exact no_dark (f:=f) pn (r.a'.zero (all 0)) (r.b'.zero (all 1)) (r.d'.zero (all 3))
    (r.x'.zero (w 0))

lemma outer_positive (h : Picture p o Ω) {l : FormH}
    (s : Support Ω o (p 3) (p 2) (p 1) (p 0) l)
    (x : 0 < l (hom (p 7))) : ∀ i, 0 < l (hom (p (wi i))) := by
  have nn (i) := s.nonneg _ (h.points i)
  have y : 0 < l (hom (p 6)) := D.lit h.upper.xy.rot.rot.flip (nn _) s.a0 x
  have z : 0 < l (hom (p 5)) := D.lit h.upper.yz.rot.rot.flip (nn _) s.b0 y
  intro i
  fin_cases i
  · exact x
  · exact y
  · exact z
  · exact D.lit h.upper.zw.rot.rot.flip (nn _) s.c0 z

def Waist (p : Positions) := D (p 7) (p 6) (p 5) (p 4)
lemma waist_at (w : Waist p) (i : Index) :
    D (p (wi i)) (p (wi (i+1))) (p (wi (i+2))) (p (wi (i+3))) := by
  unfold Waist at w
  fin_cases i
  · exact w
  · exact w.rot
  · exact w.rot.rot
  · exact w.rot.rot.rot

lemma bright (h : Picture p o Ω) (t : TopOpen p o Ω) (w : Waist p) (i : Index)
    {n : FormH} (s : Support Ω o (p (ai i)) (p (ai (i+1))) (p (wi (i+1))) (p (wi i)) n)
    (j : Index) (k : j ≠ i) (r : j ≠ i+1) : 0 < n (hom (p (wi j))) := by
  apply lt_of_le_of_ne (s.nonneg _ (h.points _))
  intro z
  have g := waist_at w i
  have two : n (hom (p (wi (i+2))))=0 := by
    rcases (show j=i+2 ∨ j=i+3 from
      (by decide : ∀ i j : Index, j ≠ i → j ≠ i+1 → j=i+2 ∨ j=i+3) i j k r) with l|l
    · rw [←l];exact z.symm
    · exact D.zero g s.d0 s.c0 (by rw [←l];exact z.symm)
  have three := D.zero g.rot s.c0 two s.d0
  apply black h t s.pos _ i s.a0
  intro b
  rcases (show b=i ∨ b=i+1 ∨ b=i+2 ∨ b=i+3 from
    (by decide : ∀ i b : Index, b=i ∨ b=i+1 ∨ b=i+2 ∨ b=i+3) i b) with u|u|u|u
  all_goals subst b
  · exact s.d0
  · exact s.c0
  · exact two
  · exact three
end
end HexMesh.Cone.Collar.Redraw
