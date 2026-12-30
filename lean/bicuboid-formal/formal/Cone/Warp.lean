import Cone.Area
namespace HexMesh.Cone.Collar
open Shell Shell.Adaptive
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 3200

variable {p t : Positions} {o : Space}

lemma admitting (ad : Admissible t o) (flat : Planar t) :
    ∃ m : FormH, (∃ b, m b ≠ 0) ∧ m (hom (t 4)) = 0 ∧ m (hom (t 5)) = 0 ∧
      m (hom (t 6)) = 0 ∧ m (hom (t 7)) = 0 := by
  let a := hom (t 4)
  let b := hom (t 5)
  let c := hom (t 0)
  let d := hom (t 6)
  let e := hom (t 7)
  have q : vol a b d e = 0 := flat
  by_cases hd : vol a b c d = 0
  · by_cases he : vol a b c e = 0
    · refine ⟨plane a b c,⟨hom o,?_⟩,p₁ _ _ _,p₂ _ _ _,hd,he⟩
      change vol a b c (hom o) ≠ 0
      rw [swap₂]; exact neg_ne_zero.mpr (nzJ (ad.2.1 2))
    · refine ⟨plane a b e,⟨c,?_⟩,p₁ _ _ _,p₂ _ _ _,?_,p₃ _ _ _⟩
      · change vol a b e c ≠ 0; rw [swap₃];exact neg_ne_zero.mpr he
      · change vol a b e d = 0;rw [swap₃,q,neg_zero]
  · refine ⟨plane a b d,⟨c,?_⟩,p₁ _ _ _,p₂ _ _ _,p₃ _ _ _,q⟩
    change vol a b d c ≠ 0; rw [swap₃];exact neg_ne_zero.mpr hd

lemma SpanStep.turn₁ {a b c d e f g h : Space}
    (_p : SpanStep a b c d e f g h o) (n : J a b d o ≠ 0) :
    J b c a o ≠ 0 := by unfold J orient; rw [_p.low.next];exact n
lemma SpanStep.swap₁ {a b c d e f g h : Space}
    (_p : SpanStep a b c d e f g h o) (n : J a b d o ≠ 0) :
    J a d b o ≠ 0 := by rw [invK];exact neg_ne_zero.mpr n

theorem Layer.warp (l : Layer p t o) (ad : Admissible p o) (nz : ¬Planar p) :
    ¬Planar t := by
  intro h
  have inn := l.inside ad
  obtain ⟨m,⟨v,nv⟩,w,z,y,x⟩ := admitting inn h
  have ty (i : Face) : SpanStep (p (face i).a) (p (face i).b) (p (face i).c)
      (p (face i).d) (t (face i).a) (t (face i).b) (t (face i).c) (t (face i).d) o := l i
  have high : orient (p 7) (p 6) (p 5) (p 4) ≠ 0 := by
    unfold orient
    rw [swap₁,swap₂,swap₃,swap₁ (hom (p 6)),swap₂ (hom (p 5)),swap₁ (hom (p 5))]
    simpa using (show vol (hom (p 4)) (hom (p 5)) (hom (p 6)) (hom (p 7)) ≠ 0 from nz)
  have low : orient (p 5) (p 4) (p 7) (p 6) ≠ 0 := by
    unfold orient
    rw [swap₁,swap₃,_root_.neg_neg]; exact nz
  have cy (i : Face) := (ty i).turn₁ (ad.2.1 i)
  have cy₂ (i : Face) := SpanStep.turn₁ (l i).rot (cy i)
  have cy₃ (i : Face) := SpanStep.turn₁ (l i).rot.rot (cy₂ i)
  obtain ⟨a,b,c,d⟩ := cap_collapse high (l 0) (ad.2.1 0) (l 1) (ad.2.1 1)
    (l 4).rot.rot.rot.flip (SpanStep.swap₁ (l 4).rot.rot.rot (cy₃ 4))
    (l 2).rot.rot.flip (SpanStep.swap₁ (l 2).rot.rot (cy₂ 2)) (l 3).rot (cy 3) x y z w
  obtain ⟨e,f,g,i⟩ := cap_collapse low (l 6) (ad.2.1 6) (l 7) (ad.2.1 7)
    (l 9).rot.rot.rot (cy₃ 9) (l 8).flip ((ty 8).swap₁ (ad.2.1 8))
    (l 5).rot.rot.rot.flip (SpanStep.swap₁ (l 5).rot.rot.rot (cy₃ 5)) z w x y
  have all (j : Id) : m (hom (t j)) = 0 := by
    fin_cases j
    · exact d
    · exact c
    · exact b
    · exact a
    · exact w
    · exact z
    · exact y
    · exact x
    · exact f
    · exact e
    · exact i
    · exact g
  apply inn.thick all
  intro ho
  obtain ⟨r,s,u,k,eq⟩ := expand4 (nzJ (inn.2.1 0)) v
  apply nv
  rw [eq]
  simp only [map_add,map_smul,all,ho,smul_zero,zero_add]
end
end HexMesh.Cone.Collar
