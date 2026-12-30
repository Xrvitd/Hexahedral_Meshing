import Cone.Deck
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell

variable {Ω : Set Space} {p : Positions} {o : Space}

lemma all_vertices (e : Embedded p Ω) (k : IsCompact Ω) : ∀ i, p i ∈ Ω := by
  have inside (i : Face) := (e.side i).trans k.isClosed.frontier_subset
  have get (i : Face) (j : Id) (h : (face i).a = j ∨ (face i).b = j ∨
      (face i).c = j ∨ (face i).d = j) : p j ∈ Ω := by
    apply inside i
    rw [corners]
    apply subset_convexHull
    rcases h with h|h|h|h <;> subst j <;> simp
  intro j
  fin_cases j
  all_goals first | exact get 0 _ (by decide) | exact get 1 _ (by decide) | exact get 2 _ (by decide) | exact get 6 _ (by decide)

lemma vanish (p : Positions) (l : FormH) (i : Face)
    (q : l (hom (p (face i).a)) = 0 ∧ l (hom (p (face i).b)) = 0 ∧
      l (hom (p (face i).c)) = 0 ∧ l (hom (p (face i).d)) = 0)
    {y} (hy : y ∈ surface p i) : l (hom y) = 0 := by
  have cv : Convex ℝ {z : Space | l (hom z) = 0} := by
    intro x hx y hy a b _ _ s
    change l (hom x) = 0 at hx
    change l (hom y) = 0 at hy
    change l (hom _) = 0
    rw [hom_blend _ _ _ _ s,map_add,map_smul,map_smul,hx,hy,smul_zero,smul_zero,add_zero]
  rw [corners] at hy
  apply convexHull_min _ cv hy
  rintro z (rfl|rfl|rfl|rfl)
  · exact q.1
  · exact q.2.1
  · exact q.2.2.1
  · exact q.2.2.2

def TopOpen (p : Positions) (o : Space) (Ω : Set Space) :=
  ∃ l, Support Ω o (p 3) (p 2) (p 1) (p 0) l ∧ 0 < l (hom (p 7))
def BottomOpen (p : Positions) (o : Space) (Ω : Set Space) :=
  ∃ l, Support Ω o (p 9) (p 8) (p 11) (p 10) l ∧ 0 < l (hom (p 5))

/-- At least one of the two caps permits the construction, including
when adjacent original faces lie on one plane. -/
theorem alternatives (e : Embedded p Ω) (k : IsCompact Ω) (ho : o ∈ interior Ω)
    (a : Upper p o Ω) (b : Lower p o Ω) : TopOpen p o Ω ∨ BottomOpen p o Ω := by
  obtain ⟨l,u⟩ := a.cap
  obtain ⟨m,v⟩ := b.cap
  rcases (u.nonneg _ (all_vertices e k 7)).eq_or_lt with hu|hu
  · rcases (v.nonneg _ (all_vertices e k 5)).eq_or_lt with hv|hv
    · obtain ⟨u6,u5,u4⟩ := a.spread u.a0 u.b0 u.c0 u.d0 hu.symm
      obtain ⟨v4,v7,v6⟩ := b.spread v.a0 v.b0 v.c0 v.d0 hv.symm
      have ne : o ≠ p 7 := by intro eq; have q := u.pos; rw [eq,←hu] at q; exact lt_irrefl _ q
      obtain ⟨y,hy,t,_,ht⟩ := bounded_ray k (interior_subset ho) ne
      have reject (n : FormH) (po : 0 < n (hom o)) (w : n (hom (p 7)) = 0)
          (yn : n (hom y) = 0) : False := by
        have t' := congrArg (fun z => n (hom z)) ht
        simp only [mix,hom_blend _ _ _ _ (show 1-t+t=1 by ring),map_add,map_smul,w,yn,
          smul_zero,add_zero] at t'
        exact po.ne t'
      rw [e.skin,mem_iUnion] at hy
      obtain ⟨i,h⟩ := hy
      exfalso
      fin_cases i
      · exact reject l u.pos hu.symm (vanish p l 0 ⟨u.a0,u.b0,u.c0,u.d0⟩ h)
      · exact reject l u.pos hu.symm (vanish p l 1 ⟨u.a0,u.b0,u6,hu.symm⟩ h)
      · exact reject l u.pos hu.symm (vanish p l 2 ⟨u4,u.d0,u.c0,u5⟩ h)
      · exact reject l u.pos hu.symm (vanish p l 3 ⟨u4,u.d0,u.a0,hu.symm⟩ h)
      · exact reject l u.pos hu.symm (vanish p l 4 ⟨u6,u5,u.c0,u.b0⟩ h)
      · exact reject m v.pos v7 (vanish p m 5 ⟨v6,hv.symm,v.a0,v.d0⟩ h)
      · exact reject m v.pos v7 (vanish p m 6 ⟨v.a0,v.b0,v.c0,v.d0⟩ h)
      · exact reject m v.pos v7 (vanish p m 7 ⟨v.a0,v.b0,v4,hv.symm⟩ h)
      · exact reject m v.pos v7 (vanish p m 8 ⟨v.c0,v7,v6,v.d0⟩ h)
      · exact reject m v.pos v7 (vanish p m 9 ⟨v.c0,v7,v4,v.b0⟩ h)
    · exact .inr ⟨m,v,hv⟩
  · exact .inl ⟨l,u,hu⟩
end
end HexMesh.Cone.Collar
