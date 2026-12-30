import Cone.RimLight
namespace HexMesh.Cone.Collar.Redraw
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep
set_option maxHeartbeats 2300000
set_option maxRecDepth 3800
variable {p : Positions} {o : Space} {Ω : Set Space}

lemma floor_planar (q : Floor p o) : Planar p := by
  obtain ⟨m,h,z⟩ := q
  by_contra t
  unfold Planar orient at t
  obtain ⟨x,y,b,c,w⟩ := expand4 t (hom o)
  rw [w] at h
  simp only [map_add,map_smul,z 4 (by decide),z 5 (by decide),z 6 (by decide),z 7 (by decide),
    smul_zero,add_zero] at h
  exact lt_irrefl _ h

lemma level_rep {a : Space} {l : FormH} (x : 0 < l (hom a)) :
    ∃ v : H, Rep v a ∧ l v=1 :=
  ⟨(l (hom a))⁻¹ • hom a,(Rep.unit _).copy (inv_pos.mpr x),
    by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ x.ne']⟩

lemma represented {a b c d : Space} {A B C D' : H}
    (x : Rep A a) (y : Rep B b) (z : Rep C c) (u : Rep D' d) (g : D a b c d) :
    Diag A B C D' := by
  rw [x.eq,y.eq,z.eq,u.eq]
  exact Diag.rescale g x.1 y.1 z.1 u.1

structure Chart (p : Positions) (o : Space) where
  ad : Admissible p o
  l : FormH
  m : FormH
  n : Index → FormH
  a : Chain
  w : Chain
  u : Chain
  ra : ∀ i, Rep (a i) (p (ai i))
  rw' : ∀ i, Rep (w i) (p (wi i))
  ru : ∀ i, Rep (u i) (p (ui i))
  la : ∀ i, l (a i)=0
  lw : ∀ i, l (w i)=1
  lu : ∀ i, l (u i)=1
  ma : ∀ i, m (a i)=1
  mw : ∀ i, m (w i)=0
  mu : ∀ i, m (u i)=0
  pl : 0 < l (hom o)
  pm : 0 < m (hom o)
  pn : ∀ i, 0 < n i (hom o)
  na : ∀ i, n i (a i)=0
  nb : ∀ i, n i (a (i+1))=0
  nw : ∀ i, n i (w i)=0
  nx : ∀ i, n i (w (i+1))=0
  outer : ∀ i j, j≠i → j≠i+1 → 0 < n i (w j)
  small : ∀ i j, 0 < n i (u j)
  qa : Quad a
  qw : Quad w
  qu : Quad u
  top : ∀ i, Diag (a i) (a (i+1)) (w (i+1)) (w i)
  base : ∀ i, Diag (w i) (w (i+1)) (u (i+1)) (u i)

theorem charts (f : Picture p o Ω) (t : TopOpen p o Ω) (bot : ¬BottomOpen p o Ω) :
    Nonempty (Chart p o) := by
  obtain ⟨l,s,pw⟩ := t
  obtain ⟨m,g⟩ := f.lower.cap
  have top : TopOpen p o Ω := ⟨l,s,pw⟩
  have low := f.floor bot
  have q : Waist p := plate f top (floor_planar low)
  have v : m (hom (p 5)) = 0 := (g.nonneg _ (f.points 5)).eq_or_lt.elim Eq.symm
    (fun x => False.elim (bot ⟨m,g,x⟩))
  obtain ⟨v4,v7,v6⟩ := f.lower.spread g.a0 g.b0 g.c0 g.d0 v
  have mw : ∀ i, m (hom (p (wi i))) = 0 := by
    intro i; fin_cases i
    · exact v7
    · exact v6
    · exact v
    · exact v4
  have mu : ∀ i, m (hom (p (ui i))) = 0 := by
    intro i; fin_cases i
    · exact g.c0
    · exact g.d0
    · exact g.a0
    · exact g.b0
  have la : ∀ i, l (hom (p (ai i))) = 0 := by
    intro i; fin_cases i
    · exact s.a0
    · exact s.b0
    · exact s.c0
    · exact s.d0
  have ma (i) : 0 < m (hom (p (ai i))) :=
    lt_of_le_of_ne (g.nonneg _ (f.points _)) (fun k => black f top g.pos mw i k.symm)
  have lu := interior_light f low (fun i => s.nonneg _ (f.points i)) 0 pw
  choose a ra pa using fun i => level_rep (ma i)
  choose w rw hw using fun i => level_rep (outer_positive f s pw i)
  choose u ru hu using fun i => level_rep (lu i)
  choose n hn using fun i => (upper_wall f i).2
  refine ⟨⟨f.good,l,m,n,a,w,u,ra,rw,ru,fun i => (ra i).zero (la i),hw,hu,pa,
    fun i => (rw i).zero (mw i),fun i => (ru i).zero (mu i),s.pos,g.pos,fun i => (hn i).pos,
    fun i => (ra i).zero (hn i).a0,fun i => (ra _).zero (hn i).b0,
    fun i => (rw _).zero (hn i).d0,fun i => (rw _).zero (hn i).c0,
    fun i j y z => (rw j).pos (bright f top q i (hn i) j y z),?_,
    represented (ra 0) (ra 1) (ra 2) (ra 3) f.upper.roof,
    represented (rw 0) (rw 1) (rw 2) (rw 3) q,
    represented (ru 0) (ru 1) (ru 2) (ru 3) f.lower.roof.rot.rot,
    fun i => represented (ra i) (ra _) (rw _) (rw _) (upper_wall f i).1,
    fun i => represented (rw i) (rw _) (ru _) (ru _) (lower_wall f i).1⟩⟩
  intro i j
  have b := bright f top q i (hn i) (i+2)
    ((by decide : ∀ i : Index, i+2≠i) i) ((by decide : ∀ i : Index, i+2≠i+1) i)
  exact (ru j).pos (interior_light f low (fun k => (hn i).nonneg _ (f.points k)) _ b j)

#print axioms charts
end
end HexMesh.Cone.Collar.Redraw
